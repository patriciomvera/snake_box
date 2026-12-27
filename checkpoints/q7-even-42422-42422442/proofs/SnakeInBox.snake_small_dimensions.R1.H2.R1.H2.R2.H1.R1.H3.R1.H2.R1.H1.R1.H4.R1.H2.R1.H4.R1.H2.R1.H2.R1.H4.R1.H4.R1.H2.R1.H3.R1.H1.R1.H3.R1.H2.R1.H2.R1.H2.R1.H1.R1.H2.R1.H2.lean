import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1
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
private def s39720 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3391773) (lf 1153022671488221232) (lf 57349)) (node (lf 1400995) (lf 1008916280780783688) (lf 1400995) (lf 1400995)) (node (lf 1581247) (lf 7084360466799689891884) (lf 1581247) (lf 1581247)) (node (lf 1007691) (lf 1098959682334261260) (lf 1007691) (lf 1007691))) (node (node (lf 84122371432581) (lf 3375437) (lf 84122371432581) (lf 84122371432581)) (node (lf 26941055131685) (lf 7822230214356251344912) (lf 26941055131685) (lf 26941055131685)) (node (lf 8412670170696942895236) (lf 7600923351756606799930) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 7047258181) (lf 882808890587643918) (lf 7047258181) (lf 7047258181))) (node (node (lf 10671480967) (lf 3473791) (lf 10671480967) (lf 10671480967)) (node (lf 35737416605713) (lf 7822230218754297856024) (lf 35737416605713) (lf 35737416605713)) (node (lf 130306155323589) (lf 116011094360078) (lf 130306155323589) (lf 130306155323589)) (node (lf 130307833233612) (lf 97868346441776) (lf 130307833233612) (lf 130307833233612))) (node (node (lf 2080579607) (lf 107214866432040) (lf 2080579607) (lf 2080579607)) (node (lf 12416508055) (lf 7379562407478526738462) (lf 12416508055) (lf 12416508055)) (node (lf 1008921229187940496) (lf 1062965522885083192) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 1007675) (lf 6567833613938326896676) (lf 1007675) (lf 1007675)))) (node (node (node (lf 1597587) (lf 3162407) (lf 1099008063396741170) (lf 1597587)) (node (lf 1026919682631049378) (lf 1144037463741677664) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 1581121) (lf 7600923344060025405484) (lf 1581121) (lf 1581121)) (node (lf 9224371956932425629850) (lf 6789140486433576091660) (lf 9224371956932425629850) (lf 9224371956932425629850))) (node (node (lf 11476770955) (lf 3490133) (lf 11476770955) (lf 11476770955)) (node (lf 95119232770189) (lf 7600959357463881646096) (lf 95119232770189) (lf 95119232770189)) (node (lf 99135754527523827993837576) (lf 9371900854828492554298) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 1892455) (lf 846767999343181844) (lf 1892455) (lf 1892455))) (node (node (lf 10035389073414974177288) (lf 954870333050617872) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 92487031319405306755432466) (lf 7527172385566955733016) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 100948774286038799349235726) (lf 14161362986) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 17114718415) (lf 12617973816) (lf 17114718415) (lf 17114718415))) (node (node (lf 10330573011789929414664) (lf 864790095440904244) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 4362543145) (lf 9371900839435329765406) (lf 4362543145) (lf 4362543145)) (node (lf 8117540287063797563540) (lf 1071972722945146948) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 14093884496544365527102) (lf 1062952877159186468) (lf 14093884496544365527102) (lf 14093884496544365527102)))) (node (node (node (lf 11074117765) (lf 3277107) (lf 1099008063799394360) (lf 11074117765)) (node (lf 57727112241189) (lf 6862900443329807499280) (lf 57727112241189) (lf 57727112241189)) (node (lf 141300197695665) (lf 8265096202707324796972) (lf 141300197695665) (lf 141300197695665)) (node (lf 193520556818512) (lf 1153018271025725452) (lf 193520556818512) (lf 193520556818512))) (node (node (lf 81000834017446539126980612) (lf 3162467) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 8707655931444491223180) (lf 6862900447727854010392) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 128107668906121) (lf 9371954901322555981888) (lf 128107668906121) (lf 128107668906121)) (node (lf 860201) (lf 1153051256911921172) (lf 860201) (lf 860201))) (node (node (lf 936845489248239752) (lf 900803493189935128) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 1387139475112755220) (lf 810734797835272222) (lf 1387139475112755220) (lf 1387139475112755220)) (node (lf 44535523155985) (lf 1999059) (lf 44535523155985) (lf 44535523155985)) (node (lf 16577896691) (lf 107764890763326) (lf 16577896691) (lf 16577896691))) (node (node (lf 221195) (lf 900822184887869498) (lf 221195) (lf 221195)) (node (lf 103916399648939) (lf 954862082686615592) (lf 103916399648939) (lf 103916399648939)) (node (lf 1777863) (lf 96766150443016) (lf 1777863) (lf 1777863)) (node (lf 141304291655872) (lf 936852087726800934) (lf 141304291655872) (lf 141304291655872)))) (node (node (node (lf 11208351879) (lf 3440961) (lf 17181868220) (lf 11208351879)) (node (lf 57728185999369) (lf 1008885487810969616) (lf 57728185999369) (lf 57728185999369)) (node (lf 55531042054213) (lf 7527172400960118521908) (lf 55531042054213) (lf 55531042054213)) (node (lf 1990885) (lf 1153035863212032012) (lf 1990885) (lf 1990885))) (node (node (lf 17043571204103) (lf 3473785) (lf 17043571204103) (lf 17043571204103)) (node (lf 12819193999) (lf 1008889885857480728) (lf 12819193999) (lf 12819193999)) (node (lf 8634004080183119200394) (lf 9371954912317672259668) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 16846282987) (lf 12617826342) (lf 16846282987) (lf 16846282987))) (node (node (lf 5704425477) (lf 864780749256523806) (lf 5704425477) (lf 5704425477)) (node (lf 134702591025301) (lf 9371720695450234617886) (lf 134702591025301) (lf 134702591025301)) (node (lf 6510223377) (lf 950363986120392742) (lf 6510223377) (lf 6510223377)) (node (lf 974951) (lf 16376463464) (lf 974951) (lf 974951))) (node (node (lf 10551960965571011592206) (lf 927847081589604387) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 105565801365684) (lf 918844280247222312) (lf 105565801365684) (lf 105565801365684)) (node (lf 5973385241) (lf 6789149491433807593480) (lf 5973385241) (lf 5973385241)) (node (lf 3244301) (lf 134153036447786) (lf 3244301) (lf 3244301))))) (node (node (node (node (lf 1138821) (lf 3522845) (lf 134153036496944) (lf 1138821)) (node (lf 55528357437477) (lf 1008918479804039244) (lf 55528357437477) (lf 55528357437477)) (node (lf 17114341567) (lf 7822230229749414133804) (lf 17114341567) (lf 17114341567)) (node (lf 1827037) (lf 101164465455116) (lf 1827037) (lf 1827037))) (node (node (lf 684626317392527492) (lf 3490125) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 59926403964965) (lf 7379535378184181071888) (lf 59926403964965) (lf 59926403964965)) (node (lf 13893181639) (lf 7527172404258653405242) (lf 13893181639) (lf 13893181639)) (node (lf 6778560549) (lf 1099009160492466190) (lf 6778560549) (lf 6778560549))) (node (node (lf 7600770206283894702214) (lf 734170311808974864) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 4362477609) (lf 7379535382582227583000) (lf 4362477609) (lf 4362477609)) (node (lf 130305886822541) (lf 950349691261059092) (lf 130305886822541) (lf 130305886822541)) (node (lf 1067481769849749676) (lf 107763951239216) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 10268893331) (lf 113262784528424) (lf 10268893331) (lf 10268893331)) (node (lf 1107989974287270054) (lf 8265006123018195828766) (lf 1107989974287270054) (lf 1107989974287270054)) (node (lf 679955) (lf 116011228954686) (lf 679955) (lf 679955)) (node (lf 17114816699) (lf 8707655926492527198244) (lf 17114816699) (lf 17114816699)))) (node (node (node (lf 2483101701) (lf 3162411) (lf 936852088934760504) (lf 2483101701)) (node (lf 1368103) (lf 6641512492847125954576) (lf 1368103) (lf 1368103)) (node (lf 175926223028272) (lf 7527172396562072010796) (lf 175926223028272) (lf 175926223028272)) (node (lf 794719) (lf 1098968478427414540) (lf 794719) (lf 794719))) (node (node (lf 13624270987) (lf 3359067) (lf 13624270987) (lf 13624270987)) (node (lf 130303739125901) (lf 7822338300747308433424) (lf 130303739125901) (lf 130303739125901)) (node (lf 128106595147973) (lf 7822320312737077985344) (lf 128106595147973) (lf 128106595147973)) (node (lf 16577798375) (lf 1098975076034150420) (lf 16577798375) (lf 16577798375))) (node (node (lf 79724190736521) (lf 878288798956634136) (lf 79724190736521) (lf 79724190736521)) (node (lf 102816485367955) (lf 9371846792941266337816) (lf 102816485367955) (lf 102816485367955)) (node (lf 131405666967695) (lf 14161428530) (lf 131405666967695) (lf 131405666967695)) (node (lf 7449976881) (lf 129754720993336) (lf 7449976881) (lf 7449976881))) (node (node (lf 10330573028832560971784) (lf 954862082686615587) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 12953526453) (lf 864785690750451752) (lf 12953526453) (lf 12953526453)) (node (lf 729171) (lf 1071984268823871592) (lf 729171) (lf 729171)) (node (lf 141304358953199) (lf 7674728330355460833316) (lf 141304358953199) (lf 141304358953199)))) (node (node (node (lf 13221798021) (lf 3506485) (lf 1044942878306795588) (lf 13221798021)) (node (lf 31338833174537) (lf 7600770206279531741200) (lf 31338833174537) (lf 31338833174537)) (node (lf 1153027620231151792) (lf 7379535397975390371892) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 1013431976714764496) (lf 8707691942095406694412) (lf 1013431976714764496) (lf 1013431976714764496))) (node (node (lf 95117487743109) (lf 3375473) (lf 95117487743109) (lf 95117487743109)) (node (lf 11879669927) (lf 7600770210677578252312) (lf 11879669927) (lf 11879669927)) (node (lf 8560262138234951729288) (lf 9371864833728054919240) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 15638249700) (lf 96768029491236) (lf 15638249700) (lf 15638249700))) (node (node (lf 12013707411) (lf 918841536568459288) (lf 12013707411) (lf 12013707411)) (node (lf 134702591025331) (lf 918821190502776862) (lf 134702591025331) (lf 134702591025331)) (node (lf 6510223439) (lf 950350791846445092) (lf 6510223439) (lf 6510223439)) (node (lf 9224480056519836713138) (lf 130854635290686) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 10671579275) (lf 954865381221548067) (lf 10671579275) (lf 10671579275)) (node (lf 102816351084699) (lf 900822184887795752) (lf 102816351084699) (lf 102816351084699)) (node (lf 2023635) (lf 114358336749576) (lf 2023635) (lf 2023635)) (node (lf 3227907) (lf 6789194546121779052586) (lf 3227907) (lf 3227907)))) (node (node (node (lf 1122313) (lf 3547567) (lf 1099008065410007120) (lf 1122313)) (node (lf 10994736881380184383522) (lf 7084324422609508073488) (lf 10994736881380184383522) (lf 10994736881380184383522)) (node (lf 97926681115943859833552900) (lf 9371846808334429126708) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1990887) (lf 96766553096206) (lf 1990887) (lf 1990887))) (node (node (lf 9961593089371192508422) (lf 3219847) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 16040583335) (lf 7084324427007554584600) (lf 16040583335) (lf 16040583335)) (node (lf 59928551710733) (lf 950360685572194312) (lf 59928551710733) (lf 59928551710733)) (node (lf 15772246187) (lf 129753513033766) (lf 15772246187) (lf 15772246187))) (node (node (lf 117110136283283) (lf 927848736225869854) (lf 117110136283283) (lf 117110136283283)) (node (lf 134702322458773) (lf 7527082316872943042590) (lf 134702322458773) (lf 134702322458773)) (node (lf 123709085573321) (lf 134154579918886) (lf 123709085573321) (lf 123709085573321)) (node (lf 2089207) (lf 17181802604) (lf 2089207) (lf 2089207))) (node (node (lf 87421577519247) (lf 954868679756480547) (lf 87421577519247) (lf 87421577519247)) (node (lf 1564735) (lf 1144024264971190312) (lf 1564735) (lf 1564735)) (node (lf 729161) (lf 8560081958509419560968) (lf 729161) (lf 729161)) (node (lf 3375377) (lf 1099005863836581930) (lf 3375377) (lf 3375377))))) (node (node (node (node (lf 1138823) (lf 3473695) (lf 1099005864239235120) (lf 1138823)) (node (lf 88255274378863047984037892) (lf 1008919579315667022) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 17114325179) (lf 7379535393577343860780) (lf 17114325179) (lf 17114325179)) (node (lf 1810587) (lf 127552744914956) (lf 1810587) (lf 1810587))) (node (node (lf 900803498022609030) (lf 3440975) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 59926672416781) (lf 8264979093723850162192) (lf 59926672416781) (lf 59926672416781)) (node (lf 8486430125394151096454) (lf 9371846811632964010042) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 15638241445) (lf 101165002326036) (lf 15638241445) (lf 15638241445))) (node (node (lf 44531361898509) (lf 810737552788455440) (lf 44531361898509) (lf 44531361898509)) (node (lf 12953460909) (lf 8264979098121896673304) (lf 12953460909) (lf 12953460909)) (node (lf 8707800064226900869260) (lf 950363984912433172) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 7449960527) (lf 130853695766576) (lf 7449960527) (lf 7449960527))) (node (node (lf 10671546515) (lf 900814494413422636) (lf 10671546515) (lf 10671546515)) (node (lf 1107989973884518550) (lf 8265042151815214858270) (lf 1107989973884518550) (lf 1107989973884518550)) (node (lf 1728659) (lf 127557510332520) (lf 1728659) (lf 1728659)) (node (lf 25502367852) (lf 1098976176619536420) (lf 25502367852) (lf 25502367852)))) (node (node (node (lf 4630618117) (lf 3309867) (lf 134153036562488) (lf 4630618117)) (node (lf 10847144904496058220550) (lf 7526956208386795044880) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 106115691421873) (lf 9371846803936382615596) (lf 106115691421873) (lf 106115691421873)) (node (lf 1843423) (lf 846770197829599244) (lf 1843423) (lf 1843423))) (node (node (lf 1155085) (lf 3318163) (lf 1155085) (lf 1155085)) (node (lf 130304812916909) (lf 8265069165716397735952) (lf 130304812916909) (lf 130304812916909)) (node (lf 128106595147913) (lf 7822338327135587500096) (lf 128106595147913) (lf 128106595147913)) (node (lf 16040911015) (lf 8707691946493453205524) (lf 16040911015) (lf 16040911015))) (node (node (lf 114908697043081) (lf 810737553325326360) (lf 114908697043081) (lf 114908697043081)) (node (lf 8929061900174174208146) (lf 9371864807339775852568) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 8191291231262545068174) (lf 1540191) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 7315726385) (lf 12752224318) (lf 7315726385) (lf 7315726385))) (node (node (lf 972861642219094152) (lf 1008905283517022260) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 105565532881048) (lf 954857684640038952) (lf 105565532881048) (lf 105565532881048)) (node (lf 680007) (lf 140753326932051) (lf 680007) (lf 680007)) (node (lf 9445881521099733975230) (lf 1153049058962374692) (lf 9445881521099733975230) (lf 9445881521099733975230)))) (node (node (node (lf 2617319431) (lf 3391803) (lf 134154378772560) (lf 2617319431)) (node (lf 26940786647049) (lf 774698303698042896) (lf 26940786647049) (lf 26940786647049)) (node (lf 565315) (lf 8264979113515059462196) (lf 565315) (lf 565315)) (node (lf 843877) (lf 936852085981970444) (lf 843877) (lf 843877))) (node (node (lf 774698310208405636) (lf 3482023) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 12819243175) (lf 774702701744554008) (lf 12819243175) (lf 12819243175)) (node (lf 5302231115) (lf 9371900862525073948744) (lf 5302231115) (lf 5302231115)) (node (lf 7315742763) (lf 104464611000356) (lf 7315742763) (lf 7315742763))) (node (node (lf 1677893651) (lf 1008895936929988632) (lf 1677893651) (lf 1677893651)) (node (lf 99517816152213) (lf 6641602572536254922782) (lf 99517816152213) (lf 99517816152213)) (node (lf 5436448841) (lf 950363985986175012) (lf 5436448841) (lf 5436448841)) (node (lf 134706416615604) (lf 129755526299716) (lf 134706416615604) (lf 134706416615604))) (node (node (lf 837756402512576650) (lf 1008908582051905594) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 9224227824150620029082) (lf 1008908577555300392) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 2023623) (lf 17180983304) (lf 2023623) (lf 2023623)) (node (lf 3326211) (lf 846777896424374314) (lf 3326211) (lf 3326211)))) (node (node (node (lf 40134926016521) (lf 3293509) (lf 140753864818792) (lf 40134926016521)) (node (lf 12550774955) (lf 7822194185559232315408) (lf 12550774955) (lf 12550774955)) (node (lf 125908377215173) (lf 9371864822732938641460) (lf 125908377215173) (lf 125908377215173)) (node (lf 1925315) (lf 114358739402766) (lf 1925315) (lf 1925315))) (node (node (lf 87420906365063) (lf 3441021) (lf 87420906365063) (lf 87420906365063)) (node (lf 1071961176731369638) (lf 7822194189957278826520) (lf 1071961176731369638) (lf 1071961176731369638)) (node (lf 12249124497688531386436) (lf 1062926485121818636) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 893029) (lf 96768432144426) (lf 893029) (lf 893029))) (node (node (lf 117110136283269) (lf 1008913529518686238) (lf 117110136283269) (lf 117110136283269)) (node (lf 9002839869819446395028) (lf 9371756724247253647390) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 114912724066449) (lf 134154580000816) (lf 114912724066449) (lf 114912724066449)) (node (lf 206716105588792) (lf 6494001601647080685604) (lf 206716105588792) (lf 206716105588792))) (node (node (lf 999903581552427150) (lf 1008911876090232867) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 69823216705567) (lf 1144026463994478632) (lf 69823216705567) (lf 69823216705567)) (node (lf 14564368585) (lf 1044938476770623496) (lf 14564368585) (lf 14564368585)) (node (lf 3490065) (lf 6789203556619568693296) (lf 3490065) (lf 3490065))))) (node (node (node (node (lf 1204363) (lf 3195173) (lf 8707691962986127622194) (lf 1204363)) (node (lf 125906229502117) (lf 1144030862041055267) (lf 125906229502117) (lf 125906229502117)) (node (lf 1564831) (lf 8264979109117012951084) (lf 1564831) (lf 1564831)) (node (lf 1728667) (lf 17181016076) (lf 1728667) (lf 1728667))) (node (node (lf 5033271307) (lf 3375445) (lf 5033271307) (lf 5033271307)) (node (lf 103915728511147) (lf 7600923328666862616592) (lf 103915728511147) (lf 103915728511147)) (node (lf 44535120437257) (lf 9371864826031473524794) (lf 44535120437257) (lf 44535120437257)) (node (lf 16443547845) (lf 16375775252) (lf 16443547845) (lf 16443547845))) (node (node (lf 26939175837705) (lf 878307490117713936) (lf 26939175837705) (lf 26939175837705)) (node (lf 105564995944592) (lf 7600923333064909127704) (lf 105564995944592) (lf 105564995944592)) (node (lf 1695823) (lf 1071972719723921428) (lf 1695823) (lf 1695823)) (node (lf 17114718443) (lf 12617924658) (lf 17114718443) (lf 17114718443))) (node (node (lf 1237127) (lf 927848737165393964) (lf 1237127) (lf 1237127)) (node (lf 31339638497305) (lf 9371864810638310735902) (lf 31339638497305) (lf 31339638497305)) (node (lf 1531272257522515988) (lf 17181597884) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 2089087) (lf 8707691955289546227748) (lf 2089087) (lf 2089087)))) (node (node (node (lf 10000343173) (lf 3178801) (lf 8707908139066776682552) (lf 10000343173)) (node (lf 15503515783) (lf 9371630615761105649680) (lf 15503515783) (lf 15503515783)) (node (lf 141300197744817) (lf 9371864818334892130348) (lf 141300197744817) (lf 141300197744817)) (node (lf 1843297) (lf 6789194529629104635916) (lf 1843297) (lf 1843297))) (node (node (lf 5167521805) (lf 3473761) (lf 5167521805) (lf 5167521805)) (node (lf 130303739076749) (lf 9371954874934276915216) (lf 130303739076749) (lf 130303739076749)) (node (lf 128107668906181) (lf 8265069192104676802624) (lf 128107668906181) (lf 128107668906181)) (node (lf 1908841) (lf 134153036267540) (lf 1908841) (lf 1908841))) (node (node (lf 936828446616682632) (lf 864774695634100248) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 29140480991253) (lf 8265096191712208519192) (lf 29140480991253) (lf 29140480991253)) (node (lf 1712209) (lf 15838576723) (lf 1712209) (lf 1712209)) (node (lf 1657385143260479536) (lf 15839232108) (lf 1657385143260479536) (lf 1657385143260479536))) (node (node (lf 972878684850651272) (lf 864793387331960867) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 11585104751532957843482) (lf 864790088797028392) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 974919) (lf 7231754255613330292744) (lf 974919) (lf 974919)) (node (lf 141304358772929) (lf 6789194543922755797030) (lf 141304358772929) (lf 141304358772929)))) (node (node (node (lf 10134560903) (lf 3244351) (lf 140753059151976) (lf 10134560903)) (node (lf 57727112224777) (lf 900799095143464976) (lf 57727112224777) (lf 57727112224777)) (node (lf 1663171) (lf 7600923348458071916596) (lf 1663171) (lf 1663171)) (node (lf 942187) (lf 134153036201996) (lf 942187) (lf 942187))) (node (node (lf 918828891447050372) (lf 3375481) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 16040468623) (lf 900803493189976088) (lf 16040468623) (lf 16040468623)) (node (lf 13893214411) (lf 9371900864724097204300) (lf 13893214411) (lf 13893214411)) (node (lf 16040960235) (lf 16375906340) (lf 16040960235) (lf 16040960235))) (node (node (lf 3556974613) (lf 107212987236382) (lf 3556974613) (lf 3556974613)) (node (lf 103916265447573) (lf 7527046288075924013086) (lf 103916265447573) (lf 103916265447573)) (node (lf 5436448785) (lf 134154579902500) (lf 5436448785) (lf 5436448785)) (node (lf 134705476960436) (lf 16376266832) (lf 134705476960436) (lf 134705476960436))) (node (node (lf 19059130380) (lf 900827140743299136) (lf 19059130380) (lf 19059130380)) (node (lf 106115557187765) (lf 927847081589604392) (lf 106115557187765) (lf 106115557187765)) (node (lf 1777753) (lf 846766899026231304) (lf 1777753) (lf 1777753)) (node (lf 3178761) (lf 936852087995236394) (lf 3178761) (lf 3178761)))) (node (node (node (lf 79791760605869320014209028) (lf 3457353) (lf 79791760605869320014209028) (lf 79791760605869320014209028)) (node (lf 12550758539) (lf 7084360451406527102992) (lf 12550758539) (lf 12550758539)) (node (lf 125907840311429) (lf 9371900851529957670964) (lf 125907840311429) (lf 125907840311429)) (node (lf 1597603) (lf 17181032462) (lf 1597603) (lf 1597603))) (node (node (lf 113810124972175) (lf 3359103) (lf 113810124972175) (lf 113810124972175)) (node (lf 1071961176328683662) (lf 7084360455804573614104) (lf 1071961176328683662) (lf 1071961176328683662)) (node (lf 12249124497688531337228) (lf 950340894765252622) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 7315497005) (lf 114360618450986) (lf 7315497005) (lf 7315497005))) (node (node (lf 954862087049461892) (lf 94568939094056) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 16577405107) (lf 7600896314765679738910) (lf 16577405107) (lf 16577405107)) (node (lf 8265082710607389065360) (lf 134154580017202) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 2056315) (lf 6789167521225479897124) (lf 2056315) (lf 2056315))) (node (node (lf 352291) (lf 1144019869408149568) (lf 352291) (lf 352291)) (node (lf 12953575611) (lf 1008922871206674472) (lf 12953575611) (lf 12953575611)) (node (lf 14564270233) (lf 1153049057083326472) (lf 14564270233) (lf 14564270233)) (node (lf 3473689) (lf 846777896827027504) (lf 3473689) (lf 3473689)))))) (node (node (node (node (node (lf 90119) (lf 3440925) (lf 936852088397889584) (lf 90119)) (node (lf 1466531) (lf 1144024269602144328) (lf 1466531) (lf 1466531)) (node (lf 12953575583) (lf 7379508371979579588652) (lf 12953575583) (lf 12953575583)) (node (lf 614427) (lf 90169349013516) (lf 614427) (lf 614427))) (node (node (lf 110510650499205) (lf 3391821) (lf 110510650499205) (lf 110510650499205)) (node (lf 26941055131661) (lf 8264952072126085890064) (lf 26941055131661) (lf 26941055131661)) (node (lf 8412670172895966150788) (lf 7822284280641524072506) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 7047258149) (lf 936852086116188174) (lf 7047258149) (lf 7047258149))) (node (node (lf 113810124955783) (lf 3506559) (lf 113810124955783) (lf 113810124955783)) (node (lf 4362477613) (lf 8264952076524132401176) (lf 4362477613) (lf 4362477613)) (node (lf 114912724033677) (lf 1071972719321268238) (lf 114912724033677) (lf 114912724033677)) (node (lf 130307833233580) (lf 101166881374256) (lf 130307833233580) (lf 130307833233580))) (node (node (lf 1677910023) (lf 105564055535656) (lf 1677910023) (lf 1677910023)) (node (lf 16577405095) (lf 7527136360068471586846) (lf 16577405095) (lf 16577405095)) (node (lf 1728595) (lf 1071972722139840568) (lf 1728595) (lf 1728595)) (node (lf 8523833403) (lf 6789194542823244169252) (lf 8523833403) (lf 8523833403)))) (node (node (node (lf 7158066364012550996100) (lf 3211559) (lf 1153051258925187122) (lf 7158066364012550996100)) (node (lf 1026915284114751620) (lf 5829855753602429288464) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 35738356228145) (lf 7822284272944942678060) (lf 35738356228145) (lf 35738356228145)) (node (lf 15101305045) (lf 846766899294666764) (lf 15101305045) (lf 15101305045))) (node (node (lf 13624254603) (lf 3539285) (lf 13624254603) (lf 13624254603)) (node (lf 130303739125925) (lf 7822320286348798918672) (lf 130303739125925) (lf 130303739125925)) (node (lf 99135754527527676485877768) (lf 9371954898024021098554) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 7047274535) (lf 1098971777499217940) (lf 7047274535) (lf 7047274535))) (node (node (lf 10035389090457605750796) (lf 1008913528579162128) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 12550840499) (lf 7600959361861928157208) (lf 12550840499) (lf 12550840499)) (node (lf 100949364644900102929465358) (lf 14966669354) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 1144045712696983758) (lf 104465953177656) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 10330573028832560988180) (lf 878307492533633076) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 4362543129) (lf 9371954882630858309662) (lf 4362543129) (lf 4362543129)) (node (lf 9003002018649834406036) (lf 1062963868517163088) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 14093884494345342271550) (lf 1071960076413943844) (lf 14093884494345342271550) (lf 14093884494345342271550)))) (node (node (node (lf 13221601413) (lf 3309875) (lf 140753864425528) (lf 13221601413)) (node (lf 31339370061863) (lf 7084261372214724771856) (lf 31339370061863) (lf 31339370061863)) (node (lf 869299194305118384) (lf 9371900847131911159852) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 141302345474257) (lf 8707664920497642422284) (lf 141302345474257) (lf 141302345474257))) (node (node (lf 95117487743115) (lf 3228003) (lf 95117487743115) (lf 95117487743115)) (node (lf 8707709976289488486540) (lf 7084261376612771282968) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 8560262142083443769540) (lf 7600977402648716738632) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 7047028777) (lf 140753864130580) (lf 7047028777) (lf 7047028777))) (node (node (lf 3422724115) (lf 900809545872900120) (lf 3422724115) (lf 3422724115)) (node (lf 103916265447603) (lf 837756396002148382) (lf 103916265447603) (lf 103916265447603)) (node (lf 53331750412361) (lf 1999071) (lf 53331750412361) (lf 53331750412361)) (node (lf 16846332147) (lf 114361960628286) (lf 16846332147) (lf 16846332147))) (node (node (lf 483355) (lf 900827140340645946) (lf 483355) (lf 483355)) (node (lf 103916399648923) (lf 1008905279020367912) (lf 103916399648923) (lf 103916399648923)) (node (lf 2023641) (lf 101164197019656) (lf 2023641) (lf 2023641)) (node (lf 141304291655872) (lf 1044938478783889446) (lf 141304291655872) (lf 141304291655872)))) (node (node (node (lf 13355835527) (lf 3473729) (lf 1153049061109858372) (lf 13355835527)) (node (lf 89464347826477860678582280) (lf 1143993478645350416) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 97926090784102505085681668) (lf 7600959377255090946100) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1876163) (lf 1099008060846604300) (lf 1876163) (lf 1876163))) (node (node (lf 43432789811215) (lf 3506553) (lf 43432789811215) (lf 43432789811215)) (node (lf 16040583339) (lf 1143997876691861528) (lf 16040583339) (lf 16040583339)) (node (lf 1679437) (lf 116009617580070) (lf 1679437) (lf 1679437)) (node (lf 16040943819) (lf 104464745218086) (lf 16040943819) (lf 16040943819))) (node (node (lf 5704687637) (lf 878307491057238046) (lf 5704687637) (lf 5704687637)) (node (lf 103915996881045) (lf 6862999530218191224862) (lf 103915996881045) (lf 103915996881045)) (node (lf 114912858317001) (lf 1044951123167608870) (lf 114912858317001) (lf 114912858317001)) (node (lf 17114783987) (lf 17181769832) (lf 17114783987) (lf 17114783987))) (node (node (lf 10551960982613777399830) (lf 927847087293972544) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 105565801365676) (lf 927851479636181032) (lf 105565801365676) (lf 105565801365676)) (node (lf 6510288969) (lf 8560036922513145774088) (lf 6510288969) (lf 6510288969)) (node (lf 3293453) (lf 140750106214442) (lf 3293453) (lf 3293453))))) (node (node (node (node (lf 1204357) (lf 3359007) (lf 140750106263600) (lf 1204357)) (node (lf 55528894308389) (lf 1144026468625399884) (lf 55528894308389) (lf 55528894308389)) (node (lf 140200686117023) (lf 8264952087519248678956) (lf 140200686117023) (lf 140200686117023)) (node (lf 1810643) (lf 12617613324) (lf 1810643) (lf 1810643))) (node (node (lf 7379382255801213173892) (lf 3539277) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 59926403964941) (lf 7527109330774125920272) (lf 59926403964941) (lf 59926403964941)) (node (lf 15503794375) (lf 7600959380553625829434) (lf 15503794375) (lf 15503794375)) (node (lf 15906709733) (lf 140753864081422) (lf 15906709733) (lf 15906709733))) (node (node (lf 1187857) (lf 878285499884830736) (lf 1187857) (lf 1187857)) (node (lf 3288670225) (lf 7527109335172172431384) (lf 3288670225) (lf 3288670225)) (node (lf 130306960629901) (lf 950350790772703252) (lf 130306960629901) (lf 130306960629901)) (node (lf 130307430383788) (lf 114361021104176) (lf 130307430383788) (lf 130307430383788))) (node (node (lf 10671562903) (lf 123158389325864) (lf 10671562903) (lf 10671562903)) (node (lf 1107989974287270038) (lf 9371810767442782191646) (lf 1107989974287270038) (lf 1107989974287270038)) (node (lf 1745107) (lf 116011631607876) (lf 1745107) (lf 1745107)) (node (lf 16846315707) (lf 1098975077107892260) (lf 16846315707) (lf 16846315707)))) (node (node (node (lf 4630585349) (lf 3195179) (lf 1044938479991849016) (lf 4630585349)) (node (lf 1324080283297005574) (lf 6862873421732043227152) (lf 1324080283297005574) (lf 1324080283297005574)) (node (lf 1441187619047669808) (lf 7600959372857044434988) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 778319) (lf 1153011673955860492) (lf 778319) (lf 778319))) (node (node (lf 11476885643) (lf 3391835) (lf 11476885643) (lf 11476885643)) (node (lf 103915728511141) (lf 8265060158517142978576) (lf 103915728511141) (lf 103915728511141)) (node (lf 110514274869385) (lf 8265042170506912530496) (lf 110514274869385) (lf 110514274869385)) (node (lf 15638257863) (lf 1153018271562596372) (lf 15638257863) (lf 15638257863))) (node (node (lf 114908697059465) (lf 774708756306296856) (lf 114908697059465) (lf 114908697059465)) (node (lf 133603213615283) (lf 7600977376260437671960) (lf 133603213615283) (lf 133603213615283)) (node (lf 131405532717199) (lf 14161477688) (lf 131405532717199) (lf 131405532717199)) (node (lf 7449944145) (lf 130854232637496) (lf 7449944145) (lf 7449944145))) (node (node (lf 101715094462601) (lf 954862087988478004) (lf 101715094462601) (lf 101715094462601)) (node (lf 12416622745) (lf 900814488306286632) (lf 12416622745) (lf 12416622745)) (node (lf 729159) (lf 134155989573736) (lf 729159) (lf 729159)) (node (lf 141304358953151) (lf 8560172045895129923620) (lf 141304358953151) (lf 141304358953151)))) (node (node (node (lf 7231862348606289805445) (lf 3522869) (lf 1044949475376562256) (lf 7231862348606289805445)) (node (lf 57728185999399) (lf 7822131135164449013776) (lf 57728185999399) (lf 57728185999399)) (node (lf 1153027620231119024) (lf 7527109350565335220276) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 1153045214564942040) (lf 1098979473543856140) (lf 1153045214564942040) (lf 1153045214564942040))) (node (node (lf 112709673787525) (lf 3408241) (lf 112709673787525) (lf 112709673787525)) (node (lf 12819243179) (lf 7822131139562495524888) (lf 12819243179) (lf 12819243179)) (node (lf 8560262142083443769480) (lf 7822347338732888768584) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 128108541542600) (lf 97867541135396) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 12013723795) (lf 927848735823216664) (lf 12013723795) (lf 12013723795)) (node (lf 103915996995749) (lf 954849988058611742) (lf 103915996995749) (lf 103915996995749)) (node (lf 53331750412305) (lf 950357388916310052) (lf 53331750412305) (lf 53331750412305)) (node (lf 134706483601589) (lf 16376119358) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 12550660251) (lf 954865386523361338) (lf 12550660251) (lf 12550660251)) (node (lf 138001260109995) (lf 918836583665713192) (lf 138001260109995) (lf 138001260109995)) (node (lf 1728663) (lf 127552476479496) (lf 1728663) (lf 1728663)) (node (lf 3252619) (lf 846773498377797674) (lf 3252619) (lf 3252619)))) (node (node (node (lf 40134925950983) (lf 3178821) (lf 1153051260938453072) (lf 40134925950983)) (node (lf 10994736873683535806474) (lf 7379472327789397770256) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 117111747322053) (lf 7600977391653600460852) (lf 117111747322053) (lf 117111747322053)) (node (lf 1892547) (lf 101164599672846) (lf 1892547) (lf 1892547))) (node (node (lf 87420906365067) (lf 3375485) (lf 87420906365067) (lf 87420906365067)) (node (lf 16040386703) (lf 7379472332187444281368) (lf 16040386703) (lf 16040386703)) (node (lf 59928820162629) (lf 116011094310920) (lf 59928820162629) (lf 59928820162629)) (node (lf 9224444023324234301610) (lf 130853024677926) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 99516071190661) (lf 954852741804097566) (lf 99516071190661) (lf 99516071190661)) (node (lf 6936804533563976614036) (lf 7600869293167915466782) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 114912858284177) (lf 140752455024682) (lf 114912858284177) (lf 114912858284177)) (node (lf 2023655) (lf 16376512622) (lf 2023655) (lf 2023655))) (node (node (lf 999886538786652302) (lf 954868685058244672) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 35738356244511) (lf 927853678659469352) (lf 35738356244511) (lf 35738356244511)) (node (lf 5973286937) (lf 846777894142672904) (lf 5973286937) (lf 5973286937)) (node (lf 3408145) (lf 1099008062859870250) (lf 3408145) (lf 3408145))))) (node (node (node (node (lf 1204359) (lf 3490079) (lf 1153049059767681072) (lf 1204359)) (node (lf 88255274414891845003001860) (lf 1144027568137027662) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 12819325087) (lf 7527109346167288709164) (lf 12819325087) (lf 12819325087)) (node (lf 2056415) (lf 129751768203276) (lf 2056415) (lf 2056415))) (node (node (lf 900803498022609028) (lf 3457359) (lf 900803498022609028) (lf 900803498022609028)) (node (lf 59926403915789) (lf 9371783738148436525072) (lf 59926403915789) (lf 59926403915789)) (node (lf 1646665) (lf 7600977394952135344186) (lf 1646665) (lf 1646665)) (node (lf 16443613413) (lf 12617678868) (lf 16443613413) (lf 16443613413))) (node (node (lf 26939175854089) (lf 878300893047848976) (lf 26939175854089) (lf 26939175854089)) (node (lf 11879686289) (lf 9371783742546483036184) (lf 11879686289) (lf 11879686289)) (node (lf 8707854109071898132620) (lf 950367283447365652) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 7449927759) (lf 16376004656) (lf 7449927759) (lf 7449927759))) (node (node (lf 1237139) (lf 900827139401121836) (lf 1237139) (lf 1237139)) (node (lf 1515577) (lf 9371846796239801221150) (lf 1515577) (lf 1515577)) (node (lf 1744981) (lf 129756533588076) (lf 1744981) (lf 1744981)) (node (lf 3113082) (lf 1153019372147982372) (lf 3113082) (lf 3113082)))) (node (node (node (lf 2483200005) (lf 3326251) (lf 140750106329144) (lf 2483200005)) (node (lf 1324114368157466630) (lf 7600743184681767469072) (lf 1324114368157466630) (lf 1324114368157466630)) (node (lf 141300197744829) (lf 7600977387255553949740) (lf 141300197744829) (lf 141300197744829)) (node (lf 1827023) (lf 8707628891700623392780) (lf 1827023) (lf 1827023))) (node (node (lf 1140957195) (lf 3375457) (lf 1140957195) (lf 1140957195)) (node (lf 130304007577741) (lf 9371873810140984098832) (lf 130304007577741) (lf 130304007577741)) (node (lf 119311039013061) (lf 8265060184905422045248) (lf 119311039013061) (lf 119311039013061)) (node (lf 16577781927) (lf 1098979474080727060) (lf 16577781927) (lf 16577781927))) (node (node (lf 114910844559501) (lf 878300893584719896) (lf 114910844559501) (lf 114910844559501)) (node (lf 1482805) (lf 7822347312344609701912) (lf 1482805) (lf 1482805)) (node (lf 8781650092566125297806) (lf 1827004) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 7315529777) (lf 13154877508) (lf 7315529777) (lf 7315529777))) (node (node (lf 972878684850667668) (lf 1008913530995081268) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 1531963) (lf 1008900880973791272) (lf 1531963) (lf 1531963)) (node (lf 974931) (lf 134156392226926) (lf 974931) (lf 974931)) (node (lf 9445881521099197104318) (lf 1099008062457217060) (lf 9445881521099197104318) (lf 9445881521099197104318)))) (node (node (node (lf 4764803079) (lf 3506491) (lf 140751448539216) (lf 4764803079)) (node (lf 57727649128485) (lf 810727101253877776) (lf 57727649128485) (lf 57727649128485)) (node (lf 614467) (lf 9371783757939645825076) (lf 614467) (lf 614467)) (node (lf 876645) (lf 1044938477039058956) (lf 876645) (lf 876645))) (node (node (lf 918813498284261508) (lf 3506545) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 11879637135) (lf 810731499300388888) (lf 11879637135) (lf 11879637135)) (node (lf 7181295691) (lf 9371954905720602493000) (lf 7181295691) (lf 7181295691)) (node (lf 7449960491) (lf 114360215797796) (lf 7449960491) (lf 7449960491))) (node (node (lf 3556941843) (lf 1008913529116033048) (lf 3556941843) (lf 3556941843)) (node (lf 134702322573477) (lf 6862963501421172195358) (lf 134702322573477) (lf 134702322573477)) (node (lf 44535388905489) (lf 1044951123033391140) (lf 44535388905489) (lf 44535388905489)) (node (lf 134706416484532) (lf 16376168516) (lf 134706416484532) (lf 134706416484532))) (node (node (lf 1812111373) (lf 1008913531397734458) (lf 1812111373) (lf 1812111373)) (node (lf 9224227824150619963546) (lf 1144016568389681192) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1630359) (lf 6125057697579801018376) (lf 1630359) (lf 1630359)) (node (lf 3350935) (lf 8560118005998136262698) (lf 3350935) (lf 3350935)))) (node (node (node (lf 40134926082057) (lf 3342661) (lf 140753864851564) (lf 40134926082057)) (node (lf 11611234443) (lf 8264916043329066860560) (lf 11611234443) (lf 11611234443)) (node (lf 117111478853765) (lf 7822347327737772490804) (lf 117111478853765) (lf 117111478853765)) (node (lf 1925283) (lf 127552879132686) (lf 1925283) (lf 1925283))) (node (node (lf 9731956871) (lf 3473789) (lf 9731956871) (lf 9731956871)) (node (lf 1071953479747289230) (lf 8264916047727113371672) (lf 1071953479747289230) (lf 1071953479747289230)) (node (lf 12248998395249496195084) (lf 1062965519932293132) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 7315693645) (lf 101166478721066) (lf 7315693645) (lf 7315693645))) (node (node (lf 810731505810817156) (lf 1144001175226703902) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 9002857884217955877012) (lf 7084387480700872769566) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 123709085556881) (lf 950360688390766642) (lf 123709085556881) (lf 123709085556881)) (node (lf 1693418338057388088) (lf 6789149506826970382372) (lf 1693418338057388088) (lf 1693418338057388088))) (node (node (lf 8191210140077751713934) (lf 1008911880586788928) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 1432179870104240158) (lf 954876376337989672) (lf 1432179870104240158) (lf 1432179870104240158)) (node (lf 14564368537) (lf 134153036169224) (lf 14564368537) (lf 14564368537)) (node (lf 3522833) (lf 8707664940288851722288) (lf 3522833) (lf 3522833))))) (node (node (node (node (lf 1335435) (lf 3227941) (lf 1098979476093993010) (lf 1335435)) (node (lf 125905692565637) (lf 1144030862041055299) (lf 125905692565637) (lf 125905692565637)) (node (lf 2089151) (lf 9371783753541599313964) (lf 2089151) (lf 2089151)) (node (lf 2056395) (lf 6272631652368769122316) (lf 2056395) (lf 2056395))) (node (node (lf 2885804043) (lf 3391829) (lf 2885804043) (lf 2885804043)) (node (lf 97318390292621) (lf 7822284257551779889168) (lf 97318390292621) (lf 97318390292621)) (node (lf 57729259970569) (lf 7822347331036307374138) (lf 57729259970569) (lf 57729259970569)) (node (lf 16443547813) (lf 17181081620) (lf 16443547813) (lf 16443547813))) (node (node (lf 44533509398541) (lf 900827137522073616) (lf 44533509398541) (lf 44533509398541)) (node (lf 1466419) (lf 7822284261949826400280) (lf 1466419) (lf 1466419)) (node (lf 61028331806795) (lf 134154579771412) (lf 61028331806795) (lf 61028331806795)) (node (lf 16040943823) (lf 129754318340146) (lf 16040943823) (lf 16040943823))) (node (node (lf 1253401) (lf 1008900885470511148) (lf 1253401) (lf 1253401)) (node (lf 3825639465) (lf 7822347315643144585246) (lf 3825639465) (lf 3825639465)) (node (lf 134704738771093) (lf 1062965523287736382) (lf 134704738771093) (lf 134704738771093)) (node (lf 69827243728959) (lf 1098979475154468900) (lf 69827243728959) (lf 69827243728959)))) (node (node (node (lf 11074084997) (lf 3211569) (lf 1099005864776106040) (lf 11074084997)) (node (lf 26940786663461) (lf 711647908646338576) (lf 26940786663461) (lf 26940786663461)) (node (lf 106115557171377) (lf 7822347323339725979692) (lf 106115557171377) (lf 106115557171377)) (node (lf 1585320401457315920) (lf 846773496364531724) (lf 1585320401457315920) (lf 1585320401457315920))) (node (node (lf 42334217707533) (lf 3490145) (lf 42334217707533) (lf 42334217707533)) (node (lf 130304812884109) (lf 711652306692849688) (lf 130304812884109) (lf 130304812884109)) (node (lf 128106595131529) (lf 9371873836529263165504) (lf 128106595131529) (lf 128106595131529)) (node (lf 860261) (lf 140750106034196) (lf 860261) (lf 860261))) (node (node (lf 7674638247921714299016) (lf 864780748853870616) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 31339638464533) (lf 9371900836136794882072) (lf 31339638464533) (lf 31339638464533)) (node (lf 44535523156041) (lf 15839420524) (lf 44535523156041) (lf 44535523156041)) (node (lf 1657385143260282928) (lf 15973449838) (lf 1657385143260282928) (lf 1657385143260282928))) (node (node (lf 1269787) (lf 864793393975787578) (lf 1269787) (lf 1269787)) (node (lf 11585104749883086422042) (lf 900818886352863272) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 581655) (lf 78074452492296) (lf 581655) (lf 581655)) (node (lf 17249059040) (lf 8560081975002093977638) (lf 17249059040) (lf 17249059040)))) (node (node (node (lf 11208302727) (lf 3350935) (lf 134156257820780) (lf 11208302727)) (node (lf 31339370061833) (lf 918813493921382416) (lf 31339370061833) (lf 31339370061833)) (node (lf 1613893) (lf 7822284277342989189172) (lf 1613893) (lf 1613893)) (node (lf 106994141370981130044981282) (lf 140750105968652) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 918828891648401540) (lf 3408249) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 12819194023) (lf 918817891967893528) (lf 12819194023) (lf 12819194023)) (node (lf 15772262603) (lf 9371954907919625748556) (lf 15772262603) (lf 15772262603)) (node (lf 16846266603) (lf 17181212708) (lf 16846266603) (lf 16846266603))) (node (node (lf 5704458261) (lf 878300893987373086) (lf 5704458261) (lf 5704458261)) (node (lf 134702859493557) (lf 7600833264370896437278) (lf 134702859493557) (lf 134702859493557)) (node (lf 6510223433) (lf 140752454975524) (lf 6510223433) (lf 6510223433)) (node (lf 2023543) (lf 17181573200) (lf 2023543) (lf 2023543))) (node (node (lf 156132396138508) (lf 918839882200645667) (lf 156132396138508) (lf 156132396138508)) (node (lf 106115557187757) (lf 954868679756480552) (lf 106115557187757) (lf 106115557187757)) (node (lf 6510288981) (lf 7231862342004387381256) (lf 6510288981) (lf 6510288981)) (node (lf 3211529) (lf 1044938479052324906) (lf 3211529) (lf 3211529)))) (node (node (node (lf 84122371432583) (lf 3490121) (lf 84122371432583) (lf 84122371432583)) (node (lf 15772115115) (lf 7379508356586416799760) (lf 15772115115) (lf 15772115115)) (node (lf 8412670172896167502018) (lf 9371954894725486215220) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 8929278100447367282850) (lf 846766899428884494) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 13892722831) (lf 3383707) (lf 13892722831) (lf 13892722831)) (node (lf 1450033) (lf 7379508360984463310872) (lf 1450033) (lf 1450033)) (node (lf 130306155323595) (lf 14161133582) (lf 130306155323595) (lf 130306155323595)) (node (lf 7315497005) (lf 129753781469226) (lf 7315497005) (lf 7315497005))) (node (node (lf 954862087250813060) (lf 107213926793256) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 12819308711) (lf 7822257243650597011486) (lf 12819308711) (lf 12819308711)) (node (lf 941365585509941392) (lf 116011094704184) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 1040507) (lf 846770199440212004) (lf 1040507) (lf 1040507))) (node (node (lf 417827) (lf 1144021520621748288) (lf 417827) (lf 417827)) (node (lf 12953575611) (lf 1144030862041055272) (lf 12953575611) (lf 12953575611)) (node (lf 1008925627771322520) (lf 140753864032264) (lf 1008925627771322520) (lf 1008925627771322520)) (node (lf 3490073) (lf 8560118009296671146032) (lf 3490073) (lf 3490073)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3473693) (lf 1044938479454978096) (lf 77978150488493595035746308)) (node (lf 1351717) (lf 954875282128011340) (lf 1351717) (lf 1351717)) (node (lf 17114341567) (lf 7527082324569524437036) (lf 17114341567) (lf 17114341567)) (node (lf 1007643) (lf 93467883945996) (lf 1007643) (lf 1007643))) (node (node (lf 110511187370117) (lf 3440973) (lf 110511187370117) (lf 110511187370117)) (node (lf 59926672416811) (lf 9371756716550672252944) (lf 59926672416811) (lf 59926672416811)) (node (lf 1630279) (lf 8265006138411358617658) (lf 1630279) (lf 1630279)) (node (lf 7315693637) (lf 1044938477173276686) (lf 7315693637) (lf 7315693637))) (node (node (lf 13892706439) (lf 3539327) (lf 13892706439) (lf 13892706439)) (node (lf 3288702993) (lf 9371756720948718764056) (lf 3288702993) (lf 3288702993)) (node (lf 130306155323533) (lf 134154579722254) (lf 130306155323533) (lf 130306155323533)) (node (lf 1067481769849749676) (lf 12617908272) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 2080563219) (lf 107215269134376) (lf 2080563219) (lf 2080563219)) (node (lf 12819259559) (lf 7600923336363444011038) (lf 12819259559) (lf 12819259559)) (node (lf 696403) (lf 134154580066360) (lf 696403) (lf 696403)) (node (lf 17114816755) (lf 846773497975144484) (lf 17114816755) (lf 17114816755)))) (node (node (node (lf 1089541) (lf 3227943) (lf 140753864376370) (lf 1089541)) (node (lf 1026919682161262724) (lf 684626310882066448) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 1441187619047669808) (lf 8265006130714777223212) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 15101305037) (lf 7231862344203410636812) (lf 15101305037) (lf 15101305037))) (node (node (lf 10403045515) (lf 3359063) (lf 10403045515) (lf 10403045515)) (node (lf 103915460059277) (lf 8265042144118633463824) (lf 103915460059277) (lf 103915460059277)) (node (lf 99135754527527676485861384) (lf 7527172407557188288576) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 7449927719) (lf 6567833605142233874452) (lf 7449927719) (lf 7449927719))) (node (node (lf 10035389090457605750792) (lf 1144003925214478352) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 12148170899) (lf 7822320290746845429784) (lf 12148170899) (lf 12148170899)) (node (lf 100949364644900102929432590) (lf 14161412144) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 7449976937) (lf 114361557975096) (lf 7449976937) (lf 7449976937))) (node (node (lf 84628054252196339615170568) (lf 900827139937992756) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 3825541145) (lf 810742494416699432) (lf 3825541145) (lf 3825541145)) (node (lf 9002984002601856041108) (lf 140751447679056) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 141304358985975) (lf 134153036398628) (lf 141304358985975) (lf 141304358985975)))) (node (node (node (lf 11074183301) (lf 3391797) (lf 1071961177536184382) (lf 11074183301)) (node (lf 26940786663433) (lf 7379409277394614468624) (lf 26940786663433) (lf 26940786663433)) (node (lf 9445602264933595545776) (lf 9371954890327439704108) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 141302345441489) (lf 1098976175008923660) (lf 141302345441489) (lf 141302345441489))) (node (node (lf 112709673787531) (lf 3309923) (lf 112709673787531) (lf 112709673787531)) (node (lf 8707709974640019669132) (lf 7379409281792660979736) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 7969930299079227113608) (lf 7822338331533634011208) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 7047028777) (lf 91270471270436) (lf 7047028777) (lf 7047028777))) (node (node (lf 10134659219) (lf 900803493190197272) (lf 10134659219) (lf 10134659219)) (node (lf 101716973740197) (lf 864777994169024542) (lf 101716973740197) (lf 101716973740197)) (node (lf 5436465225) (lf 2097235) (lf 5436465225) (lf 5436465225)) (node (lf 16443662515) (lf 127556100358206) (lf 16443662515) (lf 16443662515))) (node (node (lf 3959676955) (lf 918841538850160698) (lf 3959676955) (lf 3959676955)) (node (lf 103916399583387) (lf 1144013269854748712) (lf 103916399583387) (lf 103916399583387)) (node (lf 1777815) (lf 12617580552) (lf 1777815) (lf 1777815)) (node (lf 17248813248) (lf 1071960076548161574) (lf 17248813248) (lf 17248813248)))) (node (node (node (lf 13356032135) (lf 3506497) (lf 8707908152260916215888) (lf 13356032135)) (node (lf 1400875) (lf 6641602564839673528336) (lf 1400875) (lf 1400875)) (node (lf 97926681079912863791333380) (lf 7822320306140008218676) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1876131) (lf 1153051256375050252) (lf 1876131) (lf 1876131))) (node (node (lf 43432789794827) (lf 3539321) (lf 43432789794827) (lf 43432789794827)) (node (lf 16040419471) (lf 6641602569237720039448) (lf 16040419471) (lf 16040419471)) (node (lf 59928551710789) (lf 116011228192830) (lf 59928551710789) (lf 59928551710789)) (node (lf 16040943787) (lf 114360350015526) (lf 16040943787) (lf 16040943787))) (node (node (lf 99516071190675) (lf 900827138461597726) (lf 99516071190675) (lf 99516071190675)) (node (lf 134702859460773) (lf 7084360459103108497438) (lf 134702859460773) (lf 134702859460773)) (node (lf 123709085573325) (lf 1062965521677123622) (lf 123709085573325) (lf 123709085573325)) (node (lf 2023667) (lf 130857722298476) (lf 2023667) (lf 2023667))) (node (node (lf 10551960982613777399822) (lf 927847081589628992) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 103916332548268) (lf 954873077803057192) (lf 103916332548268) (lf 103916332548268)) (node (lf 794713) (lf 6789194527430081380360) (lf 794713) (lf 794713)) (node (lf 3211535) (lf 7674728333653995716650) (lf 3211535) (lf 3211535))))) (node (node (node (node (lf 1335429) (lf 3408159) (lf 8707718983484380266544) (lf 1335429)) (node (lf 88253503491431971867082756) (lf 954876381639639118) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 1564859) (lf 9371756731943835041836) (lf 1564859) (lf 1564859)) (node (lf 1810635) (lf 104463000387596) (lf 1810635) (lf 1810635))) (node (node (lf 900799099506311300) (lf 3359055) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 26941055082509) (lf 7600896307069098344464) (lf 26941055082509) (lf 26941055082509)) (node (lf 13490512007) (lf 7822320309438543102010) (lf 13490512007) (lf 13490512007)) (node (lf 16443580645) (lf 90169885884436) (lf 16443580645) (lf 16443580645))) (node (node (lf 9346855575561) (lf 878288798419763216) (lf 9346855575561) (lf 9346855575561)) (node (lf 4362477585) (lf 7600896311467144855576) (lf 4362477585) (lf 4362477585)) (node (lf 8707854109071898132676) (lf 950360686377500692) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1957999) (lf 127555160834096) (lf 1957999) (lf 1957999))) (node (node (lf 10268893319) (lf 139651063988264) (lf 10268893319) (lf 10268893319)) (node (lf 1107986675349635222) (lf 7600959365160463040542) (lf 1107986675349635222) (lf 1107986675349635222)) (node (lf 1728707) (lf 114361826435152) (lf 1728707) (lf 1728707)) (node (lf 16846250171) (lf 1153018272636338212) (lf 16846250171) (lf 16846250171)))) (node (node (node (lf 1409392645) (lf 3244331) (lf 1062952878501363768) (lf 1409392645)) (node (lf 1324114368224616482) (lf 7084234350616960499728) (lf 1324114368224616482) (lf 1324114368224616482)) (node (lf 175926222979120) (lf 7822320301741961707564) (lf 175926222979120) (lf 175926222979120)) (node (lf 1040479) (lf 846767998806310924) (lf 1040479) (lf 1040479))) (node (node (lf 13624500363) (lf 3490139) (lf 13624500363) (lf 13624500363)) (node (lf 130304007577765) (lf 9371864802941729341456) (lf 130304007577765) (lf 130304007577765)) (node (lf 128107132035271) (lf 9371846814931498893376) (lf 128107132035271) (lf 128107132035271)) (node (lf 15638257831) (lf 8707664924895688933396) (lf 15638257831) (lf 15638257831))) (node (node (lf 114910844559503) (lf 878296495538143256) (lf 114910844559503) (lf 114910844559503)) (node (lf 12550824083) (lf 7822338305145354944536) (lf 12550824083) (lf 12550824083)) (node (lf 131405532684431) (lf 1540179) (lf 131405532684431) (lf 131405532684431)) (node (lf 7449944113) (lf 16376070200) (lf 7449944113) (lf 7449944113))) (node (node (lf 101715094446217) (lf 954862082686738484) (lf 101715094446217) (lf 101715094446217)) (node (lf 12953526425) (lf 918828887084204072) (lf 12953526425) (lf 12953526425)) (node (lf 974937) (lf 1071986467847127148) (lf 974937) (lf 974937)) (node (lf 141304358887615) (lf 8707908128071660404772) (lf 141304358887615) (lf 141304358887615)))) (node (node (node (lf 1105927) (lf 3178809) (lf 1062963873886077008) (lf 1105927)) (node (lf 57727112241161) (lf 8264852992934283558928) (lf 57727112241161) (lf 57727112241161)) (node (lf 1153027620096901296) (lf 7600896326860307644468) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 1153045214564942032) (lf 1153022669072302092) (lf 1153045214564942032) (lf 1153045214564942032))) (node (node (lf 112711552868493) (lf 3441009) (lf 112711552868493) (lf 112711552868493)) (node (lf 11879669903) (lf 8264852997332330070040) (lf 11879669903) (lf 11879669903)) (node (lf 8560262142083443753096) (lf 9371873840927309676616) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 15638249672) (lf 101166076067876) (lf 15638249672) (lf 15638249672))) (node (node (lf 7748434236364146507923) (lf 954852741401444376) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 103915996995733) (lf 1008893184392364062) (lf 103915996995733) (lf 103915996995733)) (node (lf 5436465169) (lf 950360687451242532) (lf 5436465169) (lf 5436465169)) (node (lf 134705544077493) (lf 17181425726) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 12550627475) (lf 954865381221621818) (lf 12550627475) (lf 12550627475)) (node (lf 7010609527555859234970) (lf 927843783054671912) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 1827015) (lf 129751499767816) (lf 1827015) (lf 1827015)) (node (lf 3285391) (lf 8707655929791062081578) (lf 3285391) (lf 3285391)))) (node (node (node (lf 22541666230281) (lf 3195205) (lf 1153052360450097232) (lf 22541666230281)) (node (lf 90068884532266470469812234) (lf 7527046280379342618640) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 125907840344261) (lf 7822338320538517733428) (lf 125907840344261) (lf 125907840344261)) (node (lf 1892515) (lf 12617629710) (lf 1892515) (lf 1892515))) (node (node (lf 9731956875) (lf 3391869) (lf 9731956875) (lf 9731956875)) (node (lf 16040583311) (lf 7527046284777389129752) (lf 16040583311) (lf 16040583311)) (node (lf 44535388872717) (lf 134154579673096) (lf 44535388872717) (lf 44535388872717)) (node (lf 1941613) (lf 16375922726) (lf 1941613) (lf 1941613))) (node (node (lf 117108257235077) (lf 954870333990141982) (lf 117108257235077) (lf 117108257235077)) (node (lf 9002857885867424759972) (lf 7822230222052832739358) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 123709085573265) (lf 116011094638640) (lf 123709085573265) (lf 123709085573265)) (node (lf 206716105719896) (lf 17181818990) (lf 206716105719896) (lf 206716105719896))) (node (node (lf 999903581552459926) (lf 954868679756505152) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 69823350956091) (lf 954875276826345512) (lf 69823350956091) (lf 69823350956091)) (node (lf 729113) (lf 8560117987306438590472) (lf 729113) (lf 729113)) (node (lf 3440913) (lf 1153051258388316202) (lf 3440913) (lf 3440913))))) (node (node (node (node (lf 1335431) (lf 3522847) (lf 1099008063262523440) (lf 1335431)) (node (lf 88255274414894044026257412) (lf 1008922875703066708) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 17114325179) (lf 7600896322462261133356) (lf 17114325179) (lf 17114325179)) (node (lf 1728715) (lf 130851279847436) (lf 1728715) (lf 1728715))) (node (node (lf 1006739467) (lf 3490127) (lf 1006739467) (lf 1006739467)) (node (lf 11068532859376786292748) (lf 7379562399781945344016) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 57729259986953) (lf 7822338323837052616762) (lf 57729259986953) (lf 57729259986953)) (node (lf 15906676933) (lf 104463537258516) (lf 15906676933) (lf 15906676933))) (node (node (lf 44531361898505) (lf 878304191582781456) (lf 44531361898505) (lf 44531361898505)) (node (lf 12953460881) (lf 7379562404179991855128) (lf 12953460881) (lf 12953460881)) (node (lf 8707854107422429315212) (lf 1044951121959649300) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 8523735119) (lf 17181311024) (lf 8523735119) (lf 8523735119))) (node (node (lf 10671546503) (lf 918828892922937388) (lf 10671546503) (lf 10671546503)) (node (lf 35737953542185) (lf 7822338308443889827870) (lf 35737953542185) (lf 35737953542185)) (node (lf 1531272257522516036) (lf 130856045215854) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 25502367852) (lf 846777896021721124) (lf 25502367852) (lf 25502367852)))) (node (node (node (lf 4630814725) (lf 3391789) (lf 1153025970560024632) (lf 4630814725)) (node (lf 1368199) (lf 7822104113566684741648) (lf 1368199) (lf 1368199)) (node (lf 106115691389105) (lf 7822338316140471222316) (lf 106115691389105) (lf 106115691389105)) (node (lf 2089183) (lf 1098971776962347020) (lf 2089183) (lf 2089183))) (node (node (lf 1140957189) (lf 3408225) (lf 1140957189) (lf 1140957189)) (node (lf 103915460010125) (lf 8265096187314162008080) (lf 103915460010125) (lf 103915460010125)) (node (lf 128107132035269) (lf 9371864829330008408128) (lf 128107132035269) (lf 128107132035269)) (node (lf 15503777959) (lf 1153022669609173012) (lf 15503777959) (lf 15503777959))) (node (node (lf 114910844559497) (lf 837759151089598488) (lf 114910844559497) (lf 114910844559497)) (node (lf 31339638579237) (lf 8265069170114444247064) (lf 31339638579237) (lf 31339638579237)) (node (lf 8781650092566125265038) (lf 12751364158) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 7047094321) (lf 13960183888) (lf 7047094321) (lf 7047094321))) (node (node (lf 7969822186296669536392) (lf 1144013272338382900) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 34638576115755) (lf 1144008871808172072) (lf 34638576115755) (lf 34638576115755)) (node (lf 679959) (lf 140753461166163) (lf 679959) (lf 679959)) (node (lf 9445881518900173848766) (lf 1153051257985663012) (lf 9445881518900173848766) (lf 9445881518900173848766)))) (node (node (node (lf 2617368583) (lf 3162431) (lf 1062977068025610344) (lf 2617368583)) (node (lf 31338833158153) (lf 837748699420753936) (lf 31338833158153) (lf 31338833158153)) (node (lf 1614019) (lf 7379562419573154644020) (lf 1614019) (lf 1614019)) (node (lf 942181) (lf 1062952875548573708) (lf 942181) (lf 942181))) (node (node (lf 7527046280383705464964) (lf 3539313) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 16040468647) (lf 837753097467265048) (lf 16040468647) (lf 16040468647)) (node (lf 5302214667) (lf 7822347340931912024140) (lf 5302214667) (lf 5302214667)) (node (lf 8255266859) (lf 127554355527716) (lf 8255266859) (lf 8255266859))) (node (node (lf 5704425491) (lf 1144003925751349272) (lf 5704425491) (lf 5704425491)) (node (lf 134702322573461) (lf 7084324430306089467934) (lf 134702322573461) (lf 134702322573461)) (node (lf 6510223437) (lf 1062965521542905892) (lf 6510223437) (lf 6510223437)) (node (lf 1103514964915290292) (lf 127557308317776) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 156132396138508) (lf 1144016570873266234) (lf 156132396138508) (lf 156132396138508)) (node (lf 9224218816401005428890) (lf 900825483422728232) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 2023575) (lf 6493992579054663139336) (lf 2023575) (lf 2023575)) (node (lf 3514795) (lf 8707691958588081111082) (lf 3514795) (lf 3514795)))) (node (node (node (lf 79791760605864921497911300) (lf 3408201) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 102815948431499) (lf 9371720687753653223440) (lf 102815948431499) (lf 102815948431499)) (node (lf 125908377247941) (lf 9371873829932193398836) (lf 125908377247941) (lf 125908377247941)) (node (lf 1990851) (lf 129751902421006) (lf 1990851) (lf 1990851))) (node (node (lf 113809185431687) (lf 3506557) (lf 113809185431687) (lf 113809185431687)) (node (lf 1071961176731369614) (lf 9371720692151699734552) (lf 1071961176731369614) (lf 1071961176731369614)) (node (lf 12249124497688531386380) (lf 1071933684510777356) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 893005) (lf 12617859114) (lf 893005) (lf 893005))) (node (node (lf 954846693886673028) (lf 1144001175226966046) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 9002857885867424645268) (lf 7379535385880762466334) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 123709085524113) (lf 116011094655026) (lf 123709085524113) (lf 123709085524113)) (node (lf 1693418338057388088) (lf 8560036937906308562980) (lf 1693418338057388088) (lf 1693418338057388088))) (node (node (lf 303139) (lf 1008911876090257472) (lf 303139) (lf 303139)) (node (lf 1432213955031851066) (lf 1008919572671741992) (lf 1432213955031851066) (lf 1432213955031851066)) (node (lf 15101272265) (lf 140750105935880) (lf 15101272265) (lf 15101272265)) (node (lf 3408153) (lf 1098976177424842800) (lf 3408153) (lf 3408153))))) (node (node (node (node (lf 1597579) (lf 3309861) (lf 1062952878098710578) (lf 1597579)) (node (lf 125906229436549) (lf 1144030866671910996) (lf 125906229436549) (lf 125906229436549)) (node (lf 17114325151) (lf 7379562415175108132908) (lf 17114325151) (lf 17114325151)) (node (lf 1663131) (lf 6493992581253686394892) (lf 1663131) (lf 1663131))) (node (node (lf 9597722763) (lf 3424597) (lf 9597722763) (lf 9597722763)) (node (lf 130304007577771) (lf 8265006115321614434320) (lf 130304007577771) (lf 130304007577771)) (node (lf 99135754527527676485877828) (lf 8265069188806141919290) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 15369543845) (lf 6493992585651732906004) (lf 15369543845) (lf 15369543845))) (node (node (lf 44533509398537) (lf 918841536031588368) (lf 44533509398537) (lf 44533509398537)) (node (lf 11289668610479358230546) (lf 8265006119719660945432) (lf 11289668610479358230546) (lf 11289668610479358230546)) (node (lf 61028331806735) (lf 14161313828) (lf 61028331806735) (lf 61028331806735)) (node (lf 140203773452495) (lf 16376021042) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 31337759285257) (lf 1008913530458210348) (lf 31337759285257) (lf 31337759285257)) (node (lf 3825639449) (lf 8265069173412979130398) (lf 3825639449) (lf 3825639449)) (node (lf 134704470204565) (lf 1071972722542493758) (lf 134704470204565) (lf 134704470204565)) (node (lf 14093884496544902529118) (lf 936852087592583204) (lf 14093884496544902529118) (lf 14093884496544902529118)))) (node (node (node (lf 13221568645) (lf 3162419) (lf 1153049060304551992) (lf 13221568645)) (node (lf 31338833174565) (lf 6346391609265000529936) (lf 31338833174565) (lf 31338833174565)) (node (lf 141300197728441) (lf 8265069181109560524844) (lf 141300197728441) (lf 141300197728441)) (node (lf 1585320401457315920) (lf 8707655913298387664908) (lf 1585320401457315920) (lf 1585320401457315920))) (node (node (lf 5167489029) (lf 3514795) (lf 5167489029) (lf 5167489029)) (node (lf 6936768500368374268044) (lf 6346391613663047041048) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 128107668971721) (lf 8265096213702441074752) (lf 128107668971721) (lf 128107668971721)) (node (lf 7047258185) (lf 1098992668220456980) (lf 7047258185) (lf 7047258185))) (node (node (lf 936845489248256140) (lf 864774695835664408) (lf 936845489248256140) (lf 936845489248256140)) (node (lf 1387139475112869908) (lf 9371954879332323426328) (lf 1387139475112869908) (lf 1387139475112869908)) (node (lf 53331750412365) (lf 15973638254) (lf 53331750412365) (lf 53331750412365)) (node (lf 1657385142991847472) (lf 1999036) (lf 1657385142991847472) (lf 1657385142991847472))) (node (node (lf 253979) (lf 878307492936286266) (lf 253979) (lf 253979)) (node (lf 94905178124557991190806554) (lf 918833285130780712) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 974871) (lf 846754804398145544) (lf 974871) (lf 974871)) (node (lf 17249059008) (lf 8560118003799113007142) (lf 17249059008) (lf 17249059008)))) (node (node (node (lf 13355786375) (lf 3375425) (lf 140753327587436) (lf 13355786375)) (node (lf 57728186064937) (lf 927820693310341136) (lf 57728186064937) (lf 57728186064937)) (node (lf 46734412161093) (lf 8265006135112823734324) (lf 46734412161093) (lf 46734412161093)) (node (lf 1892581) (lf 1153029266142167052) (lf 1892581) (lf 1892581))) (node (node (lf 1171471) (lf 3424633) (lf 1171471) (lf 1171471)) (node (lf 11476983951) (lf 927825091356852248) (lf 11476983951) (lf 11476983951)) (node (lf 13758980235) (lf 8265096221399022469198) (lf 13758980235) (lf 13758980235)) (node (lf 15906726091) (lf 96768163708966) (lf 15906726091) (lf 15906726091))) (node (node (lf 46732801155093) (lf 837759151492251678) (lf 46732801155093) (lf 46732801155093)) (node (lf 101716973625493) (lf 7822194193255813709854) (lf 101716973625493) (lf 101716973625493)) (node (lf 53331750363153) (lf 950360687585460262) (lf 53331750363153) (lf 53331750363153)) (node (lf 974963) (lf 129757942218856) (lf 974963) (lf 974963))) (node (node (lf 19059081228) (lf 918839882200670272) (lf 19059081228) (lf 19059081228)) (node (lf 103916399665325) (lf 1008911876090232872) (lf 103916399665325) (lf 103916399665325)) (node (lf 5973385289) (lf 8560027915313891016712) (lf 5973385289) (lf 5973385289)) (node (lf 3227913) (lf 1062952877561839658) (lf 3227913) (lf 3227913)))) (node (node (node (lf 110510650499207) (lf 3539273) (lf 110510650499207) (lf 110510650499207)) (node (lf 8633913990596238000266) (lf 7527082309176361648144) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 7822338331541218279556) (lf 7379562422871689527354) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1876069) (lf 846767998940528654) (lf 1876069) (lf 1876069))) (node (node (lf 10671480971) (lf 3408255) (lf 10671480971) (lf 10671480971)) (node (lf 35737416605737) (lf 7527082313574408159256) (lf 35737416605737) (lf 35737416605737)) (node (lf 130305886871749) (lf 950350790370050062) (lf 130305886871749) (lf 130305886871749)) (node (lf 130307900154029) (lf 16375955498) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 1237015) (lf 98966985670696) (lf 1237015) (lf 1237015)) (node (lf 12819308695) (lf 8264979101420431556638) (lf 12819308695) (lf 12819308695)) (node (lf 1008921229322190992) (lf 950363987328352312) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 1007731) (lf 8707628904894762926116) (lf 1007731) (lf 1007731))) (node (node (lf 1351843) (lf 918844288233209928) (lf 1351843) (lf 1351843)) (node (lf 106115691405471) (lf 1144037459110920232) (lf 106115691405471) (lf 106115691405471)) (node (lf 680011) (lf 78074720927756) (lf 680011) (lf 680011)) (node (lf 3522841) (lf 8707691961886615994416) (lf 3522841) (lf 3522841)))))) (node (node (node (node (node (lf 1106053) (lf 3490077) (lf 1062952877964492848) (lf 1106053)) (node (lf 29140078370853) (lf 954875284275494988) (lf 29140078370853) (lf 29140078370853)) (node (lf 12953575583) (lf 7600869300864496861228) (lf 12953575583) (lf 12953575583)) (node (lf 12765696389844098957338) (lf 96766418878476) (lf 12765696389844098957338) (lf 12765696389844098957338))) (node (node (lf 110511187435657) (lf 3457357) (lf 110511187435657) (lf 110511187435657)) (node (lf 24741897609229) (lf 7084387473004291375120) (lf 24741897609229) (lf 24741897609229)) (node (lf 5302198343) (lf 9371810782835944980538) (lf 5302198343) (lf 5302198343)) (node (lf 7315693605) (lf 8781587005880947834894) (lf 7315693605) (lf 7315693605))) (node (node (lf 13892837519) (lf 123158389325859) (lf 13892837519) (lf 13892837519)) (node (lf 35737416572945) (lf 7084387477402337886232) (lf 35737416572945) (lf 35737416572945)) (node (lf 130306960629957) (lf 140751649488910) (lf 130306960629957) (lf 130306960629957)) (node (lf 130307833036972) (lf 104465416306736) (lf 130307833036972) (lf 130307833036972))) (node (node (lf 2080563207) (lf 109964249595944) (lf 2080563207) (lf 2080563207)) (node (lf 855785096216887446) (lf 7822284265248361283614) (lf 855785096216887446) (lf 855785096216887446)) (node (lf 942163) (lf 140749837066296) (lf 942163) (lf 942163)) (node (lf 17114816747) (lf 8560081973902582349860) (lf 17114816747) (lf 17114816747)))) (node (node (node (lf 872488965) (lf 3424553) (lf 882808893406216248) (lf 872488965)) (node (lf 8412526040113556504708) (lf 6346364587667236257808) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 175926223028280) (lf 9371810775139363586092) (lf 175926223028280) (lf 175926223028280)) (node (lf 14832804045) (lf 8707601870102859120652) (lf 14832804045) (lf 14832804045))) (node (node (lf 11476787339) (lf 3424599) (lf 11476787339) (lf 11476787339)) (node (lf 130304812884139) (lf 9371846788543219826704) (lf 130304812884139) (lf 130304812884139)) (node (lf 114912455614661) (lf 7600959383852160712768) (lf 114912455614661) (lf 114912455614661)) (node (lf 16040927463) (lf 6789194534027151147028) (lf 16040927463) (lf 16040927463))) (node (node (lf 10035389090457605734408) (lf 1144021517400522768) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 16308936883) (lf 8265042148516679974936) (lf 16308936883) (lf 16308936883)) (node (lf 131405666967751) (lf 14966718512) (lf 131405666967751) (lf 131405666967751)) (node (lf 7449976913) (lf 127555697705016) (lf 7449976913) (lf 7449976913))) (node (node (lf 10330573028832560988168) (lf 927848737702264884) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 11511056563710483300376) (lf 837764092583575592) (lf 11511056563710483300376) (lf 11511056563710483300376)) (node (lf 9003002017000365523092) (lf 1062977069569114216) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 141304358985967) (lf 140750106165284) (lf 141304358985967) (lf 141304358985967)))) (node (node (node (lf 13221666949) (lf 3424565) (lf 140750240579646) (lf 13221666949)) (node (lf 57727649128487) (lf 7526983229984559317008) (lf 57727649128487) (lf 57727649128487)) (node (lf 1153027620231151800) (lf 7084387492795500675124) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 9445746397716005191888) (lf 846777894411108364) (lf 9445746397716005191888) (lf 9445746397716005191888))) (node (node (lf 112711552835723) (lf 3342691) (lf 112711552835723) (lf 112711552835723)) (node (lf 8707709976289488437388) (lf 7526983234382605828120) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 8560226109437932765320) (lf 8265060189303468556360) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 128108541542600) (lf 93469494558756) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 10403094675) (lf 900827138058944536) (lf 10403094675) (lf 10403094675)) (node (lf 101716973740181) (lf 900806791724859422) (lf 101716973740181) (lf 101716973740181)) (node (lf 44535523123217) (lf 2097375) (lf 44535523123217) (lf 44535523123217)) (node (lf 16846315699) (lf 129755123646526) (lf 16846315699) (lf 16846315699))) (node (node (lf 10671579283) (lf 927848738104918074) (lf 10671579283) (lf 10671579283)) (node (lf 138001394393259) (lf 864793387331960872) (lf 138001394393259) (lf 138001394393259)) (node (lf 1728711) (lf 104462731952136) (lf 1728711) (lf 1728711)) (node (lf 3162371) (lf 1153049059096592422) (lf 3162371) (lf 3162371)))) (node (node (node (lf 7305658333200028598407) (lf 3522881) (lf 1153049061915164752) (lf 7305658333200028598407)) (node (lf 10994520700901422022666) (lf 6862963493724590800912) (lf 10994520700901422022666) (lf 10994520700901422022666)) (node (lf 97926681115941660810297348) (lf 8265042163909842763828) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1925351) (lf 140753864065036) (lf 1925351) (lf 1925351))) (node (node (lf 43432789794823) (lf 3187075) (lf 43432789794823) (lf 43432789794823)) (node (lf 12819161231) (lf 6862963498122637312024) (lf 12819161231) (lf 12819161231)) (node (lf 42336231399437) (lf 950340894362599432) (lf 42336231399437) (lf 42336231399437)) (node (lf 16846250155) (lf 127554489745446) (lf 16846250155) (lf 16846250155))) (node (node (lf 117108257235091) (lf 918841536971112478) (lf 117108257235091) (lf 117108257235091)) (node (lf 134702859460757) (lf 7379508364282998194206) (lf 134702859460757) (lf 134702859460757)) (node (lf 114912858316945) (lf 1071972720931880998) (lf 114912858316945) (lf 114912858316945)) (node (lf 17114783975) (lf 16376496236) (lf 17114783975) (lf 17114783975))) (node (node (lf 10551960982613777367054) (lf 927848738507571264) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 105565801316524) (lf 1008916274136809512) (lf 105565801316524) (lf 105565801316524)) (node (lf 6510288921) (lf 846773496096096264) (lf 6510288921) (lf 6510288921)) (node (lf 3244303) (lf 8560172049193664806954) (lf 3244303) (lf 3244303))))) (node (node (node (node (lf 1597573) (lf 3440927) (lf 8707908134668730171440) (lf 1597573)) (node (lf 88255274414894044227608610) (lf 954876383787122766) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 12819325087) (lf 7084387488397454164012) (lf 12819325087) (lf 12819325087)) (node (lf 2056413) (lf 114358605185036) (lf 2056413) (lf 2056413))) (node (node (lf 900803497552822404) (lf 3408207) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 59926672416805) (lf 7822257235954015617040) (lf 59926672416805) (lf 59926672416805)) (node (lf 13893165191) (lf 8265042167208377647162) (lf 13893165191) (lf 13893165191)) (node (lf 15638241477) (lf 97866467393556) (lf 15638241477) (lf 15638241477))) (node (node (lf 26939175854093) (lf 107212047712272) (lf 26939175854093) (lf 26939175854093)) (node (lf 11215908654132547092496) (lf 7822257240352062128152) (lf 11215908654132547092496) (lf 11215908654132547092496)) (node (lf 8117504253868195217548) (lf 116011094409236) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 8523735147) (lf 129754184122416) (lf 8523735147) (lf 8523735147))) (node (node (lf 1253527) (lf 878304193461829676) (lf 1253527) (lf 1253527)) (node (lf 1107989974287171734) (lf 7822320294045380313118) (lf 1107989974287171734) (lf 1107989974287171734)) (node (lf 1990867) (lf 127555966140499) (lf 1990867) (lf 1990867)) (node (lf 1144052310303654074) (lf 8707664933691781955620) (lf 1144052310303654074) (lf 1144052310303654074)))) (node (node (node (lf 2483134469) (lf 3260715) (lf 1071960077756121144) (lf 2483134469)) (node (lf 10847144904496058220550) (lf 7379382255796850196496) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 106115691421881) (lf 8265042159511796252716) (lf 106115691421881) (lf 106115691421881)) (node (lf 778271) (lf 6494019602851450667020) (lf 778271) (lf 778271))) (node (node (lf 7453250302387237781643) (lf 3539291) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 103915728511117) (lf 7822347307946563190800) (lf 103915728511117) (lf 103915728511117)) (node (lf 114912455614601) (lf 7600977398250670227520) (lf 114912455614601) (lf 114912455614601)) (node (lf 16040911047) (lf 1098976175545794580) (lf 16040911047) (lf 16040911047))) (node (node (lf 97316510998665) (lf 810731499300347928) (lf 97316510998665) (lf 97316510998665)) (node (lf 16308986035) (lf 8265060162915189489688) (lf 16308986035) (lf 16308986035)) (node (lf 8781650092566125297862) (lf 1728700) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 7449747505) (lf 17181376568) (lf 7449747505) (lf 7449747505))) (node (node (lf 828746454143238280) (lf 954870335466537012) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 106115288703129) (lf 927836086473162792) (lf 106115288703129) (lf 106115288703129)) (node (lf 729111) (lf 134156258009196) (lf 729111) (lf 729111)) (node (lf 140204578824383) (lf 1099005863433928740) (lf 140204578824383) (lf 140204578824383)))) (node (node (node (lf 1006706695) (lf 3359035) (lf 1071971073140834384) (lf 1006706695)) (node (lf 31339370061861) (lf 9371657637358869921808) (lf 31339370061861) (lf 31339370061861)) (node (lf 1597507) (lf 7822257255745224917044) (lf 1597507) (lf 1597507)) (node (lf 1153045214564909264) (lf 882808890453426188) (lf 1153045214564909264) (lf 1153045214564909264))) (node (node (lf 112711552835717) (lf 3457393) (lf 112711552835717) (lf 112711552835717)) (node (lf 16040468651) (lf 9371657641756916432920) (lf 16040468651) (lf 16040468651)) (node (lf 1663051) (lf 8265096218100487585864) (lf 1663051) (lf 1663051)) (node (lf 15638233288) (lf 12617809956) (lf 15638233288) (lf 15638233288))) (node (node (lf 1220629) (lf 954870333587488792) (lf 1220629) (lf 1220629)) (node (lf 134702859460787) (lf 1144001175226744862) (lf 134702859460787) (lf 134702859460787)) (node (lf 53331750395977) (lf 116011094540324) (lf 53331750395977) (lf 53331750395977)) (node (lf 134706416615636) (lf 114362363281476) (lf 134706416615636) (lf 134706416615636))) (node (node (lf 12550627467) (lf 954870335869190202) (lf 12550627467) (lf 12550627467)) (node (lf 9224227824150620029098) (lf 954865381221548072) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 2023647) (lf 16375676936) (lf 2023647) (lf 2023647)) (node (lf 3293443) (lf 1098975077510545450) (lf 3293443) (lf 3293443)))) (node (node (node (lf 40133852274697) (lf 3227973) (lf 1153051262549065832) (lf 40133852274697)) (node (lf 10994736881380117200906) (lf 7600833256674315042832) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 112713432342661) (lf 8265060178308352278580) (lf 112713432342661) (lf 112713432342661)) (node (lf 1990891) (lf 104463134605326) (lf 1990891) (lf 1990891))) (node (node (lf 113809185431691) (lf 3416479) (lf 113809185431691) (lf 113809185431691)) (node (lf 855780697633505422) (lf 7600833261072361553944) (lf 855780697633505422) (lf 855780697633505422)) (node (lf 59928551661581) (lf 116011094343692) (lf 59928551661581) (lf 59928551661581)) (node (lf 893035) (lf 17181229094) (lf 893035) (lf 893035))) (node (node (lf 117110136316053) (lf 1008895937332641822) (lf 117110136316053) (lf 117110136316053)) (node (lf 9002857885867424759956) (lf 8264952079822667284510) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 123709085556937) (lf 936845485086998576) (lf 123709085556937) (lf 123709085556937)) (node (lf 206716105719864) (lf 2097396) (lf 206716105719864) (lf 206716105719864))) (node (node (lf 999903581552459918) (lf 954870336271843392) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 69823350956063) (lf 1008918473160097832) (lf 69823350956063) (lf 69823350956063)) (node (lf 15101272277) (lf 1153022668803866632) (lf 15101272277) (lf 15101272277)) (node (lf 3457297) (lf 140753864310826) (lf 3457297) (lf 3457297))))) (node (node (node (node (lf 1597575) (lf 3178789) (lf 1153051258790969392) (lf 1597575)) (node (lf 99517413499013) (lf 1008922877850550356) (lf 99517413499013) (lf 99517413499013)) (node (lf 140200551866527) (lf 7822257251347178405932) (lf 140200551866527) (lf 140200551866527)) (node (lf 2056403) (lf 16375709708) (lf 2056403) (lf 2056403))) (node (node (lf 2885787659) (lf 3539279) (lf 2885787659) (lf 2885787659)) (node (lf 11068532859376786243596) (lf 7527136352371890192400) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 57729796874309) (lf 8265060181606887161914) (lf 57729796874309) (lf 57729796874309)) (node (lf 15906676901) (lf 129752305074196) (lf 15906676901) (lf 15906676901))) (node (node (lf 44533509398543) (lf 864780748316999696) (lf 44533509398543) (lf 44533509398543)) (node (lf 106114751766673) (lf 7527136356769936703512) (lf 106114751766673) (lf 106114751766673)) (node (lf 8707854109071898083468) (lf 1062965520469164052) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 140203773485263) (lf 101167015591986) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 1302679) (lf 918841537910636588) (lf 1302679) (lf 1302679)) (node (lf 4362543157) (lf 8265060166213724373022) (lf 4362543157) (lf 4362543157)) (node (lf 12544182333624451366932) (lf 16376291516) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 3113068) (lf 8560118002699601379364) (lf 3113068) (lf 3113068)))) (node (node (node (lf 9463472261) (lf 3457325) (lf 8560226100085774745656) (lf 9463472261)) (node (lf 1892519) (lf 8264825971336519286800) (lf 1892519) (lf 1892519)) (node (lf 141300197744825) (lf 8265060173910305767468) (lf 141300197744825) (lf 141300197744825)) (node (lf 1826975) (lf 6567833600744187363340) (lf 1826975) (lf 1826975))) (node (node (lf 3020038157) (lf 3440993) (lf 3020038157) (lf 3020038157)) (node (lf 130304812884133) (lf 9371900831738748370960) (lf 130304812884133) (lf 130304812884133)) (node (lf 114912455598217) (lf 7822347334334842257472) (lf 114912455598217) (lf 114912455598217)) (node (lf 9076870068535266164902) (lf 1044938477575929876) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 792713258540826760) (lf 878304192119652376) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 31339638579221) (lf 9371873814539030609944) (lf 31339638579221) (lf 31339638579221)) (node (lf 8781650092016033906830) (lf 14161526846) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 1657385143260479568) (lf 15570796648) (lf 1657385143260479568) (lf 1657385143260479568))) (node (node (lf 972878684850667656) (lf 1144021519816441908) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 11585104751532957909018) (lf 837768490630152232) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 778263) (lf 76974940848136) (lf 778263) (lf 778263)) (node (lf 9408965512754617893054) (lf 140753864261668) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 9597689991) (lf 3211583) (lf 134155989385320) (lf 9597689991)) (node (lf 57728185999397) (lf 864770297587630096) (lf 57728185999397) (lf 57728185999397)) (node (lf 1630403) (lf 7527136372163099492404) (lf 1630403) (lf 1630403)) (node (lf 876647) (lf 1071960074803331084) (lf 876647) (lf 876647))) (node (node (lf 918828891648401546) (lf 3252619) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 12819243151) (lf 864774695634141208) (lf 12819243151) (lf 12819243151)) (node (lf 99740291179273090748661770) (lf 8265096220299510841420) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 7181262891) (lf 129753378816036) (lf 7181262891) (lf 7181262891))) (node (node (lf 1677893637) (lf 1144021517937393688) (lf 1677893637) (lf 1677893637)) (node (lf 103916265447589) (lf 7379472335485979164702) (lf 103916265447589) (lf 103916265447589)) (node (lf 53331750395921) (lf 1071972720797663268) (lf 53331750395921) (lf 53331750395921)) (node (lf 1103514964915290292) (lf 129756331606096) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 19059130388) (lf 1144021520219095098) (lf 19059130388) (lf 19059130388)) (node (lf 9224227823600260169882) (lf 918839882200645672) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 9076798002143725928598) (lf 6789140484234552836104) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 3547567) (lf 1153022671085568042) (lf 3547567) (lf 3547567)))) (node (node (node (lf 79791760605869320014209030) (lf 3424585) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 129205167038635) (lf 6862999522521609830416) (lf 129205167038635) (lf 129205167038635)) (node (lf 117111747289221) (lf 8265096207105371308084) (lf 117111747289221) (lf 117111747289221)) (node (lf 1990819) (lf 16375726094) (lf 1990819) (lf 1990819))) (node (node (lf 10671497359) (lf 3539325) (lf 10671497359) (lf 10671497359)) (node (lf 1071961176731336846) (lf 6862999526919656341528) (lf 1071961176731336846) (lf 1071961176731336846)) (node (lf 12249124496039062568972) (lf 140752454778892) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 892973) (lf 104465013653546) (lf 892973) (lf 892973))) (node (node (lf 954862087250813074) (lf 1144021518340046878) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 12416606375) (lf 7527109338470707314718) (lf 12416606375) (lf 12416606375)) (node (lf 1008921229322191048) (lf 1071972721737187378) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 206715166064696) (lf 6494019616045590200356) (lf 206715166064696) (lf 206715166064696))) (node (node (lf 319523) (lf 1008913531800387648) (lf 319523) (lf 319523)) (node (lf 1432213954964701214) (lf 1144027563506122792) (lf 1432213954964701214) (lf 1432213954964701214)) (node (lf 15101272217) (lf 8707908112678497615880) (lf 15101272217) (lf 15101272217)) (node (lf 3424537) (lf 1153019372953288752) (lf 3424537) (lf 3424537))))) (node (node (node (node (lf 1335443) (lf 3326245) (lf 134153036513330) (lf 1335443)) (node (lf 810742502000967812) (lf 1144037461594194016) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 17114325151) (lf 7527136367765052981292) (lf 17114325151) (lf 17114325151)) (node (lf 2056347) (lf 6567779557548658819084) (lf 2056347) (lf 2056347))) (node (node (lf 10403029131) (lf 3473749) (lf 10403029131) (lf 10403029131)) (node (lf 103915460059301) (lf 9371810759746200797200) (lf 103915460059301) (lf 103915460059301)) (node (lf 99135164195684672269221896) (lf 8265096210403906191418) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 9003074085041038983332) (lf 1098968478964285460) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 10035244958226898321416) (lf 954852740864573456) (lf 10035244958226898321416) (lf 10035244958226898321416)) (node (lf 11289920812058490978322) (lf 9371810764144247308312) (lf 11289920812058490978322) (lf 11289920812058490978322)) (node (lf 100949364644900102929465414) (lf 14966620196) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 17114718439) (lf 17181327410) (lf 17114718439) (lf 17114718439))) (node (node (lf 10330428896601853558792) (lf 878304193998700596) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 35737953443865) (lf 8265096195010743402526) (lf 35737953443865) (lf 35737953443865)) (node (lf 9003002018649834406084) (lf 134154580115518) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 14093884496544902398014) (lf 1044938478649671716) (lf 14093884496544902398014) (lf 14093884496544902398014)))) (node (node (node (lf 10000375941) (lf 3227955) (lf 8781713129760258621496) (lf 10000375941)) (node (lf 22542605918217) (lf 6641539514444890226704) (lf 22542605918217) (lf 22542605918217)) (node (lf 141300197728433) (lf 9371873825534146887724) (lf 141300197728433) (lf 141300197728433)) (node (lf 193520556818520) (lf 1098975075497279500) (lf 193520556818520) (lf 193520556818520))) (node (node (lf 5167751181) (lf 3539297) (lf 5167751181) (lf 5167751181)) (node (lf 8707709976289488486564) (lf 6641539518842936737816) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 128107132035209) (lf 9371900858127027437632) (lf 128107132035209) (lf 128107132035209)) (node (lf 860233) (lf 1099008061383475220) (lf 860233) (lf 860233))) (node (node (lf 936845489248256136) (lf 878307490654584856) (lf 936845489248256136) (lf 936845489248256136)) (node (lf 1387137825643986964) (lf 774706000279437342) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 5436465229) (lf 1998931) (lf 5436465229) (lf 5436465229)) (node (lf 1657384043480219696) (lf 2097340) (lf 1657384043480219696) (lf 1657384043480219696))) (node (node (lf 221203) (lf 900822184887795747) (lf 221203) (lf 221203)) (node (lf 105016045559979) (lf 927840484519739432) (lf 105016045559979) (lf 105016045559979)) (node (lf 103367511432038938879508502) (lf 90169080578056) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 141304291655872) (lf 882808892198256678) (lf 141304291655872) (lf 141304291655872)))) (node (node (node (lf 10134610055) (lf 3408193) (lf 134156392038510) (lf 10134610055)) (node (lf 57727649128457) (lf 954842291477217296) (lf 57727649128457) (lf 57727649128457)) (node (lf 55530505183301) (lf 9371810779537410097204) (lf 55530505183301) (lf 55530505183301)) (node (lf 1925349) (lf 8707800028486463782924) (lf 1925349) (lf 1925349))) (node (node (lf 17043571204107) (lf 3449251) (lf 17043571204107) (lf 17043571204107)) (node (lf 16040419495) (lf 954846689523728408) (lf 16040419495) (lf 16040419495)) (node (lf 13893197963) (lf 9371900865823608832078) (lf 13893197963) (lf 13893197963)) (node (lf 15906726059) (lf 101166210285606) (lf 15906726059) (lf 15906726059))) (node (node (lf 3556941829) (lf 878304192522305566) (lf 3556941829) (lf 3556941829)) (node (lf 134702591025317) (lf 8264916051025648255006) (lf 134702591025317) (lf 134702591025317)) (node (lf 5436416017) (lf 116011094556710) (lf 5436416017) (lf 5436416017)) (node (lf 1040503) (lf 130857453863016) (lf 1040503) (lf 1040503))) (node (node (lf 1302559) (lf 918841539252813888) (lf 1302559) (lf 1302559)) (node (lf 106115557138605) (lf 1144019866924613672) (lf 106115557138605) (lf 106115557138605)) (node (lf 729173) (lf 6494001586253917896712) (lf 729173) (lf 729173)) (node (lf 3293449) (lf 1071960076816597034) (lf 3293449) (lf 3293449)))) (node (node (node (lf 110511187370119) (lf 3342667) (lf 110511187370119) (lf 110511187370119)) (node (lf 1417261) (lf 7600869285471334072336) (lf 1417261) (lf 1417261)) (node (lf 8412634141899923931268) (lf 7527136375461634375738) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7315726437) (lf 7674674275065304383502) (lf 7315726437) (lf 7315726437))) (node (node (lf 113810124955787) (lf 3441023) (lf 113810124955787) (lf 113810124955787)) (node (lf 3288703017) (lf 7600869289869380583448) (lf 3288703017) (lf 3288703017)) (node (lf 130305886871693) (lf 950360685974847502) (lf 130305886871693) (lf 130305886871693)) (node (lf 130307497500845) (lf 17181261866) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 1677910035) (lf 102258474024995) (lf 1677910035) (lf 1677910035)) (node (lf 16577454265) (lf 9371783745845017919518) (lf 16577454265) (lf 16577454265)) (node (lf 1008921229322158224) (lf 1044951124375568440) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 1007723) (lf 1098971778572959780) (lf 1007723) (lf 1007723))) (node (node (lf 1368227) (lf 954873085252239432) (lf 1368227) (lf 1368227)) (node (lf 140200686117051) (lf 6862999537914772619308) (lf 140200686117051) (lf 140200686117051)) (node (lf 1007699) (lf 846754804666581004) (lf 1007699) (lf 1007699)) (node (lf 3375389) (lf 1098979475959775280) (lf 3375389) (lf 3375389)))))))
set_option maxRecDepth 524288 in
private def p39720 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x47e631b84032276015c0f8513b8c6e100c8d4913b038e008a1fec3fd20f547de07d9098a36f217443288fb117a202c45d91b703c544562c59114a3eb462c0c088bf03c620564348814a3e718942b98648a3e3179c8c581a323df22dc8f6c8df0fed47ae47788ed0f2947a643288bd117618fa8a5d14b03c5451e8a388f8a3cf217421251e5882641ea8f1c63723c3104c89e51b5a36a112a8efc635081607b430f87b0a3bb1e1c3c2867aa3b700fc0b991d9803203628ebc58f0f0a1d228eac6350f12105c3db51d38b16189c2d151d18b16168a2cfc46b0b3d473e314885d116623ac21486410e661e528e6c68b0e05472e05881d8a39303740ec80b1026d471e2c5859ea38b22f445d51c38386075a8e0c1d7237f454c3fa4093837a06048a081e2812302440038092a37b202c47d885d085146ee35391b98d161b2a8dbc5af0c7d46d616a838ea2a30c8c8a851b38e321c7c33d51b185be0f328d7c15b22bf16148af51ad86460f328d5c7810f25469631691a4a2c318b48b051a98c6e100c8d3c19703d9469631f88b311f6458640588f922c1468e18c830d1e09468645e880703ad467e0e480eb03d5459e2f0858522cd467645d88bd10c945a68b4889aa33722cc856c8fb11f13d468568f50a3330c8c1c5519782c645ba8cac40f232718dc0cb907aa2c70fbc8b15191846e0e428c7c1d722f345e4403518d88020e2a8c5c5e70c7d46263cf88f911f6461e42e8426a30b0fbc317914322da23b42d688ef116a18fa8c1c4890995460647788eca2ff18bc1f581c503c545f6478889d0b3145ee4509179917a23d43c951778e0e45d605c91738dea384a43ac89b11de21d28b8d09b20f1227646f889ca2df16142ed8599214e41e28b6c62d0ef6450c3cf916b91da45a647788fca2cf16640d19165913623bc3fa51638c5a1dec8a188ed11de203447e916183c616f43cf515f8b32457644e88df1006075a8adc7930c7e426e84d88eca2b3063c0d9515781c60492409c8bd1025455684e81d6a2a723bc4005151882a45128a7c0690249453645d88bd11c5452e21391499016451e47d885ca28b063c3b4838aa2871dec3c9514183ae202c89fc8fb0ffd44f60c5907aa1b318c486c513b839207b2108c035042144e6313846b0b4144de1d185ed034d44d626f9092904301d441088e70fb11ace35a86b30bad44ce3c491318ed21ec2897c03f01b144b6471912b917a1fea894c7990f79449e13883e6a24b174c262483d907a205a88ec6992239448e3458704a24309fc381511f8d261c0a88ec59d0eb1446e36f80a1055209f206dc6930e1102ae055862081af035c00480daa2331a2c88bc6ad0d9120ae32f86670d91208e10191188ca31a643a8422f80aa07d4411822f0ca2195c107910b222d208e0fa88211046239c47488171056083c3299116a23305241aa90e2a22f026c13551158c46168a889c6ab0989444622884ef08d1443e3468750a21b09fc1f3510b9052205a438c8b110e1442627f850b0c41441e2468022903707d4140809b04ce20b446b881b042944162f885d6a2071a2c36451018d1a1b22856c047215943fe36c8702a1fb073c0e68022a1f70fec1e647c78f8e0012116c1f70d4a08b287cc1cd07a143de34b8702a1eb07f40228363044d20f6473883c8ffb069c3ebc7d70ff9018e03185d68907115424142b583fa010415a821ea1e7239c41048c783fa012434e8224904b1a9c36447cb8f9620923e9d0f10da220cc32d87d3118d14b622b80630a5a1abc24850f18da209a2877c7010dbb1b6c36e8620847319ec01182390cf6008c3b58199071d43b604b828304cd43ae474882aa1d3050c18e48418dbe1c0a3e6c7cd1081439e22a80490d3a11fa872c1f7045920a647388288a2f17141c745118a2e183428847e391621f8a437c8d710dd438e3a28330846707dc11950e183fa012434e8222a1bf235c40d50dd8d0e00cc10a50db8dd202b413e48c38f96230c32d50d98c4617bc324470b85761c1e383865f0e15435e47d880aa1ab1d141a98754a1a7154435f9064899b014426650d18d221b1a867c0ad0c4143363a290cb8d1a1d3a864c75f0eea10ac46e88df10c1431e35f86c1168d431647090c391a221e2860c6310bea15d432450bf8d7e2b12367c6bf16cd1b36367865d0d9942f6318858b0bde175a85dc2470476377285cc6310aca136429850b78c66425285ac0a10536034225cc4b90952175a859c78d0f1619ea858d08303e642be0e48022899b1a8c11844c7899a170426350ad88aa167434c84828dc31b8c3708620a15717e40da50a98bf206da853c8b5214b23bc44d50a383aa428644e88df1005427e0ea863d213b200484dc8ef1169225631a85d70f4a18823eac7d5112916de2de85b70f3d4266319848909b2158c29850978c6215a484ac4890a69424e24486310ad214c2848c7890f65423e318856f0c4a191a846c6350ed21e243db82e507a5422e3c487470661422631781c50f060794843c79f102622f448150858dd218820dcc1b90b8a06ba1e7c3c5015609f21e6c3cf0c3e0f32841c191038e07ca840c68d0d8d41fe1cb8426a0fb0c342ac80b9024541ee0e581eca0f318a42ed863ea0ef18a42b08e258bce18ea051c09f014618826edc1f5042136e66ed802f005236e26edce25004e376a83ac03f01a5) (ReplayFast.packedGroup 6 0x18b484351898bda16140ad859922c349043b850898c5a4622698c77b22b52ed616f8386976716140ad859882d305c40b48022976318dc0cb81cb03e52ebe35f84a29757070c9024ba78ba617441c54ba581720752568c63515a12cfe26c862095a3104491d437386ea0ddc1b94a51831e0eac1c3838b0b8648fc11a81b502d6008a4bdc6290ef6485a4bcd12d0ee106be5d98631035e48045d381c3174a34c43c0926112f22b448d78bb121b2188c29c8bab0c9629443dc843f176a1d7c4bd8b3f07e245848448f0711f6043c3ff81d892f7065c0f880dd0ebe18b42f6879311da23d447788bd11b61fac47e88070ee21db43ce81d70e5a06740924979976648045d381c3174a49841f28baf1a6206bc4bc897b031e48f40d98b3f029e0d3489f9145176949862f785f7176246bc568522582c6457a5d7cba5240206bc1d483e4974b48045d38bb30c6206bc5d28d31088e110c3dc8bb51e620fc459f819703e2041c16c8baf0e2a3cea5d2d201174e070c5d981af07260eb41d48ad1174a17b479f87b9176a1d7c9309204a4032ecc0d79195167e06f491283d9174a48048998bb50ef61e4c47a88bd100e075c902814f02c62b4492b8bb0a2670fe431887b9226548060d79225232a2cfc1fc8bb30c620e4c21e83ad22662b445da85ed24021d7c930c7711002497e47788daa44b06bc1fc925f15a248942219261174a0c8c931c3cd07130b241c3c3870baa0e22930c39d1e4148965d981af0c6249845d885ef0c46192c3dc8bb50ebe465459f925f15a206f41c983a9244a2e9446f8803240949868ca8b3f24be2b440c0862f035e0fe45d9815b22ce0e4c22387b924862ed292fd195167e06f40d783f91766063c2fb83ad0366111c0a787b9176a463e3bd918ea4bb201c45e88f4a4871dec3af85850bbe490a92dd2090ed9421e84381e29a6310040d74bb397661794314863f116a23bc4768d3123562e9a92cc6cd1e6d495e0c792558be606ca8b0c78322c1494e2f286290c7e48be45a91e591de23b48d54d31835e2ecc2f286290c7e22d4477889b10020fe48ca8b3f037a34c45689201240a2e941d48323088e110c1e682c90f761da41c451a78c1e18441e84d31a32a2cfc0de81af07f2063c1d692070366170c2f9838b17620c8c2c28ba5175b058c2cc4ba98b0a16622d1c411226506be8d38ba9035e2eb456883a31a622cfc0de91af1762162c2f790d91756294418c922f061a0ec4782835b06b2168a8d7c5ed235d34c65d481af0c62065c8f28d3107c6468c52852518ebe0fb48c4524983c645242154d31835e18c40cb91e524912eb60d7818f0bee34c459f81bd24a2469c0d786310bee19245d58a5117520f9c8d14baba18215cc5d586cd175a1c1c35f91c98dea3d72698c1af0c6217dc0c78ba923ca2e9c0e183e31a6247245d29251875606cc0a7816f1762177c8af51c9872e46ac47688ef10be23f48e4524f8c5a1d7c1f68783061a1e7c926d147085149260d791a721822eac36686bf07c63cda0d7cba9176618a490c88b3117623ec45e880b11f221940d78ad10746472459f81bd030245fc0f18ba707d20fbc5da863524771f1489951c98c6e065c8f28ba7239210b40f880f7061a29428a8c10f085106be5d981af167e06f40c78629243222d447788ed1002075c0a79249036617cc5d881632356450c5d28ba722a22ed2903c14f03ad06be5d48637031e47945d38629243222d44778801117622f443291c3029e22cc47d88f9239207c407b8a51117e21a43f981af0726488a0d7ca5101ba063c5d481af036601a42fc8bab0aba0c3409251c987d210745da875f0f061e7a8d3d1a72476188c59f8bb1037a177c8af91af029e058c5688ba5031e17dc1d581b2a34f2ea45d98629243222d445d88b711de22f446f880110ca1fdc8d38a51249a2b441d19207226e10b4213811907d2076430481bd167d469e5d986291752486445b88df0fee22ec45e8865116a23bc40088b311f6202c9268ad10746481c89b8069085a109c17d83e90c122cfc0de91c903c118263088609234d481e0be8181240e2cfa926cbb30c522ea490c88b511de23b4400818f240e2cfc0de81d7029e49240d985c30be62ec40b1916323562e945da8ba7249710448cc524987560f9c923c7c51e7d491604390a8a40f18443049206a487166444d88a111de22f446d88fd11ea1db43ce87250f21490685288daa47f020403d8022a47b18dc0cb91e50bee0eb40db81b307ca05ac8fc51fd875a47f291dc1970c6e18440f683e9083a2ed48b6c75f22d9456e31485e522b521464778850a473236c3b852378e3248ca91ad0ad11b1229647d88a50b7d48ce3b187670cf548be91790c117561b34918c6bf1e4d48be5288ba906320c34781486790d2219a916c90111272344449522b82b6459a914c60303b1489e03781a6a44b17b446e8770a4470c34216522182b6068a90fc0d70172386290ec0b91c25486e1d781b8a433179431f52178f3e466c31f52158c6e105c83d521382de168a908c5e9241f1afc3ba520d86460dba8b0c3f1038a458231dc5e30ab618ea905c58f0c4148262dc84a2a40f10640f6520582b2075a901c315088948060de83d903ae05645d251ff8d22088289fc1bd0ef60fc40eb913f22c147f60d981b7007247e28fdc1d7227e23e21fec63707f9)) (q (ReplayFast.packedGroup 6 0x8860fe8220844707f4111421f83fa087a326c6310c99192e318864a8c9318c432446478c62191a2d3c58b0b4d16862c585a08b4b162c2d244e188b2138223ec45508f94bf604f907488ff115423f45318c6614c2327c6310c9d124622b849084fb080413e45338c6614ca297c6330a5d14d631985348a6f18cc29b47b78c6a1eda3d9c6350f650cc6101833083e318dc0f841ed8c6e07b20f7c63703dd1ec631a87b08f6b18d43da4a698bea29a2975c40f1761475e3b191d6a237080488d50db8402436a847c5f5211d420e31b9082a597065c95ec41903e718dc0f952af8916175a8e4c1e10c0614828cfc4890ad6132a8c5c70722fb1bd47b44e258bce18a40d391ef1c4944e626c8512984b48d43b84c23883a1822610c68d0e9e307e33486c88ff71b143fd4c1d8c6612242eb4c01836606dc0b3923e95d318dc8cf4a698c62472247cc30b0e7921de957887691db23d4444c8bd1111168e2c285a29177228447a489b837a075a2d1c79302c645f2078c1af11da2ba407885a3184617bc2f88c25183a1fde314918b117622dc45e88df11c61fdc5aa45a39766226c47788b50b4630742fa8c2510f318a48c545a3874a01cc36285a281e323b457481af074a03c4360887911f2308c31181af21b243042b78a6906320c2c60048f98bda2ecc920877690f306bc36080f111da2ba41d28c1d00e6168c61186230ff701cc2f683a510f216f43b9c1a70ff622f447187768b4717b40ad8bb30b46226c2de88ef0fea06922d1c5ed176649043b940f191da2ba42f681af074a23e431a8c250c52462c45a88bb116e23bc45e88df1136238c3fb8b55183a2ecc611858b0f8a1b043ba85bd23e2168c0a783e32272307c38386f520b903ae07580f100452ece2f68bb296ab17b41d280730d8a4af2476c8f90c6a06bc47685f70bf2307436287c50d9a168c1f1905891db23e431a81af11da1b045aa83e3184229a418c830b200a300436691c98c4a15bc3244c2196aa0f8c0d786c111da23e431a91f3183e1c1c37a90550d9a43042ba860d209a4a3c29f8c20980329a460f870701ae1bd405c8e3c96ab06bc36088ed11f218d45aa862321b23004534831906163c34366856f183e1c1c613c6f51e1d30060d786c123e6430460f87070d9a47225aac8f9181e2d540de8c230bbe48946004c0f83164852476c8f90c6a30942f287c50c7e22d447788ed0b4646ac607463f8c5218fa600d275180123e60d78c270c5a1d7c9758ae9074a17b48c48c2311f217bc2f88c25183a4b2c8c552fba382067a935c18124d521e62c585ed074a1b1497c87750b76238447188d1117a21e43fd84a1033e116c0a785a0a5f317b41d280730d8a4bb60d3912da25a1dd2975cc270ebe18b40d788f90bb217dc2fc8c25183a1b1497548f9a5da30943188c27035e1ef436088f91846188c32548f98ebe1dec31685850bbe1db446c88db11f623bc47c889b11da1e742ca87910e2a116c37686f51842307c26c92f78c4a1594286513d8c6244f2932c75f24c94bd63af877b0bbe1dc4979c8db25e323bc4768792a5df236c3b652ed984e06bc36085e50ebe18b4975c63f25d322ec45e88e30ed94b9e1d5816f24ad4b96317818103c54b8e0ad91c290cb22ec45e886525c30e8421651ff83fa47fa96fc14f0365202e1f5914b0b5e202a212d14708494b762b3850ca5b7237c43b52d9a3de067a404c86910114b5e0ad819f237e470a95ed2bd034d4b560c592d3810e06c2968c35b06ce06ca928c62d0f064942967c77511b24b3647d862d11f21e7a965c6c5259120fe46b883ea59345343ba51a58f06070c1f891a50b5e16b484347ed80e21fb2960c18b0c6e107496052c58c6e4b12898c637083a44c2963c6370c224b1620f81eca12b18dc84a52c38196008a84ac1072129165e2c28596a58303dc0f852bf82b2459a924c62f2491202e317842b10ba218447d88df101623740f192bd8b7a1dd295dd15310bd4ae618492b7874210aa95ac6c120251fb693f812510ee237c3f652b3890e128a958c8dd255f237c46652ad82c6075a3e7c00511621f3a93ac41124e94aae2068f4ca3eb06f431791f4a5531a2c33d52a78302068a952c1cf09ba1882951c6c10eed4a8603681a6a53f18d42d145998b0a053c2cc529d916a2006477880103b14a6e0d786c124b14a660c785d6a52f063c0d84bad8b0a2eb294ac5f9010e050409f809d01b2010c01f84c52527174c0d847eba2a61faa3fcd0c30ff14a4646e88df24e54a3e07d9092a4f749ec47048a1917a2282946c6cd1ec51fce43487f2911b23ec44641a980da01c4575419f835216bc0cf528b8ebe49c28f0c63123c14a2685688c8a50f18140eb52858b0a177c5d6459f8b16167a941c0b90a82048a940c58b227149fe36285e900e2121c2a384a2a4ef18a41ca9276a4fb0c24216519d8c5248648ce907ea4f71cf4467c8d1119d49e631483a124ef4864184926ca4eb0c8c933527390c210b283dc63720f548862f0922083d7062c31b81eb036e06cc0758165247d49c63608774a4df09447ca526d917622f4432842ca4d71e043af9200a4d3056c0eb514b8c5e452a933c3ab2289484e2c59212a4cb450c3b8925fa4be23b2930c3eb0302109c8a4917ea47b460442f523b82b2481490bd1bf0345423620881cb211a2ec2900c3f1210f) (q (ReplayFast.packedGroup 6 0x50862808706a5470e9495153bb81c64eec291541f81c60782a0ec3a5035d506e20291dd0f6150662008444a82f1b040d7481f90e6207a38bc71d0e2e19ea2ffc6bf0bd21d7c31684d1090e1c5428f8891112616fc48085ff0f39505637a87071e71504e43d88f4a8231c543bd90ad276e1e8406e83e903e1503e0de81e2a81b12442eb540b91d61e42a04c8891205501e920876ca7e71e0442d45bf91064b6c2df8775094605f41c993f281fb072407e92bca80b1d4ca01c1631d7150063ff90d7111a4f0e9e181e0820b123c08290b8a7ff4a0c39484f4a7fb1a3484093fb8cd21d429fcc7430ea14fde04e80d0a7eb1e243db53f380d206da9f8c18f036d4fbe244852ea7db1b041cd8776a7d7454c8c09320a7d3189c2d0845b26094f9e30084f4a7cb220c96d9304a7c723d49f0d1c50c814f7e268885aa7bb17540d953db890e4ad29ecc0f500454cae9958ba8a7af07cc9eac0fd0202008a600c4871801496e03886c524b54f4e29281130e794f461978748a79f4b6c441933ea79b136429b53cb8d3a120a9e4c70d0f6943361b590cd06e94f1e44988b8a78b062c0db53c38b7614829e0c5b90a414efe390852ea77b1c5429285230b764eee30181e0a7730c2c0d753b7a15a22349dac77b0e2a1e742dc8524a7671b6438253b18ba214da9d7c0d722ed4eb61f481e2a757116c2795161a2c22ea29d4c04308fd4e9e45d8790a74b147c916879ca747060407181a1269f47b49a753a18baa07b29cfc19727354e7624380e3269e4b6c25151f9a3f213d29cdc41903d94e660cb8769083a0e2a9cbc5bb034d4e5601e808aa72702c428a53918ed210743db538f89ea4e364438804a717015c04553898ef64dd63af93749803038c600537d8dea4df29c3c08b270b004c0b95383883e4e063c487b0a6ff035c9bec0b91cc94dee3bd879ca6f30e740d193778b7a1dc29bac7150f394dce35c84c8a6e300fc068536fa2c24a129b6c765064e1d229b5c6010f394da6302879ea6cf09e41e950bb8bde42ea9b2d1e511f94d862f69360a6c71dec8bd8bb2a6c30e74932535f9126148a9aec77b26b71d7c3ce5359839607ca9abc01902e54d068769340a6ab0d3c1c35353806e143a9a8c68d210219a43a7531b83264c6a9a7c80f112230029a6c01101154d2e3c186e18ebe1e7a295c6e10a5613829a4c45d26654d1e26e850e92f71d7c4bd5345890e14829a1c03d08f94d06878808aa67f1afc92d533d813a036284fc199213d44d60779134a65f4cbc44c533b81f614ca851c15b21462eca99cc0fb027d4cde0c081bd03c14cd63bd8790a66741e48538594a66318fc0de88b3265f435c0f0532da33618fa995d0a5116a18fa994c8b50c794c9e28f87370fab1f544694baf890e2eba992c75f0ef61e7a991c61d0a6d4c869438792a63f1bd439d531d91e21e4a98dc32502994c6634c847ea47349042ca475989b214ba3a9c7590cc21d4a8b3c5e11752459c85285bd24714c5e2688520a62b180c29053138c7a429c5d4531183220532987c3e903e54c363e788a8914b1da43d84495892a2292985c5ed02b645965d9916503414c265d384c4a60b4c143b6530391064c0a983c0490d3a089a8a6d14d0c794c162dc849ca6071afc3bb52b589a2147a935c323070d48668e391d102e211fa8fcc6010f2947c6023847ea27744ec06051e981ee4baa8e4c6ed0a2546de38a851e88f71a3c23d513b8f921f82888c489098543c601c803d0b4143b60cc805d0bad43a637a8f56a1bb053c2d250bb8c46191a858c0450b49427e0c98022980318ac8e448fb8be630023e9c1f90fa51fb62a387ec91df065c89d48e9832e47e2314c62923e1239e31491e8812718bc04948df8c5246da46ec6372161235e314909e91a3071493548c586124ad2108c689042123063149218917b1a1488848b1848a42ea457c1fb21d1133612684cc915b07e487648ab83f243c2434c1f521b9079631781e4845707dc115431f83f60c7a190c1fb06410c760fd831c84d707e4135426783f2099a136c1f904d909a60fc826884df07e4137446588a21192233c45108cd118e228846288d31144234420f83ea083a10ac1f50429148631585208b2b16142ca46418c5219023cfc62d0f3d078631781e083cf18bc0f347a18c5a1e823cec62d0f39149631585248a3f18ac28f45238c56148a109c1f5042508360fa820c909721a442548a7917a229a3f8c8bd0fe1201e45e880690f722f443d47c991ae1f223eec8d70fb921b6474886c903323a440c488791a2221a41bc8d1106d1fbe46887ee8b7f237c2df482791be209a441c8df11b9211e46f88468fa323bc3e8487f91de220a422c8ef108920d6477883490b723ec43f484f91f6213a26bc85b09ad21ce42d88728fbf22c43ef465b91ce196a3e3c8e70f8d215647388548cb7230432d48a9918a196a303c8af0c0d229e456860690ff22a430347d19156181a2dfc8a70b7d135e43f84d6800b1f4400247c98f920012900c75f0f06071490053018d4608c60fb82308c7718a431d41e38c5e078a97fc5e70c7b18a431e459f8be2189c2cf47a38c5a1e8a8f9c63123e54b562fc92d4a1ab1a6c86a50e38406438a848c6352121422e101908a844f07f4113422583fa089223dc45508f5120622a84808e93163c3a443cf84020f3a0a6c5910299) (ReplayFast.packedGroup 6 0x20f4457558d80720232ac5c7bb08891f0631a86310f82351aac4c6d304d5561e08580d2aaff0154abf558580b6008aac1c81721e608aaac0c3ab036d55fe3528230aafb1bf433d557b813a0422980c0552601297652e854914c155e6017820caaef442c13555758bee192aab9cf9b2076094c7ff5571850255be0148ddaaadb00bc6ed556b812e09aaa6ac40729a955a62fb91f2aacf121c2a18520aacb17dc0d95563820e4baaab0c3150885119e01b812908cd557e19d83371f01406680c833b066e3e3a80ccf9906724062aaec6d90e01556e23a850c890312ec347803d090155660a380a50045555e2f1863caaab0f74a125553832e5322aa8c5e90d7e4f92aa7c5490e2a553c3ce85ad0b7218f49e3851eaa9f24044818893238a147c2d5863caa9b17cc040816d0361552e71d8f850526401aaa4c6c10d7e2f9aaa3cf651e221cc47af55458546547a91ac75f2469550e46788b8a047003400d80d09bbf1b045f24dd58d7e2eea6e9cdd504a6091c12f8dd29bab375412c82411bbd37568118dd4aa83372c773823f1da954ae01c808e9f3b54ac7d34e519f3a0a1c7285525aa82549471882891c4554961459524aa8339547d082871fb954fe00e800f01b154f635f8a00aa7707443105539802a005c9195537807654d634b8222aa6754c42ad855513f954c65008545142154be3f988beaa5b1594323552b9cb60a1c7f155298d7e4162110c69b0441549e05f80b7151554961498f7aaa47028c9b85329838648927d9d15326513e3694281631146212c1a04f7f9efe3ecc1428f8a9c5338a47d982911f1538ae7c68e2b05223ed2a90c3b51dfd408e1268f709fef179436092c90c7d3e4e7fb8f93051e408a90bc5e7242d212619e91a11091406e00c81789f23028c85780d09d5f406c7c8833b1d5d547e34b8220aa3b02fc0ed551b8c4617bc3255519881603aaa8bc5550c79545606b8e18aa27010c233c09d01a500160028466aa23035c72d550f808a01242d0520f8cca003433b81730ea247428a6c5e50ab6453490754878dee1bd460247f9a90e22d2252c5ed0d7e01bc0d387f9094954362f681a2aa17180428f550983e218742e98536aa0f1dec37a938923d623f2a04c4d10e2a13d4a04879caa0b1a4c3a854ffa38e53fc8e855039e6e1cb479d46998ea21a642d05501a3a2471c0a494ff808e05caa7ec60f0c220f4aa7dc271057d53e63bd92358ee248d43ce54f78afe4a042be54f58c3a07ca940c5f12501207e40f8212a15f00fc02185a081d706440758195832207c40f78195215d53ce91987b4a9e303b40798022a9070104a4154ef8e0e53b637b8f66a9d70c1478752378f6248dc3d954e98b8a174c264486d8ae2131a3f2c46510da1f9207ac48f01ea14c20c8c1c7032207b2a73c81f08c94c460e39310a9cb1dc4a71d25f0f2d51b60c0946ca42f056490b8baaa9c313442915229a45213d29b7c5df26dd537e2ef9224a9bb09c41e654db8c361ecaa6cc1591d25535e0ad8e92a36f15442688487236d535607b81eea97b1894a5e54d38bbe17a459254d182c63a628efc7b923bd533e20393a181ee07c28efd3a10c96170c2e291dea7431844307840b2742102c3d854cd8c5a18ac55954cb82b23a6aa64c40703e1531e2fa85750c9d531635f8c68a9871afc7b1547d87b651f2a60c1bd25c952fe4418774a97b15cc32654bb8dea52daa5cc0b903b152de3c08794a96b1bd43ca54b3820e07baa58c75f231152be2708620a95b1c34a55c4090f6952a645388f4a94f1d4c7b754a5881211229d1c487274545ee8bd8ba8a94709f417294a18f0e1edaa4fc6fb0f2952762e2864aa92f525ca4f949d1f95527e140828d1c6152761438e3aa92f3e14a4b8f7aa9370a041478fdca9330a2480354978506388aa4ac04529271a6c113548f8bca523a9d1c06f274552468cd863ca91f177c2f68b38a91b12f425685d68d571aac35485d6a91717942f685e9164d52262ed85e10bba2c9aa43c87f09e952160fc82810421520e34b82b9044d165e22e8596984b1dec612879ea90345343b8547f8bda220c8f687750b7a068a04dc09b04cd51f61fd947b84e20f4aa3cc271057951de21e864aa2c3177c8b054758bea192aa39cdfd1b76046473454718ac21902a37d44711815106a2084c2a8db0564314546b8386076272ec45d1cb945ae3bd83f1235645ac3cf546995ce519e1fc83d90646469aa32d1c10341518e8d28ae6a8c30e94036819e82f70e74759417782f6002c0bb48d78aae02e446b545f82b618a2a2ec8092385516ea239078a14f41e48538bb2a8b3460440654578012022aa13c6c106164012997c3f907520c8c1ec9426a617070c8d74873830206f48518bb326160434997400590e60012a2ac04101a1514e0538022a8a3100c1ec83a925d60c8c1c382dd0799513e3bd85a2a1ef1b7c87b544d82b64552a25d1c32893427443c5447916a51168a9889aa2ab455443c54438c1a191a950c3a52541510601e8482a87f1164310543d8d361d3aa1dc59508b6143aa1cc8bf0fe60492a1bc4090e421ed2a1ac5d503e550ce11a8022a33317142e183f9233150c60208226a85f1a4ca16c6d90cf550ae20487b09c4b01b41d28e24a8530fe41919427a4c61112438c8a910e21192a12c3230f120f42a11c77b0ebe1e443b687250f39)))) (q (q (ReplayFast.packedGroup 6 0x4e063dc83ff2702192ab30c7b92cc15b0618586c10e7d57aeaf588f2889b113422183ff0f755afe2268443080a1eeab5ec6c11ba95aee11a8390ad7305241e856b78bbe2ea2b5ac781274d5ace1d28ae4ad631a5c11256af8e424fd2b56c6df0e015aae34586c72d53199c38056a786225972b52c5c30b8a0e2ab51c65f0cde1d42b50d6812a095a7e3a1878f0cbe4fe2b4ec7b9114b1014452569bad2a3ca2b4cc65f0cde1d3ab4bc3a51e5d5a5674b819d1b995a4e127900eace359c4581839b15c15a461c3838f03260cc281fcffd20721cb481f568fad0259bab46c181283d3ab619a8eacad175524366906ead131da43da56878f024fcca0556858e8a594ab41c6930d2a169ab40c6610cde1c02b3fc311088559f62ac8f56a7e718bc9f9567b8bbe17a466753d980d204fa077c0ef27b159e607d813cacef1bb416156758d360892b39c4e511f930963af8c24ace30e741d28bc2acdf1a4c3a7566d891e14dab35c27105e959a65e192f918cd599e362845d2471599630e85308a9f153c2ab8a2ea1230ffc84856638f02527a28bc5c30a2d59861ff8446acbf0fc49a5565d8802110aa19c2f728660bd2b2dc6fb017613d2b2cc5e50c7e22dc44191ed26f14e062e19380acaf122426f565580b60232272d181214a177c2ca84e500ed594e34d8750aca30f341bb82f0ac9f1c843db861b0a6614dc2448580a9435574a508700a19f18d43c490cf07a559361888444a8530ea4a1444e589ca1e42b25c1fd06d5592695391ef10f1591e87881b0ac8b58ccb21d25f0edd59064678862ac7f1afc3608a58ac7b52ecb1dd23d0851460e2fa856923054926184830d144943261f792490b5e4322405c1c5101558e61848301035d58de1848303035d4b9691e842ca30f0fbc8c390d7215a4b92b1ac10d03c1461e1d19186a4931d7c1f7842b2492217430292ccac671bd43cb52e587de1b8430292e4884b0fb421291d6ac63103493552ed8bda4bb2b17c73f1112234ab16cb61187e038c53a562b8eda58a692f8790ac4f09f432f8226ac4b115c2c685d68193030c0648022a473177c91c5623a2061a2cace42d185aa0b443db5581865205327bfcf7f2b020a3c1408feaab0340541448fce829b06240a653dd8b864f72033c18d00cd53a610181ff07194a4e2e092928997021caed94e880f3132c262868f090501de2c287d0800301dc00080788de7063cac0445f8aa21bcc22f84f08edf1dbc2d68776ac431d7ca70c7150f4648b4a70561d8bbe5872b0fd27b27d9587635f845d247348e43bb53f3838a4fca9d3c5df274d52760f781f10c225272b0dc75f0f061c549d256138a7e134437a86bf2c2558665928b332c2f1bd435f855109a2121c99356158bea15a432456138bd211749f2888509e158460f881ef0b8a1844324560f832e10640f8560d88ba46ac45d8594ac1715b4b0396098b821922b03c0fb0e4214d2b02d5b108b61ddc862849cac0715b432485c10b8a14c430e92bcac0319b40ff82010ce61c8c17855ff8d821afc56c54f98ebe53e2a51c0a729454a862f692a0abfb178c9a452a38bda4a8a382c6df0e0955ae141956aabf71a34412557184a255c2aaac4112aa952661409498a667176c99954258822509226bc45309ad458e0de9162abf31a9c881552d8c4a54b2afbc18b03d957d601d821ea9a717b4a69519987524662108c197258907d60fa8210917b00c445e52438c5a490a1fec18b07f956c62f795b0a92b0da4a4a51d78f060fb4370432b8656475aaf9c3ad031e5592af8c5df2bc557be0b1945aabdb18ec2ad88b92bd7233c39f51058b164412af4c543090e147a2dad0d70c5e1e048bf81c50b6a216a295c621015214aa925c7692495579e02e84ab092157961ba836b0e8a1d3aaf1d2250c0a168aaf0c1cb25792ba60c581b715d248faaefc4d12acd409e8168e4709de409aae5c45508ae19ac33185f12b9557761fd8442abb719ac33186c8abb3176c8bd55d78dea1bdc4cb55d5875e110aa04c53f28114bde22a845925ed574e2f78623238d574622c84570ada03ec29855cf88aa116431285730a19573622a84570cd6198c2fa85752b971b2426155c98812112aadec5712b79571e22a86750cc617cc2d091c702de1d42addc8bb0f2d378e7578eb3066a3a7a6e9c6bf128d22c66e995bb11623dd41288de2a9d3115422b85f909913f66a7490a89ca339447ec541986225062ae2c3f10f3e570e2de81e29fab57047ea828f1f91570614082891ff956fe31a858d08ae4a663b49298ab7b115422b80870bf21312addcdd31bd23e1c11f8fbaab734bfc84e8baaab6f065c1c74705853a1c12adaca0b1406117450e55b38746543243bc545256621dc39f44df81de137c29853a7a74e2ea298fc559263d56c631185a0ab5f02dc05c8b58ab5b0f741388219057956ae18295a98dee1cea989c5e52625569e1d48442899b1bac33d41f783ee133241ec83d064154d6100827d0ce2008a691c0412a69347e68f8d270502348a6b5c6910082088a67bcd6b050e33daad2c6d304d1568e129828d035d5686348959f8076088aacec6670e09566e1a6838aab330d5c1c547c188421f02aa7c4d10ef6553aacbc4bf011950ce1399432863f437c41f82150caa0c7aacac6d104d5564e96d92b2a5db0604976531b82ca4c6aac8c8692b1f) (q (ReplayFast.packedGroup 6 0x5eb678a8dd104a23b6abb3c4210f7e5d9c36290811ec55cc62f497312f59500607184d128020762bdac81b08221da49fa8f53037a5ed439090d90bde138c21086f52c6623d440381d903ae02c40a795b1222a439cb5097b707ce3ce2bdbc57b062609c416057b5872e5ec40de90d90a7215d42b497b310be10b437a9633061a23d4403888903ae053cad8845b094e13c485e84d1031e28cabd9d1812c655ec60de81810bda48eabd7c8612ea716bcba957adac0a200c90357abaa3610843de5761837a5d82bd4c6bf0bd25cc2bd3c0b903b25e968a9885f24455e8e8c094ba9037206c3a984212f430f8479e579f88363cc2955c3ef25553d4e2108ad090371d4c40d8f532f3b1b346ef8f60af37233c4024f5390361d4c7a981770bbe3a64af1815b2ef22bea7a9c5df10361d4c7b781bd2bc6458c8af814f2f1617dc6a18f52aef31544bbc4d439a8635040c784110ed206c49fa85d721da1abc39084909ea7138c634845d031e3d4c9a181b0a5cb177cbc9481ba5ca206cbcd8b01037a0e8c0c085ed230e452c63c83e90ed24fd438687210dea31cc268853f297e1b045e0538f81724e3ca5c579ba5ca5e163a98421072e5e128e0d1c12b655e5e22d84c690374b940bb83b30ea6138c2108e992be2056c8b181611e7a2c141f384110ed24fd437a870d1ece1e5ca5082bb054e0ac415b88eb0e4219f434586951c2e3bf47898ed9111a2bfc7b08f5309ce206c39a8522af0b0ec479652e5af2e4b94bc28bc12f3231e4208876927ea1bd436083090e1a5cdc39c57998ebe0fbc3bd9088a5cb5e5c21087531ede0e5c3de8d431a8217e40c784110ed24fd42eb8c1d0e1a1214b1992e52c8a1b0447587352ef62fcabcbc7531a82350c7b785df0bf210840c787bd0ed2175c0de8f3d22be0f9c0a781b1095e12ac7ac8f5309d613b47b382bb1c2d5e2e210978aaf2b09c4a7e5793837a4892bc8c7c51edd5e3e1d08ff6af1b0fac21353178a7a4c5abc5cad10f7d5e261cd9758af0f0b741604ddf8d7e377ab57c76908225ababc2c3a1072e2f02bc1cbd907363162bc0cc5507362f52bbfc6c10d7e2f52bbec45d2ee55ad60a796b4aef7223495a577988ba1afc982574d89a25d32bbbc6c11ec15dd635f88a90d822f22bb9c5df0b295b1e0c696c68dd31ba431052af8ed64abab0fc6c10616587abb8d0f103695dbe3b4976d88224fd2405c3090d820e84405576b8c6a063c3b483ab220a12ac85553058bd24c12ba4c0dd2e915da68b18ab8aecf458c6695763872e07141f597632ecb16bc8a5576387d60714bb0c39720fe452cba98860aebf1d7c1f887830dc223fcb90c8830ed911ee2718b09161e1afc2a8847a9117156405d888b2e415d7637c8e12aeb717d42b48646a60b165444f90a52186236c98257598d821dbababd735294122a61f591ab247a109a374c789219e0f4c35dc6e909c116ce29f86f509a218bc0e2878123565a1c47588f511e216a42d885b30b0e162444697011112220c3b685210e261c4427884f50d76039407388a900621f3a972c39725c95d561f79324aea7220c9bb563d87d658f2b09cb0f2c262c32b06c6bf0dea52ecb06974b166511ee22e847aaea31afc7ae514f91e2220c47590d70eda16f48bf5097a12e460c06e914eae9f232c39f44f791da13daba6c5410a415d2e24384d10aa223ac47a88f3111a222443d88cf0a4213d4959873f01ba02c4034974985f604daba3c5ef22295d162fa84890ad21312883c457220d5d0e8c08796ae8321fc8c091f89117048c3f9888a824b1fa4092573f88b613e2b9ec14f2b615cee2f790af2d915ce605d8e64ae6f590421654418ad212242fa944123055cd634a868b09855cce6548cb70d7e1344a5f573191061ddab97c61b2e5b1da420d87b6ae571afc39f57299eae5aac7aa534f80de038c243934f226d4b969729632ae4f223c44b9181102a1e4c30281e0ae4b1afcb225723890e5812b90c5592cb511ee7a7847b1ea95c7e2d887d081eb15b407a571d8f2258ac47a85b910f6128ab8dd1eb111d1dce2f6806f0d7e1dcab8cc56d21b15c5ea7287970b6623c444187772e2e1344b4386bf18f95c5e35f8ca6ae2b05748bd57138ed2106c3da57118f7a546a410c77b0f02321a0fbc1f700a22082b87c32329b957961ba86932bc95c363ae930cae1714fc95a570987d25372b83c7c50f6142de2b590b6ae0b1b04a5f570384ca0af2a5fc737264e23342dc94bea5631dbc9588736ae031344446885b0b624ad2b7fc6652dfb19dc3a856fb963a0fac58856f9808259d29fdc65d27f55bde1d19260adeb198c33a8750ad531974b5456f38cc619ac36356f1875a5972b77c6cd1ea95bb6332866d0d915bae31781c50f021392b74c38f070e1d9419856e787e22c22b72cadf00e228d2b6fd6e12dbe2a9ab71c6c11ec54f2e36092ec809301249e556e194c62fa40378dd0adbf1b140398df8adbb02446e8407789a201dc47e52cf8ebe1e0c1f892ceadb70d74b6cc04504495b5e3498704adab01b497656d3897e1b321dec56b267107ee0fc81fb07795b4632f86610f1d5b3e0a48330ad9b3ff44bccf99051a39220d2c5ed12f20692b65c4ad0d995b262f79115263256c223fc4b721e211fa81dd0411ffe1cc481d41a58bda06040d256c7891a4412b62c1fd04020af2b61c6f91ed1) (ReplayFast.packedGroup 6 0x31c4bf08a852fb21efc63d94a70bca18fc45b91ed2a1a2c14bf485ab2e4e5f8454297d918f6179431f88bf10ce10b41838bc4aa1b0e8c0c091372a1a01bc0a7928118d15f862d5972708425f843df8c7b0bca18fc45988b5116e22fc86b915323da219cbf18b05294e5f94bf4d46f07265f9e0a79256afcb16acb9397e118f6179431f88bf10ce10b41848bc4afc70e8c0c09749a26e01a40de81d903c210b40589748afc316ac40d972718e21084ab49711160a31e41d197df830248aabeec6c50edd21b6235808710d95c9e2d597d9072e5f742f2863f116a22dc45f91811106219cb9357dd872e5e64b028bfcac3f587c3cb57d98b561084b8887532fb15f6e3de9574afb310843de8f6e90eb121c2f497d90ede0e4c0d981b7029e01a4b5b887509455f662f488db11c2429486196b72566053c03481b0a8772284267943aae471afcb9157c788d6131abcfc6f729c61dbabcec8f111065e22bb2c6c10d7e2f8228fc70d16421c8435f851f165558ee35f85452ddd58260a7946e8ee7106c7a645ab8ee616acbb252d38f0258ec3c947ed8c4a1594b0487588b57206c2d587732f3e0fac6258a690c4a31243f690d90c921d4c2e08f590abe151453b960718991fb62b9856514ee313418680e30fda2eda3b9c7731ea542062b2864898c715d486c4a7b8bee19223b9c77308223d2c3a990d927f61da49fa85ab0e424b4c534857321023d1435f8c6314f60c340718f0705b239ba969c4110ed24fd439087730b56206c63597d925a6109cbe38c608ee71dcc7a9520f803e483a5ddc4752ba51dce5dd83e90b56206c3b493f52fb61dcc1c983a107461da42498ad30bee55a4b98c18f036e06cc1c78d43846a563228fc76f0a8a121c28f4773903616ac5dd83e90ed24fd4bed85e90926108439087730ea63cb41d881bd0bee350cbce8dd5829e457a3b9c1bd21b214e42b98dd52fba060435f87732e62121c53f4dd58ed2124c0c790bd090a5cc43628dd4afbb28a4bba8afeafb71c3439086bf18d61514243851f0ede5f661d08bbc8a3f236446d888d23025f4428f4bbb8b56206cbec83a1177a29a45dd57d987d21da49fa85ab2fb229a43908c6314d206f4bba8a7b2ad247cc57d85ef235e3192becc3e90ed24fd42d5881b18c21c8463592d38bea06f4bba8a7d0aea436463685df22be46bc0a78afd031e4b4abbac30d01c610b442e886121ae220c9bb81e08dd7136c13d86eaaec31d4c30d860f27f211d4bba45abaec216acbb257a18ea65e82bebc61b0c1e167c23593f92eeb1a4c28657638ef2456abb0c5ab1ea552062f294808fab1cf43ea8524a69f06049a745ab872e206cbb185ab2c0a2f2c534842107c23cf49fd90812eea3cdab02c3972f120c249484a8d94d25d8486c85390ae61594546830d085a217442f886121ae22348c088832f521e5c3b7937719161c949dd4a8d94562a2454685ed254e1afc243814f2c095f5635f93fb21023cdabe5c86711455aee3b496baaf875f0c2a6855f16455f0e517854514655d863fa91ed0fae460443088e52e4f1e5c216961f8e621dbaad4ca2f144e1afc37b92b0a6ef16bc9bb4849860656a22d5c397103610840de95f10b561d4c79e8f2d07ce212494997610bee350431a83e92f3a1da40c78c1d14d24fd42eb8cd515522fb438684850a9a5c9c2d7961ea52710841d8484988420ec4ab48bed06120c4c78945ab837a0e5cbb08397037a5ec4be190d907d216acbe58849072e18d43b4818f220a12bc949814f2f4a075a424c3e90b5643642f7858b2fa62122939d7a9061a49cabe9c6350ed2063c9fa85270bad21262c581bd072e21228a4c30d01c610b48a481e0afa318043c957cba1b214e43c483972f9a5f2c2b7972d14b61c34be7d78906121b0493d57cd8e425cb2be5c5ef0b16212631a8769031e4fd42eb86af092243b403292930722053c18d88488b570fa41cb81bd2f625f0cbe285ab2f931da49fa57c7af5221822d5d0d90a720e5cbd8870d0e425f1c2d785ab0bd25c9c5958a6916455c9e07197270a495f1e29c83972f625f1c2b78b2b061a10b442e886121ae2234441937727755f1e1cb97b1061a10b442e886121ae223444197a90ee22c8c2de93baaf8b436429c8a3114d2159451797b714655f0e86c85390c4615cc860856d2f7e104486c856d0c4643042b985ef0b1618d43b4818f27ea175caa686af2d9212440a7806503ae0e44401831b108e0cf2bdfcb212f6e2caabcfc42107c25e7a274c85b09d21e5292cc6bf24b15eee3df84212f6b0f8479f576588425d92328c5a10ca24742bb2c3e1248d206e40d842107c25ed2bb0d7652ec15ed62718f3d2d425d9e37a8f3890375ed4210881b2e221efcbb397ab255631eabdad76710363d4c86c97b507425eecbdf57c1a4ba0762bdfc1bd0dea1e5c47a880703b202e452957bb8a7215d4bdd57bd8dea17a435f974b0f2d5eee20887692d7a4fd438686f50f2e1cdcbdcc8cf11e55ed686c8539037a138cbda96af0ad21bd4bd3879714fe23d42688807111213c40eb845b2e795abeb57857aaf6f121c35f9730af6b43642ba96bd2c895ecebd988daaecf5d9cbd5c5e52ed318fcbd988b4aecf5ed48b1839710361084bd897ab0f7e2cf47b78f3f031e4fec1f38bfd2ece5edcbb480b9060e38641578f14af6f553418980872cea))) (q (ReplayFast.packedGroup 6 0xc342168863119e1cf4ad586bf2c3a2baaad4c51f2b51492605b81d8a22b29a42d587c123e52a36312960a8f8317142e1841106464fd41c882df0d9a0f341ee95ff2c6e0b54786404ba4920e8c93085ed030243642b985ef0c4a16ac3e081bd2f5e452c0a783e9222a56c422a8477151a1da4191804b27ea0d6c1e697d905be06641c8560d8e1a5dba924d0d90aca15cc53485ab24920e4cb0683a1037a436429c8a252b1f0c34ac792d387d64b4aac7cb09161a17a435f80e3090e563c3ea85bd0e1a0784b96880d2c271de4978560d8ae617bc31287c10095563e3b688d911b622348c097d10a41012e3c4858b0ed2492c208832327ea06641c381ff05be0f341eb83dd0c3a3e4402586630ce2115438185148097073c87e816908ee43c40255249a49222a45465249a1b229a42b2876908224fd4191870d249205f485e83910d5e01942485249837a436427185732f8a43642b2853914d24924183842d10ba218486b888d11064eec3b786bf164549260de977515b911ee210847b24922cc41d181810f7a546c9158cd8a97f103428f53db87422b8a924c47b08421ef4a8d9148a3f31ef48decf3f07ba462a8a4c6f51ed25a3c7b74c27860610b24a2c6f70f2d147e1ee94dc894b42bc069447388e643c4857804baa1e012a23dc5ab037a129423d851f0746060493091af229632541f487890ed21edc386872119aa309c308894522922aa24a2c1bd235e0e8c9ed90c1128a3312613c7890ed21edc191955507ae30d438382cf0dee5c3a4a2c6bf0a8a1cf44a0c30917d9147e23d89410a3e2c2a4a0c9411151147e23d851f12830e8456d481ba37a078a28fc47b0ed210449fa81bd0b56147c40d90c12c2a563c518481b88220c8c30891a72aaa2bb438386f7249111ee40d83a3074206f423d8a25111f1bd405c855903b216ce4028809110e23dc8fc447b90360e8c252888f08f615d4860860d12824a3c2d94941837a25022d9c6f5161a14fc7ab968f1eb111ee0de85b30ada11ec4a0c3eb2c7a52ec17d88eb11ea435c40381e503b20374058813c8b67534cb09960d128a25042d98b22911f206c1c985ab08225c9c2118411184d206e252881b037a06048a583e9235e49842f6888f0dea5e9c547876927ea1c343908aaf09a214fca5f96af8d82297a447c1bd0302452c1f491af24c217b42d5888f0dea4f6cb5787692e1617d42ba90c10c1a183c947972d19361c3429f92b51eae1214bab570b8ed21bd464685510d7e5bbc39b856d0e1a326c3db974b0ef21e52b57d6af0aea4304b85860d0c2214fc947878906465554b9683d70e0e30ec167970f86063c3ab57c7892f9a5abab85cf352b223d5ab57d6190aa214fc66556198ed24fd43868ddf0e6d4f6e0c088c91196234c46a90d722a644acb0c453b8a764f6a447c181111e224444b915323da2054b0cc8672e91206e25281bd10361bd4bd39619145628d43b4841127ea177c386879729ca23ac2dc8721111a5c2c519561d87ba5c3a40dc4a50dea206cb0c8b0f0bbe1e5c47888830eee1b0456a5619af1a48f4a5d5613ac262c2240dc4a50b56206c86086110dea5554a12870724933ca41ad8f6690371da420893f50e1a1c84a6986f52c3258743cb94e5164623ac2dc853f2ef5129640d84a519270e841d18ada894b206c31185ef21b206f42d59249030217b4930914b2f5e0fa40a791150e9a1d2cb9184a52c2a5abc545977519255abe31185ef0bda5ebc0a785a121b2060493081bd22960fa42d591150e9a1d2cb9184a5094e11cc31185ef222a1d342d084550e961da419193f5217a0664bec835b070e07fc8d94c89a3665cb2252c6230bde168422d85392d5e2a2c2528c88ae47188c2f785a108aa14e42b685752d921da400691b327ea3224b918c92a493436431181bd249228c4186842d10c25ea459096152b1f5dd459552498a7215b42ba97be9037436440d958f07420e8cbdb86f52e86217c9248428af6f14e41f483eb08462b5437a974311961cec38697c8ae4f3cc41ee97b6ab1f17bc2d5972707d2563c2f697af029e44543a6876929421bd4794835b1e715f661919425079a080487e558f90361bd4ba1885f249210b240dd0d9037a16ac317856d0aea206cac7841b0746436429c86230bde3cc469a97b707ba5f643c094bb1e9623ac478836710b61684268845b2aa22c8abeccb090dea1afc7a396ab1e895ede38386f51e8d563e40d83a3072643642ba85390b560fa41f58423184e563aac8c3dd0e0d563e58486f50d7e5d0cba74c278ed20c8c9fa838705be0f341ee870705aa309a40dd0d90aea16acb9383e907d6206c2f697af0ed2188c2f7814f0b42439c88a874d2e760ccca5095911e4238247668f29069e02fc434958f1e2d56462f7911506925642bd7d2a7237e226aac8c6230bde0ccc88a973b0e9a0d7c1ad8e0b29423b3c78c8e93017e564479c5727837a48668a597af084d206e0de90d90a7215b42ba85ab07d20fac40d8b0d2f6e2c2240dd0d90aea206c79083dd0e0e1bd4794481b8ed24fd419186230bde206c1ac836102e250941e69219039e080416f8663213e0e4240dc6230bde44542d096c90e9a1d2c22a800d236516aeb9385ab0842206cbec87bf294e5d5448191c51182461c58188fd22a65e641c997e1a4ae54360a7889a90375c9c2d5881b0842) (q (ReplayFast.packedGroup 6 0x563c1f0431d809618e40cd8843063a1f147978d2d874a2f5a421c843063a012c69687c51e5e4a7c1d285e50c7e22cc8568bdf0aaa4e247ad856b17b134b618e804b0f8a3cbc1d287c117a9210e02594490bca18fc18e804b0f8a3cbc6a283a509d22f1a3efc6f50d7e3da4b558f62863b0c7419983b0863b0e4c2f2804b0c5e06f431f88b5063a1f7c58b8b1b2dd61394583877b15a22c7a3efc63f0302517c6588c5b0f8a351437a84e91ed2453c641431d8bca18fc45a887f116642b40de8d2d009618bc9d5831d127624fc58b8af90f8a351437a85551ed23d6c383856b163213449c484f510b62c7c0588779082a48dc18995ac863b4eac69685e5072618fc45b91ed0302069c0de88b321ae078402791f507d218a40ab81510be2220c45a9181215a124c085804b0f8a0c7494f942318bd0c762f2863f116e220c1d9839306463c7c18e88430fbe01d48d3835f0ede096476d51a78646053c8e8958f234d4eae02593ab2893494c63f53ab8bca18fc02587c51a8a13a437a8f692d5256445e344e9916a454c0de862f0f0213a4a3551bd89a24eaa696cd2d0726179402597b124ca494c58f8ad1160d453606e813c9a5b46f41c9804b15f2315c62a88791a5a1f1494f914d0ebe317a696c8b522a606f431783e1188e1e04a358d2d09d146f602587c528921f0402591bd19495126be2862f162a329463e9449037a21e43c08d4509d15f261f4841123ea4c9458f57c5a4a62f1c3fb8b06a8932c5463e944928d5199e3338702af7f156c2a48c8aaf6f156c2a48ccaaf4f0e6cbee56fb8cca07f433b96faaf2b1b7c1e7525fa4be1dd28b4d32522d25adabc6c6f720b55dee47a91c511815dd6386935caeaf1bdca7157498dee56a431d574388ee143ab9bc57108d6143ab93c8f5238a18eab91c74b26d95c3e1d496beae17233c39c57078bbe1dc201ec03d02815bee3a78370a57710a495d81d8adc30fbcb6fd24d23ad56060e69580a4331ae43b751378ae643622d5c60d21250efe05f81d88133187c3a4404ba2c60efc04c804b0b5610841d591370f7e3cbc1d08bfca26f02642d583bf009648641d0927508362f4493383eb226d48660de83ab1e425b7c1f49218adbf0eac9339261869e3cb2456c4150b690efe2f2863f117e219c45a91530132012c2d5833308420eac0c7925324c249d419187bf1e3e06f4a3781d91e7e053c45793dd0f9a0e2c41783e9077e10a44568efea4c316ac92980990756012c21092610f7e4f6679783a117a549862d5946f029e0eac9ee85e50c7e22d48c0804b0842106cb83917f8ef21e4a454c66300451dce2ae81268e931da420d97068b6b0f74bca445381ba4f620fdc74d08ea169a0c3c74b0e910266210804b0f8a02641d18f2f0b560616ac78f3e81335b7c930842100961f142d58f3f07c609fc79f81bd09c61dcc2f2863f28de22cc45a88bf21ae213c8a9886703b200b4b7083a115aa0fac3c081fb0b6a45fc4548453013206140c3913a8ee7108459e96fb0ee55b8e26c85670a255b7e210804b0f8a16ac94f8f3f07ba5b7c79f83a32dc3563c79756df967a2bd4b47c5e52c7b18fcb0cc6f72b535d0c45a5591a2065b8a930c5ab009610843e295a91e7e4984ac855a9837a35141f596f7100a3d340ec95a908362cc2ad4d6f70f0206f431784e91182106c59e44e9916622d48c084e8ab233cfcac78f2f07462c442f2863f116a46043cb86f51615563e1ad8f6ea4c31f1456883dd0e0e3da48abc6f50dee30e232ad1f92d6d012e8b186550095201640488f72355012e0de804b0bee16acac792610bee189432485650a7255a497386f3222a01a40a7889b100a20243f788f723562a3c64d830d22ad563e0de804b0bee16acac792618bbe4982ac7c04b0bee16ac9739115029e226c40488f723561e5c37a8c94a77f183494746558caa177c02585f70b564d3e0de9261a2be47e60a79114a2b318349df51518dee3d7288ac3ab22b1195602585ab08421954312957524ea1ef232ac6550b56108488a91f919b1453eac88f3ea22b012c93a85aa8cab012c97385aa87ab105428f427584ea0f52190c3210caa0852025d16300952b661808428915306f40ec915103c911ee85c8b36809711ec534842100961ef4a5e88a901221b346e896e100da5b7a454cb290f831afc946404b809629a40de87c111520e8c93091af191a1afc56c8a8f0abe4d3cb77856519352b665348c8d0ae62a34b778545193522a63e0804b0b562b645348625222a19242e288a91eb31c843f648a98ed25f0c4548f3507263d6288ad4d3037a14e42b2958f145628bc8d586bf229d2b6653487c10ae647cc2e285c3151a22a41c983a115b2445289bcf31069e3d2a56ccadd0a8a2b6288ac5ab1e6a3d6620d838b069e3d62454d11511522c242a28b0ca22b57fcb7747c1809616ac3e095a9074606f40c0914b07d246bc3128a690646445432485392c3258f4186842d10ba217c43090d722a647b40f081d9021a44dab1ec51f14e1586637b83032e6e5862ad4c3a3037a06048a583e9235e29a48f991158b8a170c3c483230722147c3668ddf2c6e0b4478647c18c4a29a42d591152b521f0432455a994d214e42b2878903be1da4208832327ea1c34ad483930742492c1c3819905be0f5c0e78109144a0c3456e80e305aa39a2ad4c3232b52) (ReplayFast.packedGroup 6 0x2f6c6ef8551112e01ec3de8cbf0c9e17fc2b68cb6912f316c26fd7b32f1101ee2a886f513d627bc2fb92750de644546418069010201ec0b2878100461e5447a974b10f632dc251856d090a137a3efc4e90106082c02587df112e1ef4a638cad17aa1bd438ec75f0d821c7244bc5df0bee063c44b90c10aea021c922860f0c221bcc0d88393029e2ea4852889d11b623c43b786b9098e011c0bc81492356276c3608bc693b71da420893f507220b7c1eb489797aa1bd444b8c55117b4a149209788912f49d488a96b518f91f7e041818f0416012c5ed8ca90d8249141c996448eef0e6c93246efa1864aca041c20b0346012c58d80830ddd1c762ef94e30ed91bbe57c95ad0b5322ec942408389d2082c02581a316365de458a94c70f7a1da486086110c1e15d437a8585127624fc0418b190a7e1344b438b0708220c8ca12955527ea0f5c38382df20d20d6c1c340838ed24304306860b0aea17d42449135183a14bc38e909f0106460c262849d8d1e1b22105c4e90346012c2d48b1725ce315c86c8575194a15b465784870bd21afc4ed89dd0a72164c0c7954d17ae5b249f6839b037a053c46d88e122a621148c090c3119e076c1a087970f26127425188bd04160944377877d10d61cf4389865a8b5313a486c856d0aea14e4b8881a300961ddc3ef85a90bd2329c37a84d12d0e31f4973876908222f54bc093f50d82221638692b08fbf012c0d184e92e221ddc86c856d0aea14e42f7858b0c624b9c0c78769217a1f7c37a86bf110a10449fa870d0d5e4ac4248839321da06da442d0d90aea1f7c35f86f50ada2214bc197168fbf31545ea86f529c64fb23bbd0d90aea15b458a97bd163113a6025889709d232cc3e2914889d3225c0d1804b0bca4bb42748cb12bc618fc9298c57116622d445b8c7f215a4604441942324ea32d2274c1a3112e4bb43e285e5009618bc0de863f1a8a13a42f2863f116e220c3ef80870bf21bcc3bb97b48fbf179431f88b5251a4a7c3ef934909ca1dec65647df8fbe32a2976c7c50096452458b528d990657f463e489780961f1497697b5251a32cc37a88971ed14a360d1804b0bca18fc45a88b72302220cad68777831e4a7c3bb8393248a1f04bc047778eee1b0494655adac662c5a976c1a325d94f9e34a8693238d4bb63e28d4500964b9c58b8b1d0dea179431f8f69116613a438390ad160e5f24b0e528da4ca2f7a44bd6a11edd0c7644b881503c1068e025831d03464a341d281bd235e47cc2f78bdaa51b012c0c0831d034647cc2f794bd0f7a17042b98a6924564a34b038cb6a51b58ec65441e3a3721a2c33341a3837a46bc02581a3074a078c5ed43d588225f620f1c3a5073a0e4c0de831d00964364b8885390aea15b40f183d525da4f9c5eb86bf073a0e4c9468c5908221da4268848727ea1c3499353e798aa4a361ee832308221da494683cca5db03c49f38bd687ab1bd45eb41e3863a43642b685750a725c441d285ed0096078c1ea86bf17b2221637a90d90a721344243974b264e1c343c887792e590f5686c857517a9078e2f68ca518fe32bc35f8487235623d4403887b2386067425141a3863a060402597b12b5a068c6588c5b0dea078c07883d5298e430445687bc87ab32c42f68ca90d7e1544b94856d196e5ccc38687152ede32fa0f1c1bd27ce0efc29c853f0aa21ffc65b8ca921ae122486081e10c1a037429841a3af6206f418e804b21b217bc31197110aea5bac0d18c550ff62ee20d1d0d90ada15d429c86230bde06f42f681812f8a0f5435f97a9101e23340f081e30e6e1cfc06e83e90e1a0bec9fa875b0eea4bb44718069225604dc0d1814f2e750f562f68ca5194e1344442814f254e1fd443f84f108b60f541aa95d2910b1344ad8845b09e2221444192a317a95f1637a8ca50ff62f5ab75d0d90a72188c2f780f10e0e4f9c37b8f291e72315cb4bc35906b64742ad6c1bd0bda0604ad68cb119061bd43c08795275623ac47a80f121ae201c89581e128d6069c06e80b100d20c4c09b55ad8bda43642ba856d2b5a46ac47897a9194a1bd4b8b55ada1b215d431185ef18fa1fec5e35591a38646fc953545f8dda1bdc28880cd01e148e63c0858524721ddc22d88d911b64fcc8c084cf0f221bb428654598d2a1c0aa24c77b0ebe58aa946cbb527e90c7618e804b0f8a5124946857128bd4a36a24831d037a1f14025928d28b246bc65e5459a53e33049b08c5d1e7e2f74ac89696a51b512418e81bd0f8a012c0c08c850f0246bc79f8cbd07c60334a2c82b117ba1444360846b251951667ad813d1e2a037439981e128b21e52ac8c3592502517e3e08caaa8930c743e2804b19661bd47b487072892517c5688cc0a8bf06f40c0877b0ebe4d848438c5d07d25872a24c6f51ed235140de8181190a2344a5d8f3f198223ac15882a721ae4fcc0f081e309a203741f48cb90e420bd29f3c0bf0df64e369d583bf271a4f9a9d5c6fb077e210e92e8794863b18e43e28843009606f443c88b522a60c7490281811166435c0f080dd215a47d41f4929f27560e4c1d28bb917be0c8c9c4877b26b62e9c5ec870d27994eae02581bd10f222d48a9831d239618e43e281811166435c0f080dd116e47b42f681a700d204e48d3c571229f1b343e08f630d822f52421c63900961f1442183a524a62f1a421cf2f1e7e))))) (q (q (q (ReplayFast.packedGroup 6 0x148ac0fc5ed07461dc2c0ec8eb2355606e20183a9088d1a662f986270d32474ac02d22f20f1589e3dc951a80330d2c14f83c1300a0cc400c9626b0333e0c7cb82471ee5605e7648ecd04ba3b52aa5d8172a960a3472a581785260a3c71d4e239f42388caa55815b02a094c1278f26b02b3c3412b8f02a81b1acca06581386220f6c221561d911a435cb0e51118ac644429f0c5570c81234e9f088d2a7bf18ac9ef58119d86410c19d8fb6b01f051c0b9580d884201ea9b5c7690f6d148e29285230b724daab01c0f92c06183430885310ba64af2c05c3ad248960262a597f527ff22cc320431d89a2150407180b9037a078418e880d102221fc3f793feb00f062c0f85805801600241e0829f04fa19bc1984ae99e5e3c0c21f8f2083d707ac0e38ae8a4db0c349369470b00717742d1543da87a0dbac00c18f075a42a404288e8afff1ee422357fda74a17f42df57fb81ae4872419c15b0125135e26b8832aff3477464457f78e2a321abfac88d21ae5ad2bf9c8b52f8b4604b8b414d839a05329e8c76527a159ee2f2967a8b2f17742cb45bf8bd216fa9f4c5e927d14f4e2a693d29f23162c7c8525b8bd2496a9e7c5dd279d4de62f69378a7cb17a49f24c018a8e3002a0dc769283545962f09164a8b3516428753b1a7621ed26fdc0911bf557160e290ad21ae1e0cae2431d81c60c7429153bb8c8241e4be241e781c6152c0f3864107d222cc3db90d7111a1c349dd57f1872a10b20f3c54b0c82079c45948498a922122bf7d2f110bd4b36966885cab87435c85687a10f461814ae156b185865ac415e4e238522388a5f2ca5f00de2f923abc6930ead5fb614781aeafd71bb4bf4c27106260b0abf2c45908aa1452bf1c7212e6d5f7613c80aeacdb426416c963aa62b1364b3641e7911a435c07181e703ca16ec98a57d98ed2106c44b8c8889a715ac26956578ad6595a95bc2fd256d5f5e1c9838aaf930e8c21657c58a922abaa1fc58d287d5d661d09758a87b50f41b557bd8ac218f2bd9ca950a96329abd8c6bf0e6d5e0e28a851109b215fabc0c55d0a862a623aac6630cea1d520a6c32d02995d2e11a9630ac97080cb25573b80fe42aab9bc0fb0ace14ce26c8532ae670e945ed5729872e309ab8ed09b0f295c5e3c096fd8dee1e52b75c3970ee12cfe03481b48c6718cc59f566b8a96038c9e1c88d21ae181430093c2a77b11dc2d0530381c64ef2958c5e525624c0c45b53bbacd6152c9dd56b581c65ad2b5dc3a51fed4cfe037933ead6b4eecb35c5bb0a49472605891c8ac8b1bdc182873eac7713642b193eea41719ec859920aa9571da4a55562b89a2587607193c2abfb11b42865241a50a49043b75447a88e18f2af6c41b05a20e3aad6c6bf2bd9019e11a8066a80f501c5d454fb862653eaac0c721196d5536362839b0ee9538e35586c880f3174c03c804709894d9e87e9367004552fe0c48165036146462069190a57f06041ce92bea443003400f8172a25b17b41d286c1225a4882a3cc0a301b1517e8e885a70be2439a241c69509055096a128ad707362be2a12c39d074a2ee29a4c2891de94cce76d823b1ddd4c6603484a286070c0c214530585263c3a976c8df08514ac62ad863ca51b168498c91d0a473037438691a7881a59aa8cfc045043d173643385cca29f0e5c1d083a315a5452642f842ca0d30594ac040a9815204da792c31304e20bba655c5f902da11ca546c31328f127760a3814913b522f690391d0912f080c0ff8390910b0b64b96487586121b04864486d864652fa426c72f1e491f7e92883a115c1196e0cc96ba8b9b58dc21444e98d820c2439e44d38912581a1d3c7170f6d082e10182010799068ebe68c9a8273183c3d8407b80f6068cab4804b041604e41d384e919550e9e04385f90de62f7445e8c5c841701ec0d195690f8a06f409c804b20f24ccc45a845b22a646048e587970dda469c28841a38272164c03d81a3009617343128a690ae62c54105875315f205dc0b192851d7a3ae444e854507ce23c458c80cd0f2e13648e4420b8666068c025807b0b9a29a458a86bf297a1ef48f985c50b8615cc3128939127a04e45468b190a8a4c1422d945f04162c1c925878908220e4c44287b684171afc2a2930508b6517c23081bd0bbe1614317878124725a1c105971d2c56134c46587610eba1cfc32d825b109a0e9a2e6c04b034604e42ef8b1d0f8a18fcaf19253116a2be458391811e7e1e5c1ee86f701e1082e2ef858522a642943e88595099e116c8e5850e827301ec025820b2ad2173465e85e5037a18fc45988b5116e435c8a9888323961f1409c87c1195117fe0a791c2827355a465e85e50ae2021c2fc8f5b0272152406e8cb703c2467c0be85bd0d7249141c987748b9b01ec2e695690f8a012c8a745cd8ae24a040b6816f0b3e21b42e6868d2df917362f986270b164a0423580872fae059c26285cd220e028c26e9736841701ec0d1804b163644dc0d1804b04162c54274c7c50f81082e03d86270346012c94090c1029e51bc58e4083a88e18fa03dc1a3009613a4105807b162e32c40418ca50d7e17dc0c78bd70bfe193c3de87df18ae4a1492097a68fbf177c88a9275029e31fc5d488bb235517fe2fb85390ada21d465740838bee021c3798bd7117a315a03dc7df2ef21f7c2f4849309d2020c2fb820b0096) (q (ReplayFast.packedGroup 6 0x107c08387b70c36187c29b85d303e561fe1cb875f22c14b6696c863ea1b70e748b04aa386460fe4551926a8157436c36f80ab04f9480e1f4920291f31b0447c587d821a0682c3dc57d0b3e15fac3cc09f01a555de19a9020955f1b4455780972aed11765b3845d16d961de2c78330a2f7053c8bd50c5a18a49fac3ad63701e20bfc1828a56b057381c0868dc0874f47741d352998c6a4a62bd8c7690bad5b56b6a8ec89eef0a2c7bb46678cba199ab6acef1050e381ab57d699223d5926257805d092157860ff820105e555b6282870aa937012c51e549987c63c129f6c3e320653e8636083a52da912e635484b90d993dee7bd949b29323f2a7bdcf851f420a147bd531f81f2554a914d1ab210322ecb5b4ab78c6a10143b485d70c2e1ec255ac54d2fe92abe34382932ad92a6e0c595e0951f1c54c159388950302e499a88f5100e22249144a5f8e2a15343bd931f1192292e44690ad256a16e43ce4a358ebe4ba21c4c4410711247e48f85b7156e292c94f45b7a81e2a0452585b715361d4c9b08a35075a410c1cd8a5e94e318948404a4ba81e2a045388a3502b229c451a891f232a292c5478a5e955305647484a71ac922adc3af940f150216dc54d891f07fa292c1d681bd27da450c55a88eb11ea57cc8568807029e604c9bd938914e21c34557951d0fda2aa2b24c5b71536503c54087b9156a4fb62f2863f116e220c9f68a5ea81f16dc54d891f25170fe41ec83a924d60c8c551c3cd0592110a547c3a50bda247c2db8a9b2c924a9c55a87d7226623949458ab6923f5abcc3a88ff110623f48c09871156e1d7c54787830b6e2a6c48f97b107be1e54c3b8aa30eea0e4cb2e4aa3a81e2ad42f48aa314d21bd45545877af6216dc1888a9ab0eb61c455b875f151e1e0c2db8a9b123e5ec41ef879f07d20ea4b3f570381625c0ac38d40f156a16dc54d87b9123e5ec4c37c3df08120c44be2c3a908895ec65389871149661d455497b130de2adabd8d40f156a29a455185b715361bdc3128a8f0f72193432585390b8610243da870d2f625f144655875951e071453898738f024eaac38ca71151e1e04a078ab50b6e2a6c8ef8ab7038661bc9d58aa8b0df1d7c5478781281e2ad4b8b88eb215a1e749c4870d0fda2abac36c3112e1d61ae2e19558a137426c31e5869832e1004afb844303e2556416985c3071d37ee0ac944a923f247c5258a8f24a62ad4c348a35030237ec9008ab69bf716dc54d87b92d3a1d4c307947517ca37eac34cab50b6e2a6c4908ab730cf1ee4c31d69d0c1e55d2490c75f22d5247e2db8a9b1242247c0cb8403281e2ad48ef8ab730c661961d69146b0c72a049b08a34a2ab05648aa540fa4a62a3a4bdc5e512f516de9dd8ab713b616da9ddc9db156a503c547922f0c8218ec9dd855515461c84b1d8aa8a81f1e244ed936988421d224edc9db0096292a43ac3a110e94b1e96395748a671594299452b8a561eda4edc9db23c2065c2108921123e10648a383ab2f41451e2fb940f300d276e4ed9369151d276e51a8421228e2adc3c4976f0ed2103c97581cb032e0bac4ed838f06460ec28a3c3a326c22a04ab1886d155e29c49c49147184d503eaac81eca6d3297c996c309074210b48e7d1e510bd0e561ca927c8b6f2ad42db88e7151d16de55a85b707de292c975956301ba2abc9dd87150a92148c45945b78ef6473c86b90ad0f4216dc38a940f155e558c52548e78bca4cb48eb48df90ba239c46f90ad0b5a4da2c30c18d00fe42a2844c75f07464222a1ad4350f6d617e1d19250adcb0c8c1eb528da1e24a32438c62321e25b22063c2190dfe0b04063883d819e008a32cc45110e1194e3298659107a0852266c58d0b1e185430b84cc97cb5b945f2807300da2a8ab72d6e5164961762fb864ea91b5234366483f9e620ed477a4321905a437c41f8320b0b71a4488b585987f6147ac2bc28910d16156068809f2579614e0088009011961467678f0504763b8280fcfa51d720ce480f584f8222381a25ec4bd0d99544e00482730445084e341821288cf544c23384c4b09b065c9b5984b8c3e07cac24c5750bea191a913c5eb244d5b76085806f2db952ce20394b2b08f053caf9571b820e583a8dbc6f50ef65c6c8db562b911a435c0de962aac0715b4b015347810e17e4313846b250215c465584c502ce441c0629346aa4306e423f90d8a9c314fca704f1f9e9a548478f40d5803a003c06a58438012610ab10c53f2c41051e0a381d0b0270fecc09580b831e602ac22d4bb09a21614a545843814e5ac2c20c6f5169160fe21e8f68a9f70f6ca7d54478bca511ac1ec5e52661486e043921a8ff3134429e86f50ff21902c1dd3e1302f54bc0915815b02a605a974c5e50d7e4ba431d5559836e06cc02b80392ab122a60fe88a9044960e601d98378d220892c1ac5910b1605e2c19c2d3089560c61698442b05f19d4007833102f24f741c548efac8e5324c1788eea993062ca64582f80264f52b23c5f302da591ac16c18b299d60ae9168524b053032c0a04fb381723ecca3556d986d25b62c13c04f004e043403a58258a961902aa5c1692e8d388eaa58e228dd3105c0e587890c6a1ba22d7c5af0b76128a909c5f3242511ce2f88472b047202447b9142b043090c87252cd8dce09f240dc77b07de06f440d84290b7a4b32291c88d215a) (ReplayFast.packedGroup 6 0x204c29c853f0c9218946144f51863a428c53595f3029e490c61690d90aca3d4461450a3863a1decab4856d1852436437a8c2d308e4e9a409c31d27121c5448089031126204cb5a8a6b2ad2541c6144a8198524dfc53544258dea1564540431da14610945ab831d249b012c0784425a1460c7492680f114d60c3421291950422583c30f88852931109618e80f1214649345358aeb18620c341d1842531d94936851831d01e249346149137185a4254575524da1464eec5ab98a524994eee926831d00f5493685186f509c61c1c535967d0af63da4851831d01e2012c3de8b5724031c84c5350a3863a03c48518a6915da1c1c37a92010aea493457a933511d64eec55e9603032e2bbc29f9410a777206c9da872f1ead49366018c232181480657680d7243a289a3d0d24d0f41428e53485f5063a4804a3a90c10f7a03c438380d7214629b437a8f39074642541f38f292d2e4eea851c70701e245d41d1804b2446217c5ac91e521454d7e05c8e5ea4030c7490051d9807e47640ba520181e229a4383862324023da437a935ea40303c453487070c46480406b94090dea487484a89daa81303c4311935ea40303c43118a6924024d7e84a8c34a403190c0788a690e0e188c30686f51eae14fc9478c3b212b0e8c8b34e5f863258dc7034c0380962af218ecc03212a29a4383831d23be1bd49008af50ef61d7c9af80d7144e02e42ac94091cbe15a4577535f8dea15d4b018aef0a7e3d5a900ca690e0e477c90086f514d2035c90e8a7526c229949b1940f0c46541cb0a8a6ea40363ac8605095863a477c5348c3924024e249ae8c330e1a15a484a520194d242b4c0e90a3a32a304a52fc611235113b69c484d10e2a502452f8901021e4d7a18eca69063a2bb455e84ed144e3d4638394b489db531c8608c630f722bc457a92430ebe058c8b5946915c90c76534831d09da2d848b987b92b4d13b653481bd2402569c3dc870718721bd453a857518c63d5c621815b21463a5c2768f511ecd480653492010f721c1c61c94b58dea5fea900ca690216035ca8d8e19017221cc61a431d863a52d490095a794d2531c383917d14d948060c095a726c2480453293af14cd569e63181bd03024d8490091af182e4ebc60454b5947a318c9b18b5c863b29a418e91738216035cad78b590e0e45ca18ec31d037a29a43bd95a72972202447b94b4ab4f4d846024aa382ee3a6a18ec8d103020c7443983a9182e0f64551431d94d2546c3119615275e305418e8c12a75f10041d483d906460f341c4844298072bacad38a6b275e2d5c0c08873185a589c618920126c230449458c02a75f477c61893af26c630b29d7d1df1862569c53590d931de4e246158565275e30a2c77d0ad303a63b68ca8c10ab4f569c5ab91df2c0630c4615938911fa42945d98c2d2a0e44dc61458eb8c225352ad3c1bd2b4e188c8d78c2cab4f569c61893812c4e30449858c2cab4f06049008c11062a0fecad393611805569e1ec95a6b1d3060418e58e7a15a1fa2c72c1bd311b62345d25343883a5a2223ec47d268606e2c71c5472739524ea879492b1c317ac037939cb1bf1afc5ab57fb82165feac6ec1bd235d12d685d95d30d1e12d2c6dd09d2971421684283d6afeb0fec2254ee79dce095c76251bf8802112a6f2c365044137868df81a09baf37946f0823b1bad50fe13d83d68cd319a43b5833107154e1e01c93869f7b10141c74fb99f7a094c7dc51b58b8a46d223ec04708f948ee00e802103a250fa0d4c1a91b950e0e1c0838328190496bfa81248d9706f40c0923a896b12d436558d98706175ac6bc3a115bd35ae13f8d6ab1ab17cc8e358d384fe4382c64d8c91c154d269a48f38b1a33bd41438eceb19f0d7ca8f58cd817e02dc51858cb808a0d8c10f58c99e720a2c77a4ec7ad461c22702cec71c0a0a047014ec7851a0a0c76358c79c160a0c77a58c1b182631613f8706b18709fc06b58c184fe62fc06b98bcb17f62fc148828b1de162fe77d82831e1d62f67038e13050a3812a06c235281962ee43092db23da16be2d79226b1734f5446e516782b6459a5cccb99193246ac4788bf111065d625ccc04b173162de87085a4b16b0c1c4324b99a32a2e62c59c42d11cb219c4729758b163219c91155c382de5d1a9dac3ef2b85204640a89051022224c07193b4a88717d42b4944327dd59861d79660b15f0eb422558ad9dba3b2411f8dc0a3cf0fbcae191e6b1570e4c92858a99e0e10fc79858a78422187c9c858a581ee583ac51c3ad0ed20e3a292c4870a8e1492b2dc4d12cb530962ef8c24b02f02dc1809816a10f0fbc8fa452b830206f41f7908683df485420b87890baa14ac0f748ed91da1e52c50c80911ee1e5ac4fc317088562761df8605293d5fae05897eaacb30564b2c55b387464ddcad9531d913a181498e54db8e424ec6a6d93b0b13705c423947c781661f1c4358468b1330f7cb3f589782b60752c4ac5f7075e05bc43881b8b12749740ed589187d2623e18a844a90cb21944605817b02e1902963c18b258d47260ec91c90f2950060de80b90a825002c46d62b0ffd622e39087b2acc30f64b30477380de1dca371c6e309c1622630e86110ae211bc065850ea28f062c8a354e38d22538ab6cc69b2db1621e2eb84b1036d621610181ff070d36e60158db8b107189c235850cb103))) (q (ReplayFast.packedGroup 6 0x1c549ad8903238a33d432089f699eb1d544fd87150f064d6c47f92db1202224c467908713b223f4338866b0e46042c315800f003a070c91d89df01a6134405c8cf50fa148ee3de908ea10f15342f486bf090e4a5283fc41d2262065cc254f17816e4a72757c1c52d19284e18a91be94231024b264a0f86763c5a4f3c3152b91271e20395f6934f188c91d49898c4a14524b4c53d27be4ffa4a5c39f24f91d564c4894b12d250443aa89e7134e271c8e18803110647b4ad949a7a85226244a585ed0eaa279c1d1896928225eba4b4c9a7142626244a5875513ce284443c9087116625a48568a0f232a271a507c75523ae279a4d3c75501321d544f3804b12d12626a4d8a130eaa279c4d3896910ea26224d3ceaf142217dc83f8a0f2936284c3aa89e7232a271c8eb88fd214a454c94289a70bfe445283fd49b14261d544f39195138e475c482886707da4b9c83f89a6a9373abc508920d8bee56fa757ceaf118222cc856863928521d544f3975515a2284a4ccc5f30b411d563aa86750cc652d445a90a529520e4c4cc8a0f0e9e526c94289a707b248324ccd4b5116a46044cc8a110b1a115ca6689a72cb2252c8a185f32532284aa66d4e1299a252aa70c75528ce571aa66d4a9074a2622a54d4b5116e220ca5454b59332230450854a98ede1b044c4549b93322844a34c5e5029e4caa4ccc75528d2252c4cc89a7281250a68ca8968933351a44a5875507b20fe419183a9079a6164a14838913322624a4cc3a505fe3fe2a34c7551f3645ee00780212be64a2c0bc4f9b8c46571a3aac75514223abe92989c68eab1d544d389c71d5e57cc973814f2452283a757c94b138e46ac4788883254626223aac9c70cea198c1998755141e1d4422a95d324a628423aac5df004219d41998331138e1e04a34917b0666164c3aa8de3040a058c7c695d9073a2844af9894a9bc73abc6f1833706723e6aa34c9c70f02177c1d6971512954d269a48ecea82b18dc0cb9624a82311540a7815b2b62283a309c6170c26175a4c6c98d074a255aa07d0af27ed50262f6839d0d954f4e1cd839d15c54eee3128646a6ff0604c70535f87b61c1a992c0bf016e2ab2314cff70b7a18a2368c6d12ad517762ee92c58d7e1db294ad3d3256536de0878db6a4ab0d94b3a524d875e48460b792549d63406475851fb862a08040ff80f7080e0bba844c7832111468e8769177a1e202228b9c6cd282e3d8a86dc5af00f1238e24385450e2a542c9ad45af80de1afc2af921111c2238c861912b0b5d428e0ac90daa13b08f47fd504d8bd22eba7afc6bf1ebd30ce3fd81ae98634a2c0784b5ba5d6072cbb78789211a0b94b7283e6813310740cb809903d92d5e3b2832f0715265e3769392932b636c9f047a181724f8484e81dc8b6f0c1cbf84429875a4fc218ec7692bd907961ec83ff2ede0c8c1d491b124d504962a681e480f30c7421487a114d201e406b8707024a16dc8ba8c390f72477cb13947530ba2d6461a860f0ad22d5c0718e7908121eccaf882d91ede3014224835b089516de3838a6d14ea1ee48be412594d201e43168799024a29b461883fd147a06f44098a6f2be615a40a790d9248616da092ca6900f2035c383812522e645d44cb89953001049653485f7037a0eb40c795f3036e06bc0a78069024a2d5c2b496150c1618343bd8c1d27de1d6c38691fb0f3904960718715061615340924b578e0e52d461947a188520c740788b5b0f422d5c0ef881b2c72526a5abc07b0f43413453487a1214629b451e81cb16ae299a851c7a1209a29a4078963701ae03c472f83192b5e072ca4c47a194d24134851856922ee035c078877b23462d64619818b03da0c3438a83e90f41468e3cc80b90f7a38628bbca6d147a29bc0c592bd03da03741f49620a1471e643de985ca09b1e643de94c696b710a418e904d249a430430894c716b629ac3de504d88520c74534924d209a428c51e8a75181e0f8ca0a50a394d2493482680d714d245da826c0f118722d645368c0f07c6468a5add0c10c1a021c2ba8a6916b21c1c826928f16b5413637a85f70a7e413437983e690271dec3af853f09a24e2438a881327493d4644084f493271c544c9935a986301e46188a6680f3318c03c4c3194d2070c61885692c2a4364306807927de29b453a891f0e1a18b43c1967326b930c65348c3118c629b453a950714dd30c60e18a6900f229b453a8a6f299a247c3c19844985752a4a5d407994d217dc2ba94c7252a021c22081b700f206e2614c8eb29752d5e07891d72f4623f2540c18b01ee4af2535c18b2589264eb0d8813ae3e23f2214c4291862204c0788993182258dc4c84993932630a42148c3110260c74535875f00f62d5c89e8a9b2c060fa406e94e1185529ae61480f114d6035c9af4993885230c440980f1063a17dc31295690c9229ac29c8565061a30ac4c88c1123c62d5c0f2c1bd07de038c40881e493230fb4b6f4429902603c44c88993063a012c5ab8c0f182246ac47b8867150230a4ab48a6b061a488c214839307d2451a540c31d102603c40258b57181e0f8c271941490270c744c8899310262d5c8ef818b07fa30c460891ab11d642b499283e930c9204e18e881318621ee4b13985d2aea30b4312858518521c1c37a8a8120e615b43a98c2b2cc21344b438c1090270c742fb8f511856) (q (ReplayFast.packedGroup 6 0x220c5aa898092b3256440f495b83164e824acd19500d626f44ac919500d6230445b88830316179431b87710ede1d6cb1285f913861b144c0495987422602494c63915a1243619183a92879207e4868755103e25c42a485e500d6257c94f897729224e22486c81f12e201ac4af87bb0f8a2434494965903ca256a486c81f00d6257c3dd976f103e1d544b885490bca18f445c88cf00d6257c386896512b224324b2c7c5275e132e26596f52de625a47b0495991f2256240fc96512c61154007802112ce56c4ae98f9b02e60d9c4948361103d259e4b2896312ce0e844ac496792ca258c4b69095125217dc97a95bf12ed259622a8c2912da574cad886750cc61d441aa836100d6257c1ec87550ce219ac22289770e461c5469c8cf112ce585c4b2444587fe1ee459f83cd059e111269ccf9b125217b422a862308b21d7c3bd938911fa23fc8c088830f221db437686bf0a1a15bc4b24c2980d6257c3aa8c290b2619d4331874f00d6257c338866b22661c8c7b54cf192ce003c00e95cd121a034c05c8e1498531c3459f871512ed2cfe3dc909093175ee499a4893ab9e418c44945ad8172271229ec53d0b5a16e431e93c7256926260de9204920f053c59f49018d864aca449c45508b215cc312850e8c530ebc1ec95608a370e94314406ba4a601aa26ac78326e911862058197314601dec5382eb03e101ae03b806a889f100c0cb81f130620e1a03bc75500ee113c26a846108aa116428d91df1ba625b4a0489af112620348a9918119e251aca5d86ed01622624503489380ee477c4b687b907661d5475784050752623cc38451b8f02070c22a8dd30c5628749c4881311fa281c312899689ab18ac7cd81c309aa287438a9389102623fc4808a0725b6224c467956914d2247c84389fe89ab1ee4aba86251a8a30ac503446188aa374c4a7444f80ee1d5433a86630b0a164c22787810e9e4c2c0e191ab185623ac4a490ad26ea255c3dc908f2de6404a227c077308e48a2035c7550c56070c69c878120e2288461487130e2245e450b85850bbe48a48d5815502c223ac47a88f110b621ec450888309aa146c2ca85df120e113c2c68457253217e44c5953d14024acc3b6846100d65c32614c7811a72070c3aa862b1b6a285c9ff8a090a7e5c046144db58f0234e40e180770eaa16142ef92290b4630ac8d5814f1366282447a88f3075e21ec4678db52a7a54c450092b300d206e2838d38925e223f26dad5bd1246153447c898a9a731d5469c895308aa11643c0930b142e189c6da91ab11ea201ca3591c30162053ca7b850e9b6b115422c86710cc636d4286850f20c703343814db58a7215c4b79953d140236d4066850522a226726dac5ed08aa116428a86ed0f2a23d443d92b300e6262a4cbc45508b2454c8c081d9132e1e5269cc1c30ce2198c50487010dea34e461549938c561e0c4c94cf1a30252da4fec3af3131240e20595f68fa3038c24d891a88d30ea4c4c4077a4a6240c23480772b9a1d540e189fd142e17c4ae58571141213443e8917912a65bdc67889708fa3240c3aa862b0ce219ac3918a210f861e0c8eb871511fa36d43e849fd838618ac2c289fd14421e0c8eb985f11fa254c3e895bd2093134450449fd93fa17e44a983a325c6056c401947f0d82262a4fec9fd2b7e254a7b6c18b248927f622a8457209101de23489030eaa115422b92531eda070c4fe89230bea01dcadf890b20930e8c971815b25ae200ca3f806926e501de315892724761e0c8eb8077123927f64fe830d20c626444a99295144133c63b4941493fb17d48249063061a26440078671003a198c67889fd2b7e2522831c3a32f4a4b8a7b6d25308d21d540078671003a198c7b6891f142e41246788a06a09317d422a84570ade576c2614cf18386138c05c86f51856034c3808cf09edb494c2348f6d1246070c8d589a511ea053c4039281297228227b6c4551ba756c46d2c14f134927f6510923b1731269640291c2930f545c9e3853a92d31afc360898688d319d4331846912061f144b4874f2de62694a9e9070934b1d5448184690f8a25a42a4967b245e18f24b4d6f308aa25a431393ff0f02494ca9e895320b20e8c6e989a5207a0d6c1ac85a692d3070cb7987550aee54cc6d290672a7a1afc4fe878112d1374eb7983332dea41c48ad953c934b0e8c4d992b1134911a6b7989030eaa115400780211eda483483185932b62574c0b9836906c20d9c1998469103f0e8c7904469838611546e98f9f205641246c780350d120e84615881f08d1418eb7986750cc61d3c8318dd31ec1418e83186bf212a27fa831c6750cc61d3c7b050139ba641c2615c7810c5613446154f6d920619c433587232de60ecc3aa84550f7a3db450185450d7e419c831905907c65044493857b061a189480982b1055e5f92a08d4bd2a3656d27b6c7151ed94ffe31395c6a6b7285c8bcc58d08ae17cc94c4903a6b62464481917913ee1d549ad89190a9626149ff893f074a38942de8ff6a7ff4d6c48c89850eaa45e44fb85e50a9618f445b92db24fe276494ac58d08ae17e494c51798b1a115c9ff929522f14ffe9ad890312314d6ec52807b12c54bbead894952ba54a7620e984ca2f324fc3c08455038646bc4f795b1029e45e48e152958bee4a6293ec5df19eb1e4c8c092ee92071d542a689fb0f06) (ReplayFast.packedGroup 6 0x132620f8721020e4ec4c4087a52869113e390818b083e041cc4081f30ba24c8a222c5732c21075604a80e7227505d62ed85a282c305e4011818d11f502d605a816103a901ae2278175088a01ac025863915a2230445a9181228627ea17ec2fd10c911162278175088a132422a881f127e50244d185ad2b62574c4b2814f06ce0da41aa8175089e50244d181bd00d61034b1883cd130a0b241d28ff924de4bea2d6c93f31ba27ba264c04b13ed1116227817500d611144fb85ad22c62882222c755089e05d403581df0cea007433180171f361d3c03d8109088a24640718e76888b01ec7cd844513b64b94489916324ea249a222c0e30cea198c7cd874f0bee56fc3de8e8a82eb113c3aa844502ea132431487d0921b053ca8e47d1837a243446088b3215a5bd43e89389136d1f4646088b522a611548cb915b0ef64a1c3e88a1c921b5bd43158a2113661decaf88a17228634fc9ff88eb2092216a482c7bb088d18a6035817509970ebc1ec800f0cea198ca3383232b8e1d3c1b6886d044513260ba806b07fe13243148175099613223e8c5f321b91326264806b0f1205d4227875524ea1f448cb899f22f2247a3e8c99f122513262228175089e01ac0ef8755003a005c26481091246038c3e8927513651f4619996f51ced132626489b32be24d6a264c3ff0c5105d6222844f00d6003c33a8021099205d43e8881187b224323e8d48f0fa220444b48a169023256495f89b28fa3254c4a791971265132622288110fa2576c2f88455001e115c00b808909911f4622781df002e0074084875508aa003c04596f30afe24146e48f551ce21f447a749058eaa1524a98481582a21f22408c811102a0794035481580d620441ff8789088a115400780210cc65bd40b989710b4e170c2f886110c4e52842bb953328fa575c7ab4811888a19c422a800f004219ac33187bb0e462044b7a817312e2169c2f886272de615dca99870120ce41ac392906c9023111440a87bb00d60c54408481587f601aa408c3d92f89111603584550cea198c4a3844507f60c544e244458cea198c4a3875108aa1d3cad88355029e0d8403583d91f36113c0ef87550ce200743358017021211143918811102a038c2a68e871cfe1c544c648159216249c3bd85ed0e2a48d41d2890e9023113c0de87550a7220542b788111236249c2f486bf11221d7cb9048118b76280c4ab85e9134d16ee0718a8f102216eca0f48158a72113c0de87551292060448e941f31ca20544e18a0b120a4d7248ec62b123a204c4934949837a242cc468948928f1d54227806b128e27fc00b81df003a573408484552ba619c4335913322f61c8c678892710e6255a678ccf126c6242a678c0e30e2a3a224ffd5cd08aa574c0de891f0a9a44cc8bd8a1d129e2044b46494788aa574c035917b08aa574c007802102ea33c44a389ff02b63a62449c6710cc6224a678d6f30d7e3d824e2c74f0ea256c41ec83610885270e38a8a0a934f151c9d1499f8ed2079a2d6d27522f226cc9728a16824702dc091406b8cea267c338878f00d6275c2d6844f03be1d5433587bb0e461c5431889a70cea198c3a78f6a933f01ac3aa844f0b5a270c3dc89c5126e274c0c085490bca18f445a91531166435c338801d0cc606f4a04941f133e245418a970f07be33c24e2c9d30a92179431e88b522a606f44e28915081234e44cf919722f2273a69cc3150ce2007433189fd19e3263c13e8703317e07624e2c5490bca18f4459966b22b514ae3af852a938701ac4de881f8096113a2d6c06b103e16b40a7844f00d61d540de89c3211e57344e289150a8262324e1c44f0b5a053c035875513a61524a2345ad80d616b44e987550a923d6c4e1881f0ae219c433189c50e0245f24e1c44f03be01ac3aa801d002e042448a80e31cf1207e4e196f3298516b622a95b108c319d4331874f1edd113e678806b103e16b423089d31a72275c49b844f26c6273a227c06b19e2207c2d6846113a634e44eb893726c2267c2f6926508aa01ac2308cf113a656c4ae9835506ce25942d68937103e0e8c22789bc9a73477c4de8937074611548b389cf0bde56c4ae9897106ce0d847904cf1a32a207a4cbc2dd24d52596ad883612ba516b640f91e3103e062c230863700d6274c2fb96250ed201ac4eb87550b5a1894a8389c48b5b1d5403589d70e2a19c433587230bee25944de8455132e16b4ad89115139e267c0b1987e932f062c9cd45ad8b5a270cb798f5e9123224447f88e28b5b4304534891525fa16b470a4965a3be275c7cd95f3139e150e0a7924288c3207c2a1806b12ca0ff42308997138617e48d4861103161d54ae389cf0a9252049898c2987264b7a230c3fd00d61d7c23089d6932f25941fe85e500d61d54a64840701ba57dc30881bb0c7e22cc45a888d2bbe559c4e28601132d25964b2806b232a270c49b87f713012cfe8e383690b4125deb7a81730b4d259e71181ae92cb25944b385f128a225c622a800f004205ccb7a85a492cf25944b390a728a225a6b2c89ae92cf25944a785e52bc6514449949658bca01ac49b896512b2273a4b2c5f110f222d48c094150ed2450c4eb495982b64caa2a1c81f00d61d548ca89bd12b224dc2a185e500d60e8c31f88b7110618dc22b981f26ee1d6c0cb91052456273a2a1c9371386150caab88b723da)))) (q (q (ReplayFast.packedGroup 6 0x343a117c2010162186430b86150b1a16442e485cb0c1600ec02d802305ba0b6c13c82732a261edc0f98d1121c21a5c68b822f0a2a0a446098b5907e230e210ac2010b1e16342c582e71a120a3412982511a2a339c16e86ad090233e46898095021e1a2410a881d0fc60304117826b8dbe4aa202ac02f1a420b9402a41f98476404a02ac1f9005e348402a826b05c60d6c16f8d6885c70b7c6ae405585c60b9c0178d210286015411d832080ab0ccc1b88d4f00aa34021b8c33306b60dc46ac805580aa0a34ac1820c86e30d6c68242e39f7207e47dd426d8d4e1a4433d426b85be357a117cd1709de344a0fcc393005e34840a1c5c90b960b7c171838e812f246c0d7402f805e09b40fc8143045e0d3c68d834f069635641a78283012e0ccc7d9824f102e206487988291076099c13586570daa1b5c8728371061e35a41758cfa86e3160c21181d3076e214c4538ce3070a3392117c0b1005e0e4c0fc828304ca0bec199822f06ea0af46a78fb3102e20a43688d93063f1b6488f422f845e09b2017c26d005e0c7c1a583431a990c7e136802f1af60d146a7402f84da07e41b8831f1a1e00bc1018283012e0ccc6bd8349085e3dac9dc84830fc2437cc2b8dae8907030437a8d92885f568c6c8431f863e09b21b8c20504da099417d80b1057a0c7e1a18d2a85cf00bc0168d0884db050c694422f86a6365a0fcc14303f208bc1a483431b2d08be0a181f90506025c199822f05ce0d3c6d98d8504da3562173c283012e36546bd8d4f04db56248858fb2845f0d4c1a58d9683f30a0c04b83331aee35d4ac4882d21be07e46b98fb31a960d946bc41f986b635e20a1c1431a1e22bc0a181f9040a0c6c1418097066634341b88fb3102e43cc41495891a320b9c68581ff0d62194caca8d16828707e40178283012e0ccc0a1822f2b120c7c416422f890607e413686fd1a7a0ed4117842f1afa0bb467f442f85061334102826505f602c421787ad857a06ba217cd37085e0bb43d68d06899b08ec2668d60845f08bc129823b1ac635746af8eaf1ad108be1418333045e1f366ae8d5f06b635a237ec48304da0ed437e8d7d1b120d6c6cf46fd89060ba41bd8d82890707e4017820504da0ed418d8283012e0ccc2c7858b07263ecc1b88817103a43cc41487e32b12120caca86fd05d259bc6d646fd83fe36746cd86b10ca7163c2c6942e8907025c14195892b2a09ac32b98211ace35846b286930906043c266c2ed19f9120e14180970182138caae41f99a3a09b41da81f90906354432981f909060e4c18d85c90b960d947b98db28907194c1c9831b0f990b9ec1086572ad507e63298283012e562441687cb03f23df4121822c83f3025c141958910621c3413683b5200e086410b81f90d5a3f2c15b872d0e52369a0fcc1fd012e09940fc80b10c3218542c7858d0b16164433d84cd0dfa0adc2418d0f1b12362c016814308a21f3c02682e70045401e14181af04ba096c80395a119d60d9467650079b220d946d54fcb8e5a3642329cfcb0ca535466c482e91b29194e329826d076a35341bd8d508ca7401c3295013848e354a803c31b1f721f362e485cb071909b63e6826d0ca63f2e7dc8fbb9af60d946c24fb986ae3dd61af8d968ca73534190cd4f06b63562136c7cd0506025c199802f04da050c7ba8d0c84db194c190826c9eeb343c457c35b1a3520be674835719d51f361418097066620bc3e688ae905f0ccc1418097105e205c7ba482f9052099a3e6c7cd105e099a7d9c02f049e08327becd5f1ad20d946a44f759a1e3dd468a825d2af234241b28d1a9eeb346c2c7858b21950b9e17380ae99f7043c67d4f7385d20e2a757c35b1d5d3dc624980909ed71a9c7b547ad8f5a1ef27b5c58f0b1a1a2ca164f5f87de31e27a7c03f30693abe2c7910e9c6717242e5838e9c4f401c71d828b1f95386e70d828d05220a0c7be4e1b9c36389c1408e329c370a141478e1a9d170a341488d549d13439cb6c91c69d0f0e845a74e7f973232d273cc88323da2d5273bd71d0c79381670296d49c2b466c9ae4e03a15a4d72091c3050245237e1f788de871310e41c4409d813a610a2abc5571f65375e0c798a290e317bc4384db9854643da6dac6d92399351615887069a7f01a46dc465b8836196a691d5d100d51aee153979485730ae469140ad815a1aea69cd2f700d533c62f4933e983f5784a194239b10a08e24eec14513b928762a69302941f177ca034a0b88225f4a445c3051115280e315970093ff1034b2849db8bd255324e2c16f2ed5270e0e790ce934f1dac8c849a3a29e5092292c79d245a14924cfc5573075221e44386030c02210ca5c4887817213d49c788870c0a23cc3ca498d837a49220e2c1c525d9261611b838e92d300dc9fb495982b62c124a7c78b27a125266f298b6928f0a9406b435d808a0d7410f4927851e0a44701491db15a249c48e8ec4924f09141218dd69247189c9de491d849e3b7a48dc91d12366064121824b1f0d247648e8fb9049e095c7dd491d9ee63dc412e8f74923708ec120909c820308040c880a72a6a005c08081948aa718dc31085cb03d9029e1008009003a029c0ca454f8a9e28dc2a98b268d0f1a1cab7490f8a82596a40fd5470fa31f44394872d1eb91f4678787251e191e9619c8a0e8eab065cb7446298cc2307a2d6c7213101) (q (ReplayFast.packedGroup 6 0x185430584cd0f0a183c2ce86ad297623d447888072256220c8e1814f0ca20c842f88c6716aa2f0a356c6150bda182c11784cd0f0a183c63791df06422da40a79591074a2ef22cec4cd0f0a186c307859d2502167c235814f0ea21a4c420459d8c16120c266859d0bde319c35f86ac897308dc25c86b68d5b59c43e6459d899a1e1430d860f0ca2053c35687510d261674420d393054d1ab63c487850c1e1944b678483108205d411784090f0e185c31a94ff238e051423a92330d591856305822f0906589c581460b8906133430a85e50f9e2bf44b78afb0b3e5d843058571145125be266922f0c7505d61178409090613343c2860f244205d4498930b135619442e185c5112d05d62419221045e102426681fd04061e1430f87790c1e1da444b9885042217140be83930ca21d4c80f947702ea25364b7940912a105d690b81751299339e1ce833c896712cc2fd4ce596064c2c63b4ce38ef2456c5b74c1f83865f048d54ab781222f946fa497798da46bc57e491baa3e3b3a457cdfb169a0e6c453c6c10f9921a62f794fe907f20fc78c4853a9124892420c021001e11544bb483b97822d04c6e8ad29063001c9c2482fa4a62ce240ed48f0d9520169298b028fc710143b486170c6a2adca0684910722004c84547cdac8646aa241c4cd045e1f34bb184830c1e109c3bc85f30bb2168c3f0d1ab0f5f1ebc478460b8ac2182a3e6d7630f991f3e2aa909b29751f36117860f084e120c5e185f90be61b0436687531ec11ebe441978917f1182e30586408e4b06b411f8df08dfb176c91246d582c6056458d46d180124d5a350c18f09df50341c8422f8f120f8426681c30f0a183c11782e30daa0b6a117c4cd038608bc3bc84ef0dfa1a8436846fd89de133411787850c1e46acaf888f5100e2eac8e18b1b0daf053c19044ef899a070c11787850c1e2be48d78c5b09de0c8436ac14f0da320140eb46ad8cf61a8e359839089df1f1427746a182b2456c58e46538bbe4ca22c6d4b90dea02e42d944ef8f125ed2266c22f0f0a1e243bc860f099a311c3c988f5100e22849428c8309de08545b944ef988e50240de84ef160d13363c484cd0b1a5d8c628461590f2182eb0988b48b1b1e2430787b9084e546c57b81770ea6313c0ad8ec2899b1e143c4861f0ef2183cbb184cd1206109c5be81bd0f2623d440388a1250a327c277d20705b51336bb187890ef21e4c47a88f1100e44ac4508883250a1334277858382b24de2277cb1123be2b02266c7850f12183ca0481bd16222c3c903832086e310141b894aa89071e143c48405031e0eb48a296cf036510be3dc9627294d05761ce815d1d65109e3dc957486e71a3c34691c686e30eb46eb82d5089509ae2f88650845f08543bc92f1045e09ac42f804b25722d02135c789045e0dc43c4822f265a09aa1b8c04b16c509ae5db83eb168108be3c4842107c209ac1cb842710be46043cb8861110608bc20d83970ede1c94822426b80961e241b8814f0c3e0844135877906e60e163c988f511e244ac441937886e72694560437186e2187c108826b0f1210841f0877906e63a4c0ac804b22b62b321b9c7850c1e0c821b8c61f042209ac3c4842107c205dca0294d915960fac58743218bde1942173d605169509ae025826b0c3e08443c487790f2623c44419759168509ae3c4842107c21e14307826b2d9e0b6c171c7531e790b6e2f9865084d7063c3b483e90f1210841f087850c1e09ac1c842a78386624c8d5426b831e3c6441f8f3d0ea65bd43a896530d1a1a4c2f986512c8e059c7678f371e720b2413582dd05be307c12997ec853f5fbc911426b9e323c14164883e845f1ebc3d39046845b516438342158c3e0842106c59130ed07e620c914681831bd4af594ba80ab104c9eb402f98761c54621402d875606d200cc01900aa34ec3948d3c803300bc69081f9003200b415381ae805b083411b80c1005a08340178d210dbe08042c7858d0cf61a4c1b9420d9abe08bc199801901820b9c0fc8215041a205c8798055045a43943518da8845f00bc69080c1005a09ac35686a10666006417381f9042a083440b90f321ca357a10ac0c100aa0b8c060821500aa0c8210ac0c1005e0b6c69041f9818200bc690827f1d16085414680c100aa0b8a060c019005e348406081f9053e0d946d78291035d07e6060802d80aa364c3948d94803300bc69080190486091411781f9054600b20fcc22f003208ec0178d2103f20b6e6a782a7042908be00c823b00aa0c8400c8247048a090c0178d21105e08bc7ba8d7a845f0a7c1ab95a11afd08563458840805b54dc4174019803200b46b280550e52359a016c02d018300bc6dc8d20805b00646a4824f0f99006602a802f1a420ccc2c58215005a006411782db05ba1ab41358e8b06e2093c1288385090210bc4348729103a340c6d087e3012a043c27780c0885f36041ad8dae870b33a41ad8cec86e31ab413583219aae1ca46aa426b8402163c2c6826a85b70064117805505b60b8e6ab872d1aa50b6e12782531afe0d6c6d5422f80320dcc2c7858b1a9e094c8658d90803300bc690820105c608bc16d95130d36365c2c785c90b960064acc42e385c633b4171825b1b2e0d5c6c242e386ca0d7c675825b1af508be2c685910076561210ac333005e348410a8055045e339c12d8d0d06ae) (ReplayFast.packedGroup 6 0x52ba04dcf69087e3c3a019c35f044100c61ff86c9104a1d9c9fa400387fe00c400180330dee3d1a019c031000609fc1ff8d051e0e1c1c0198ed11b723bdc1418f311c1a0f64a4140339a6e1e2431a8281051a3cc477b8e0d078a4422018c3ff0e3e00c47a286c90d1a3d2a018c3ff0e3e3414783823b1dc60974791929f2ede0ddc21e91b080070ffc6828f070e3e0ecc0fa8f4101363d140018ef704e209ec3988f471b723b44019881721e600c43968f4880630b7c1728ee3260239ba001c6810842000c40b883910d652141878ed102161cb439a87311e9a3d247a18f470f721c6439086970e0215fc2718505092600c4706409b87fe07d47a08d051e0e1c7c1d9809b1dee000c40b94850c2a3b420fac71f093a0ffc6828f0708420ecc7a2809b1dee000c41c830f02161cb439a8731079e3d247a18f470d3a1404aae409b84e206ba019c1f51e82026c7a28683041e376c19980331d2a44747a5409b83ea3d0434786c70e063d1c25d86871b8d000e879882904ce026c13480031cde195c36982311e920bac77143cf87fe3b446828f070e3e0ecc1e78ef7050211947a28253035e0f6c798446585021b3436491030d1e124c33e8f471e8222ac01a882d21be21bcab884651b8e13acb698f42879f0ffc6828f070e3e09c413d83cf1e8a440c7a3828f035e3d341278f23087a3cc21e7c3ff1a6e1e2431a82532b4606bc706828f1e623d1c4a383cf2211341617d83ff31520ffc7a6423b8476091c76886151e891c7e38f87672ed9340e2028dd6848309047738ede84830904793823d1da90906120824b1d9909867908dc504c23cda680c5650c9933fe2b0943920ed33f63128a7a99f71da40cb8077071d33e60b781b88d6f33ec35b8f3d104633e235bc6b719f73c8478c8335066e3cf476796d91d252fc637a8bf099f33c84767833b1d2533b647a880703b9296e2b0855514b51ade79e90e300161ada112c0452d9e19841124ceb810206e2674c18d2e75339e1918235070d338e671825504b63e1a671cffb04a23e5a5dec7bd0c992eaea5d855527c528461ef8a10935f0fe41d6927507b224120a3d4bb2f5223c2052c619028e028c05281369357136496e4977a4922b64c0b81bb01ba4c3a4b7d37b25121cda476c78907ad22be70d8f891f9a0a1c71e48538ab202e437a84c929711c9e393872f1e1d210e19a8fb69083540c782482fb17e62f240ecfff1fea0cd47c547e3832e10649eb47c1aba647c4ba346cb887a3c5224fc5eb25b647b49cb849e8d6f0d4cb3a40318062119208ec6b7022e04746dd46b79b82045473446ad8cba56720fbc24d004e07da30bc6f71c263bec1438ed686fb0df42eb46158d221b2215bc697056e43d2264c6030c0a23b427a44b9a0a641ac3858e6088db070c44743998e9a4742135c56d2675052e30f84cd08da12cc0a584c90a2a1de4266848308da052c30f84c922b61c8425996710c2e58ec135414b842a12cc2368483099a1e143bc860f097205d40a583930c2a0e6440e88ae8c2b052c1c9860f0f0a120c25984b9042a11b426687790ca217c4135d15b04d61456a0488ae84d72c9c35f87cc82971e1425c860f029609ac3078785090612cc0ba846d099a1de43a985152ce23acc0ac81630c291456b2c83998b4618520bac5d90ca2523a0a5c17500d61da411784090f0a1e24b48823723ba12e40a58215096611b424184cd0c361de430783990ca217141c5831b0d6e11d435685150afe0c5406683e508851ade35b81591756200c4238ce68d6f456c30bcb2f09be2b821ccc1c310a6522c1cc882e8973053c4d284cc82971da4035846d02ea08bc20484830f0a1e1c3c4860f2a0a052c25c867b236653cc381823706225a441c882f1087a17140c99545203e53fc0bb44b98dda13340e184b9029e075c3bc884289731bb43bc860f0971052e376806b02ea1e143c487790c1e5b3c0a591b309735a0c42186b68297422c0a587890f0a5b3ca8286ed0ed201ac0ba84830f0e1de430b860f0c6a1e5447a88070d6e5404b4185a70b8212e433d46b7896611b424184cd03864ab4902882e8d5b186c307955a87331ab45cf8bf907321b2a356d7b72b7112ce11787b9090612cca8d81768ca7574c5dd84710af512ce259822f0f7211b424184cd0f0a183c19087530c2a05647614615a35623c42cec8832f122b7a259c46d0ca61332236c483099a11b4402859d090611b458085df099a46ac47a88a10b2a116c47988cf10f623ac446858512661d4c0ba822f0812070c3c4861b0c1e1ee423c906107ca1da4a5594370e1a2bfc6158afd211e1bfc57d8515210e0334514446d899a08bc241859d0c2a05d40e1860f02b611b43dc84b30f823192259d08f0bea61244bb8647123e14e42c644798f0a1e1c8d994f288db17b44d781c30f0e187c30d87790c1e339443c87cf116a25dc8a9918103b25c5c3ca80b118121bb428985150a7212cc23c84c929aa247c2bf846d094e48cc309817d1c4a2f0223cc60f0c361de46728879116a46043ca86ed0386454c0ec80b10a2614542598311116e47b444185ed135e10243c28ce303024cc406e86ad05ee0bbc3d391b30e421c7c139847908da427c3f146ad935e08dc8ee883b08da2d5463246158d5a1854a258ce48d5b48a45804615a3be17b49858b6d2b22182e1d28bc08b3b))) (q (ReplayFast.packedGroup 6 0x1f0620c81970f5a32548f4956326b2247c66a80dd0a9660949db88b28f5b10641f690890b7e2cb44ad891e8b7f16fc4bd8cd68b7f422459698ab140e28140fc8b950b7e5b8232fc39f17d9138627085fdb14a247a270c4e130be3252270c4e10b7f0c1c5f644e18832065c9ac80dd07464d842168c6d10c621b43f78bed186a01b405b811e890301bcc5d842c886f02a466c856d086e585466885510d7e3d54b5590e8886f15b40548cd90c1a1bd49478cd10aa23cd47ab870b1a8a59e2054c6250aca19242e090b901ba29a466884d90d7e0e0cb018ba1037a4cdc03d880d22a602a49028ca1233231e2054c1c30f0202a466c8a690c4a13642b28cd10c921afc2e090b901ba0e0cb018ba1266e20348a9918123910e0e0cd891f00de157c6e48f55271612049a943618b1a247a054c1f5188652ec23680a5015107d60e198728153247cb018ba0814b06f447588f521ae201c0eb94b9123e01ec0a795f3167620a4a608c7907d211a204bc545090e18ac3af877b0e2a22449d2961725b617f42f585bf1659002e63185ef0c4644dc0058c611ab9002e18a800a808f1becbb2400b98c6188c36690d90ada546c89b85ef0b1618c405290f1215e04dc00580970152069402384370705069616381a50579025e311843d008e0f7c6aa9786808f1b3438382dd0d1e06bca0b8ce31bd237b41278ddc8017188c2f780a521e242bc09b800b008e318c36690d90ada44dca8d858b0c6222c4054843d086607d438380970d1e02b41b083c1070d0d860058009259a03dca9d41f5aa3610cc21e83db07be438c1c340a98f5a02a416381a5a7ce5ab2054c70712cd029663191372d92011c5f5862321b215b42c58631014a02a4b518bf08153318c89b96c9008e0d8463540a5a1b215b4b1386230cbe011c3a686930cc2318c89b96c917d6069429c81f4808f188cb138d2321b215b489b85ef18c6162c3189747238e1f04023865f0cca3324603928b2da22fa4052862109c2028c0544c078bde188c89b8c630f824f9c330865f238e5d1c0238beb034a43642b685392c4e07d62c5863103ea1e3ca7d8c0723b6388c1e3868e999343642b696270c4644dc63187c10cbe17bc33291c72e8e011c5f58d230c62023c008801309c223a4a7f858b25165b44a9d4c6b86ce5972630d0e7167d301e6028c0d1202301a5f8d3f903e92fae1d68c63226e589c31190d90ada0694c4a8d551abe17bc6ae8beb0c5a14e45f8976518c231ac3af877b1987224438a84872ff92fc663191372c4e188c86c856d034a62546aa8d5f0bde35745f596bd2a0e2efc37a90390dea10a47d681352d252fae63a94c518e231a45e286f50bd240e47d6824f04aa21da5f4c40701d51b163628cf48707110c1c188b0834b43642b68539226e318c0d2877b0ebe2fa45f8839b17d624043c88be311e217a435f972097d71d7cbb28beb0e2a25ba5f8cc630c4644dc1998be9034a357c6aa90d90ada14e4a8d8bf12eca35825f8c77b12021e4447888832f525e245f14be9834a318c89b90d90ada2fa2595c75f16562c842f486bf17e12fa637a875f2eca2fa41cd8beb17c217a45f8d72111212fa637a877b0ede23648569375198617a493241a5a26e188c63183331aaa589c2f781a50dea455c66486bf1aba2fc41cd87cd29f632620d2cc630bde188ca8d90d9226e589c1998d551abe35946ab8d230ada14e42c586311aba358c0348871026243c447481a51ace0e6c5f48bf70bd21afc95994130f2d359e81d903f2d464fec39141a5829e01a41c983ad087a54ac1638e2321da2bd45b0875b0349358e63185ef0c4644dc1998d5d2a364364b138d551abe35946b1975117d135962208135087e10a49e9902c9ac71b048078df704a23eb26b0d039087a41526afc6230bde4ff41b987c092031c543bd86f51496502a2f5c5eb00e624026aed50f1d1259d4a2f4d578cca5bfc3e04d558bde5a849f387c09aa717dc0c581b09aa318943194d4f8402080c87d4d4dab62140c85d47ada92e1eb26a5c041306d352609f8037027934f677e8ed905023c4a69dc5f3035a4a3269bc58b215e51e2695cd371a560a3cabb4d37866a38a2421c843204934ae70f8f8105223e3a421c843208534a6003801101b102be3068611015d347624d81f69a373b3c68ccef505023c124a3c0a1128d17ee2fd940c9a2f389c68b8d190506395268ccfdd1a2f0a441428e309a2b06bc78a8eef1a26091c8ff8f629a274ccc78a468782c64a14850951c84771a1c11d4d11860a2ba2687c2ff1685343637b8f289a17058c0ac8b0e9a134f540ca4d07b10a4c7c03580ea847708ec7c14d05807e01046f14927843e632c67548af8dee249c4578f0e928f00dc06c49278dee3bea457c2811dad22ae45589271dae0a3470948ab9d924c14703486b806e25a4c2a468f9c361a3a292c7150a4920b660b83f116b920a60b181591675205e7e78e350ecf0a447f5469da926471a347c8af0d1e0a4c7bb468f9c3a0a2471746879faa3de41428f988d030a3c80c8ead1d6119f61478e43066a392232bc28f1d8113ae27586571d4e0ce47f8465786760cd475244eb9f06557c74e44bba02e0a4c720449d8012406a232c0a1225d0f3e1488f9886bf1a4487a42698d3650c211dd5c11f9108c602c90bc841f0bec715828f051a39920fac6d1301e) (q (ReplayFast.packedGroup 6 0x62142ce896d10920c8c1ec9069235a339c1c589a704f209ec3b2867b004605ac10e836a90930ff45b6875310920f6c5ae8967123e200646080b722b622d4302880092cf602cba48b8e90930eb4818839b16952046011816b10211676424891f12f60f6c2ce89672a8623024bdc849123e0eb41fc8639118222e446789670f7659342ce49678f121da4bb781e70e1a1c845f9856111f121261d683f90c7226bc18a95613016604c3a9844b0f765dbc6eb82df124e1b34c0a8d3d035d1dd629b806a8b3b06f446088b522a616749248c428b3b230445b8883116a454c2f2875f037a1db49249416830b454c8c081d90f2a02c4b3b41838c7216740c1818519060e8c46088b3116a22fc856918110ce16fc216809919424cd4394935c8b7f320c0cfc04b16f506160c1859d232a18e45688879116a454cb2c819f0b7e22fc43386390f7e10347a697c908460614797419f833e012c5b645bf90f222dc8f68b87030201ec48f92a117b5067e62d8989170d060e2ce8639012e16fc4e589cf10921dd40cb819f10f222dc8f6818319421da47de85fb123e2f3c4add2a10b7a5aea2fdc769032e18dca8c931f0422622430c85fa830721e445a91530806065c0ef84210c721e644bd83f3314a216448f818303e606ec9248c1707be0c44ac54183b14a247c4e689c901ba041c64d854b03062f3a4a0c5490a45067e2df819e8eeb16fc42484210b3a179c04b8b7b0302067c43c91f5266222d41f4915312b632841fa8859128227344e480972fc61dd464d495b90f222d48a98b7b23ea0fa445988b11283247c4c69899182d22c6856935d0e1a5cdc9c48c9a90930ea40cf45bfa32a16fa40ad65918f1060e43c88bf0fe622dc8f685e700da4a841d2812103064b6405986bc8b7f18e42df87c7a65e197e0f287ba8b7f167443c88b522a622cc86b84212cb226b44d48b6d23ea4cdc2df865f07ea5dbc42c872118e61dd607380e511361af60ab88148b7f21e4b2c88b5230218e43cc877b0b7e1af41ed96fd18111af61fc89048b7f1d7c2df465f9742262463c45d5820e326a2dfc3931fee2f022cecb0f0b3a465458d804b15951676587859d160207946988b3a8b3b18e4a47863f0b3a22da270c0c5258507161ce8aa8833f2c3cb2c8c4e812f067c66c80971a62335a0cfc19f172a16fc5968849033e2e540e28cb109c2079464a45bf89c232542df927518d916fe04b8cd7118222dc441978917d9138604b925319ad067e04b8cd7033e32c42708b2d083a256c48f98b517d913860cf8cb10746025c66b85e50c7e22fc43389410859067e04b8cd7033e32545038a0507d631b48d58dfb11ea2cb48e298010c7633121f5c1970ed20ea47de840b00ed0b5e1cb926c833f105c8c94097812e2e540cf865f1659067e0cf82d70f7232c404b8b9507d6247c24f91951929127e1d184818f020a7a1f5c19f0f720fac65842d799b216fc6588097172a1dd4596936118da065c20183a903e2067c04b8b9501ee626448f8c350e0e035c4b382cd087e63220cfc097172a0b5c59688b11962067c2708cd8833f025c5ca8481192a0b5c59688b119620e8c7978f3f033e52741f083431e3e0b94b444481a42a17549c1419f812e107c5ca417fa446218c3f7886123da0c340378481244e067c093849f0d7a05fc0c181570f8d22c604b8b951162297c32648b1812e2e54203949d01ee041c2bd860928e90b5e04b8b952aea18444e38097172a55d4308818b257a03dc6588097172a55d4308818b03da4af448f830d05ae3c523bac0970cbe2e5204bc0970eea30d438387c18dee3da23bac775165a025c3e08cb106221004c5740978f8232c43dc8cd90ebe025c45883db22d63252458c7c119621dd4596885186225bc204bc7c11962025c48f8c350e0e0ee637b830501363ce204bc7c119621dd4596809730ce3362077d7fd1121025e3e08cb10eea2cb42fb84292be6602c5f68cc50bd21ddcbb28c6d012e33542b68649029e02040de877b140e2814a338165192a48fc07783f1269623f48a9885103b60ee40588265015d1dd65f687c119621dd41d294091e5e0ea4636477597da1f0465888b1123e1ee466c875f0bda0e9436092cf0eea325446c88db215a460418a935d27121c3466a894501f6469c61a48b1909222c45f64967821630d438380d70dee234e18280b71c7922c608587c119620ea445888d3186a1c1c06b88df8dee02dc70948d387be5062458c06d0f8232c43dc8cd90ebe0e949e54849a81231b21f5c9670f82335c0e28cd911be469464a83ef233a31b44368bed256e30d20e2c7c119ae071464a976f0e1a1c8466a85490c82234c45f884910ce30d44368c6d072a2fb20e2c7c119ae0fac4a081c48f8322c466c87c117d62cb2458d18711612fae5f583e907d63254bb7870d0746502463683230a3e2fb461a9637180f1b0437b8bf1984e590439c4beb837a06041d1914a92cf62945ca48b1965a197c5ca887517d91f06458865f940e28143d68cb10cbe16fe2df8cd88f5b17dc21488e9007257ca32fc5f70c62063c8ef8769083a629c1088c23196207c438686190c92037429485d70a722fb466a84850d820c243ea45bf8842197c64a83ed0b7e1eb448f807b1729197e3e08b2d09c22e543e08b2d0cbe5e623e0c7c119ae4784458c04b17291f063e091851729) (ReplayFast.packedGroup 6 0x114e3af8fa1179d02a62718183005e327c054928b18ee0eb4c098c410f5e25121c1c86d188102a601784e30306327c8ca84e303062e7c0548c7728122ce2054c02f09c6060c64f865f09c6060c59c80a909c6060c017932f193d071605b8e1882f7100cbe240a982ee532c63b402f896605ec312802f015255a42fb891f28ee192453485390aca07143af806b235645ac47588f511e62234856887b119e13544288a0d0f59071666885e90d7e46ac47a88f1100e21ec44189a8815305ec2598a6901522c94a698b2c815305ec43b802f087a10fc21980a9096629a4a69838307be05dc229875f151e071448f817b14d2319430585ae951f05dc0e284b3156d114e6688c790d7e0e743e6438394d218946168c430d7e23445ae8197235207c430e8453123e157c1c185651551114e5348c2d0ae6580c61d86bf1122121c2a292db151e114c959487782f600bc05484b314d21894325864d297a176429c8565123e21dc5928b2d8d7e2cec3af878119e921de55483df02ee532c63c8c6510ee31ca554cc2d1876310c43bc6bf00de564c44847eb965a2db2266d40918f112ce0bd87b9211e189421391df015200bc325864d297a170c29c8565123e13341ef84b3285513366168b5d15e230ec35f937e815305ec31280a92ad217dc48f86490a721faa054c17b005e133413f83b307ca2aa421980a8888b03dc22240a98f020ea40e196fd11d623d442790ad10f602a443b91f32d4a0c6c1db83f126ba135438687ed314a2e6a054ca69167633440548cdf0a8a17ac5fd4aa98f0252f443bcc35123d1f86b7e97b92b5513360bd87b904fe189401783b30ed21014a5583e5075246d4325417b89c6060c017817b18820f7c3f08c7682f705ec0c784e3030613346708783080221dc47e91812df921deb2f84d5173e33743d8c10703e1133613f817b031e0eb42718183005e0ecc202914507ca0d343c086f72dfa23cc4678bf905fe1b0439f87390a721c340dc81b300d217042ec85f90eb2333c43b8cdc82f7138c0c1802f019a31040bd8ce11552065c20181f101ba533c083891f19ba153426a98e7024505eea4784e3030600bc0668c4116720ecc3b483e50f025bf41d488eb11ea435c403887b102a247c0bd8b9f032e13347de417b902a247c99b946b01ba02c418a97e3026e04f466e80690a7215c45d78cce819b2ce41ef817707be31dc0ac80cd19c21da4202814b0f6210f43a9817a819b0f7c9b08c76805f03345f28625181255a42fb8427123e19243c085390aca00bc3f5c305016e17dcaf98429029e01a40ee87eb024d03be1d68403310a1eb2017c5f700f2310c0178c3b0d7e1d7c316848701dd30260668be5181229a46308bed123e15cca5e87b9167633440548cdf0a8a3cd2630c0cd17ca3024630891f314a1e6463583f108023cc2635cb2d16da0ea45284c618f0630d60e18bea981329a492c807897db070c5f64be5819a138c0c18c4117ca285c50a83ad0f025bf447a880730d229445cf898d123d2fb63c08bebadfa49749244be5967231045f287812dfa0ea447a8807102a247c18a949917f121465c78b9b0e2a421a066c851019a138c0c18beb0752052cb4e8be497d70334202967e97cb2ce40bb875318ee056475c4b9584ca59da554cb3911a22e7a066c0cd10830ea442042e586ea0b941b5484188026262172c31b038643548d588eb11ea213c40383bb2e060762066c4e303062aa418b80cd089252f45fc840319c2523c360975f173d03365548317019a1eec2b98a69028204f402b86cd011e00ec15e82e510812cb6565936117412ade63c8b01314a23445b64aa9923e2aa4271818302ee2cb45348ab70f7629a40488be51b892cb6a6c8b389553138c0c18c7718f22c044688b6d080629a4632875f0b5e0e4cb3f4a5f861a4b82528c4012ac1281e8c09142940b06449ea81f0818f08d43b4936b05a25f6416f80c6939b48f4b7e49c982961d224d7cb4b234a2fea4d6c18b0c721e0c1d6840303e2230445988b5215a454c40a9375020e30ec18885b69353470c3b6814f0b724c640dc4989874610b41848b4a8307494c0c1497b8ebe5aea40ac1c3249117ee07b8d48899b10143b48197112e4c7c03585fa85af205459d41838306025c16b84cd190620f693c8bce899b273c4e583ad080225ec6508dd7228a2f3c11a82370d82262448f85610616230445c88cf11f2591439f870d182e1bb4b9683110c3e13348ee931b07be086406382c704e620f24c4cbcf0d8210041d68315301655843668f27302a0e6c1a58c4e92f7259c48f896d8ac2190445b8883116a460445990ad0bca508a4b3c79908020eb43e9c639062a16de3dd844a8b3b0eac62785b7179d0b5e0c180970b3a1f4c8f18b8712ce247c4b582d716d925ae4368b4b05fa2d724b3cb8712da25ac076897b16da259c45f839590ce0e545a5497b881a41a41918a5081db031426e81cf01da5f724b3c63b0c822e3c2a491f7173521261cb842c8fa716740c18639081a259c3e9886d24ea0eac3df8849074240d41f782fd18851f4e4b381bd0c722b443df87530bca230445a88b7117e454c8c0888310ce25ec1cb919d03b210b41f78a1b2dd61d843ae90610f2e1dbc1f3867f05221f4c1388fee92f7461463c49678c722b446988cbe909346145fd459d83060ff40c783f9075a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xd861b083bd877a1eec0178097011a02f4945917b2be617dc214803902f20cb40e69835031e18c41d683f9070e1acc22f891f0026604cac68707092601e437c97fa88bf0eb41fc95f325161d4c4a79885301611f4366981314a21c1cc65869f088f42cca1f867a877b02f404683f9075a00bc04b844b088e0f6c18a921f123d0d8605e808d005e025c899927518ee137c5fc426b82d633aa0d1c5e50aad02f601780970346273c4e580bd011a1eb40c58c9f04d63284aa78c9b080e1ec2135cc9f0aaa062c48181bb299e0d820d1c02f012e068c48f808d017a09ac0178097123e02341de80b90ab257cc0a781c30dea16cc0ed43bd8f32025c48f855901721eec4d68a15142e1bd425c98010b0109ae2ac80b90386062c13591df0dea16cc0ed814f2aca0ebc5fd84df18f109ae0e189950ab21bd4a5d88f3119e5b045fc41a3817a60b404640bd805e025c05e891f0966223a038c30b024e01a403890ab191902f60d180bd005e025c37a808d12ce327c2fb980b191a15448db8c9b0ada1924306875f0d7e09ac386896e8347023405e802f012e0c540d186f5075a602c5288b8f09da46dc5cf8b9b0ada03ec36690d30e1604f20d1c921017b02340d184b3005e025c05e8b7b19421bd421387b90812183cc2e87b3077a14e43868c9b01b2585c48f980b191902f605e802f110e025a1dec409311502f6046802f30160c5404b86f5017a15b407d985d027a1ee45fd86cd19a21b0486985510e16412a05ec097297623cc46788f5111223ac44686f50f020ef45d08a191436337c66884d1185614fc29d934509ea117c2c385890e221c4c07280e7017a4c321dec4270f721024307985d0f6614e43868a030e6e332c3618bf2834700bc0d1891f012e12cc2368995193d068e0468315005e13341de80fb0a3212cc04b8521193e328464684090c7622d41c18c1713fa120c0d143bd810e0ef2290c7810a42102439082f504ca52ec475884f07760c6c2bbc3ad228914866708cd109db5c9ca5d44cd812e133466e8bab19351336c0580970a7e0c542598577099a327c64685e30dea261c7858f572d561cb47aa44cd812e14fc26886f5297630ac47585b11b1a368c446870b229a1482052c75f0ab21bd43bd84ec811b02348ca80a481b302e4268962b1ea10236052808d005e036456584cd123e00bc04b8559037a1632266d13316760fec26683db04e253f48608adf29a61ddc41d44cd8ef62b2c0de809727562bc206cc0d9123e00bc21bc7af012d036605285d50bfa0234017809701b22e3c3f586f5218218342ba809707f64a3c2da899310590366046802f014a17542fe83fb062a10dc266882d0ada03ec99c8d49027a204c06c8d29226a023a409c31507f60f6c13882ef29fa016c860808e899b025c0de862f102510de04b8cd1086e1bd42ba90c1099a337c2da89938a7e1c1c7ab45fda26602322eac08d0baa1ee424980a5005e025c2fe91b7105a15b42a888b18d7e5bba416cb9b28124a2c63945fd97424a2c26645d5814a00bc1fd831508920f6c416445389a2264a052c08d014a46a40dd8403032e07c401780970bfa18b422988130ba9114e0178453012d221e236891e8bfb477c650845388da17f2052c45315962c3c0178097297623ac856965f014920b68c58096896706f40e18b7a88a700bc04b80a50966247c236845316f512ce05284b307522944017809709660f7c38386f5105a10cc7b444b38f321fac46884b2905b025c383877b0dea1e547a388f5105a201c9d580cd037a2dea052c08d005e025c05287b905ca0ea4443891f017222c45089510916300bc1ef9514910f00bc04b80a5080a0c5444340a599421e045d081c3275652ec0528c42910f1ee417283a908951ebe37a81e58ab2221a046c1e5232a02320f2c1e5005e025ca479768870746048a9989c83cb2ce45cf802f011a06f404b940918ee0794670877b27560e0a172c14b114903360e183be811b03340468b0f10f222dc44192a3179d0336046802f012e523c3e7408d993e02340e1802f012e1eeca5d88f5100e52e448f80a9005e025c59c81c3297623d440394b9123e23ac86b8781281253049d5946b238631dc1f48c410162053c18a80cd07521da41728bf9009208641d294a1204d023601781c31672025ca5d88eb11ea201ca5c891f011a02a6c528b9e811b42b43c081c32cbe502467093ab18ee61bc620402f81521894017938114d202343d795690bee0ff448f864917422e3c2af85650d7e18b43af877b19862e6a3d7c08d015200bc3129381232a4a2c3f5408d815229a401787af2ad217dcaf9842900724a2c0bc801301191ebe0548a6929a600bc31293810f5e2cec59288778ef61afc3af8cf490774a2c58047af837a02a4534802f0c4a4e043d791f30c92247c2b2883b19a216ec665483ba51620ea3d7d1990f5e466441dc18103be1334a04875f25f220ea428d82313191ebe668936118c9197e30d861d28f913362668b3a8b7715342dd460b837a2faa017c0a90c4a00bc30585f7084e19245348ca10a721594646862d0ef61d7c64d86bf1985182e01780a90c1605dc62787531a163a62305c65f16f646a40dd860a8cbf06f4305c3a914d2323435f84013132305c37b860b19421dec5f596fd123e22c4475460b8ed21ee43da8f6323763da2259d409189d) (q (ReplayFast.packedGroup 6 0x2e3c36685511ff604d481b4071833e00f405481e505ae247c05c830d05ce23044cf88bf01ba219c424807125d625ac5b640718172230445a915328d60c342ac88bf0fe6219c4cf80dd031e2dec2ce841903e606ec5d28bcf029e01c2173c0b9061a2e7c1738c9f2ac64bac66e80dd09a241f444587ef1882218c436884918ed0b9e0e181d922a6217c52f8bf885af62945cf88c105ae25ac45f839516d90b5ec528b9f05ae2dec4738ba085af4b045cf927916950796017819f015207940de82d70966230445a9153077e46146218bfb10da49dc63c42d783ca0b5c1738ca110ea2f3a173c1df101626ba0f2cad103ca20f464f41e597560792054c19f007a00bc0c180a9123e0c341738ce10f86264464f84b9173e062c0e5841303e603740838cdd0e2a153429188c909d22fe225cc9912556327a173c0a9123e0b9c5cf844f19ba15341868bf907421b041de870d0e7a62c446a43bd8f8a4d0a054c3bd015212ce670887517f10ef69608b9f05cf2b4416bcc9f03cb202c5fc419f807a00bc0cf81e5170e062c16b8cbf0f7a55d430886252bee4af404b83e901ba58840838cb685af00bc0cf803d03ca2e1c6078c8313de27ac20f914707260b5a0f2c03d033e17dc01781bd00f6247c0f28cbf0f7a16ec65b952d07790796017803d033e0b9c0f244378d7e157c93d876e85cf00bc03d82e7123d0ef6447809685cf5dbc93a870d0e42316c5ed8cb72f122ad446c41e5990601ec48f846d012e18940de878117d603c44f789eb031e1da420d8bdb05ae0e4c1cd838b071e079462d42d7914e2f6a0f2c325064e08dc063861b23ba1bfc0f2856f2bf907962fb9730833f00bc65e87c5005e060c2f29517116a4604a5d8c83116e220c45990ad253e508c65f417f820e53d4849413ba42a17148f940cf882a15b439096070ba24fd201ec03d005e18e43e281830c72523c31f88b5070646045d585550dea4cd473b8779019e4a7c16b810390da310a067c02f194244c42df403d805e00f406787990f7a040c09d817f232a2b2a0bfc87515bd04ee081877b0f320e8c29591950fd621b4b1b8b5d139a10b2081c103161e4d948eb41038ef61d7cc2f83a3193e14ac5bd98a5123e10942d78097211e3232067c7990f7a2c6c65e93610ebe1dec62d80cf190617b44368bdb01e20e94360925f2df9033e3af88d1170e629448f846d012e423c65497330b5d032e2af889125b6040a01ec02f019600f40cf891f019e1ef459d8ce11432286c1d1830d085a217c8a98853012e423c09d8cd0819f247c02580ce8277157c0bf40cf861a5dbc386813b1596033c975875305b23c4a09dd76f0ed2104401783a32446218444191ed027607940cb92eb05d60ec41c741e58b062db209dd76f0e1a1044017813b03c321b45ad419f807a032c0cf8b3b093e2fea0cfc02f253e1f14025819f012e465456583a32ede1c34390813b173605dc3a98b6d0a7e585c0ac8b8f0aea3af20cfc02f253e1f14025976f0e1a10442228acb074604ec1738b6c827721b45ae9637180e2d2a067c86d15e258dc56f86f707421b045f8403d819600bc65e8cbf007a247c21b891f2ede1da4208802f02762e1c0cb84ed03962d6caaa80cf02ee1d4c62d86d51d7904ee0178b1b123e17b40c08a69195201bc35f855f273a560201eccbf007a025c37a976f23d21c845c38cb7037a12cc29f886d01e202fc9c6403d997e2c6c01e84b3037a32fcbb7870d13da27a41d997e310da32dc0788bdb0dee0bfc1d286c10e72232446588cd21ae454ca3f94c1266e07641fa809501ce1af442c40cb805e032c09d8c830dea067c0f2891e833f62940cf413b8196221c01780cb02766294a5d88f710ce07841de8aca83c35bdc4c4413b838632f4a5d88eb11ea23c486b88072256220ca5c891f027662945c3413b9636070ca5c891f0f0217b40c081e1275651ac06e80f101620c4c5ed83a516aa069c65480690aea04ea065c0cb161e00bc6418bcf093f0e8c184842d10c2220c95141038bda01bc5d740cb812e00bc0658cbf0f7a2cec670849f297a247a065c4b9012e032c266891f0ed21e040e181030c4a146427685ad0a4218ac2a6830d0a76488c1d198d68a7710740cb885d10be454c8c081d90f2a02c43768513099e186c30e885b272207cc16c8d6e8a43127c5994519893e2b2a081c49f1671033e31289ef13d6157c2a68ca9196e17d4244963b2132307407f81030b22163c0118717019e5cd489c44ed883a065c3b486350ade0844c5381f10c32187c29691310c8a175a266c02f16362f6c1d288a68197025c06584cd0ae629a4c5288b1171d133604b862514d262945c7960b0a8a2e6a065c02f01322e7a01ec9eb13de32f45c386250ae6580c860819704221074c538cb7195218740f880eb0e1a121c35f854501ba032c3ea850f05f600f225cc02f097232fcb7b8b3a897300bc04b84b900962c6c65e81810bda29a4654806f0d7e157c9ce8f59196d12e648f802f00f501ce2f580730ffa21f2259cb1b2812316a1ded6f710162b7a1b0c43f1c7902363b2838a805f0d840178097011a247c05ed3e1116a454c429408d877a02f4017808d09660fe43a9894f075a602c23e9885031e1e249b587691f7a1ac4390871914a2604c035867b124e1b349af869e89670ebc1ec848387f6558222fc3ad14a1) (ReplayFast.packedGroup 6 0x12c53484ad074620b2256c875091b0e8455d442b891a042ca8d90d90c4617bc21087bd095a107c900857b0926626c1c2866503fe006c0fe82010ce61c04252861700f20b14c42842b0fa912b62f782d6891b0f54025848d094e20b4534885a894f0e5c1d18abe891b0f5421083e10c4617bc90789712a36065c20c960f273e281430f90f1215e371470581191e0a22143de43d587aa4b9c1ea8f9b0216546c86c86230bde18c42c584210f7a1e2438f84150a5a063c0a6876914164a64b2388970af6129c24684ad220e592436191c71fb24d9c13c80a3029e5b64b50839307ce0b049f582fb229114b6210951b0f7a1c7c8f0804b021643642f7858b14d229c4bb792990a5a592486386cd110e39cc79b8dcb06320abc0868e1087ab012c085951b08421b3c3de81e107aa21b4ad780d71cbd0f56210951b0f7a17bc53887eb102601ac1ea46cf8096465442d84212a361ef4bb78721232a105431185ef241e25c40258a6909de053c8a793eb10ea236c3fa95b2815302a43674887a18e1b347398dcb02263c3243ec7af158d21d69398ac490b71ebc37fcb6901522b1a223c323081a339c4d384470dfe43f2429c40d0b1656c4ba384ef08ea4fe4082451fa5020d9c2cf42178a3e0f741388329042e0bd2301c1cb0c4617bc318858b0646065c20786ff0c0620f63c5972281ff065c1c88065281a008c07f88dc8d47188c2f786310b165404434894f177607340c9860289df188c31895b12e8e13bc23a93fb2d4620f2301c6030ed61a8a41ec1cf09ba482a277c6230bde18c42c597470642248c3b28745213e13ba016c18f005920ee8a191ab16fd20b6911927310be47945ba47fd8d7e157c9f4476387422d02361c62319563e6c318974705b65bfc3b187452d8e1ff232dca311466240451c4187a60e4bba056c4110dfe1e241918769030e033c32d86c300d602b43a681cf2a951bfec42880b04150f563c483230ed2061c32d86ff10160f523fed0fd0ff9209e56384df157502a61d180a902b218149f591c111b64dda056c6230b1618c431080ad07ae0f4c40dc34d069e5d1a409c74d17750f261e4862083df072c0f7480b86b21f523fec789082a23b489383d08fd705c449147e98b164a0416d87450d411f561ad9746829b059c0a6448f9aa2123c87e47b58ae6188c2c584d91aa203d40e684e12e8643f23d8c41d032e4304c53852d03e11eb62f790c1251a4a5a3bac16d0eb3063c20c8a048e730e6433d462b84ea01ac97581cb0be618ac0a689230fc51cde857950f05811c6622b84590ee91c5e280905c88f311e491b4645a4da0ef4b0783930c891c4e311858b0c624304b8c940c8c0742cc842867a820b041487e8d50888f0c8cb18840d03fe111a27bc6fb017e4eaca4f860309ed0cf60a7833c8e2305b4491470b8e6e4c9c465860123d51bfe20d972d310a085236ac3dd15e91b0e10a976c8d67162c8d1469f8f5e31c21cfc06d073e069a322c2eb072918ae0b3816d27a9186630881bb117917f62c593e721dd17ae298806a8bc74c1c85845a588e216922eacda5250116fe8d58c528b671b74381411f920e047a2d8c5f703160eac20c939f2c1e6214083806b2ab116b61ee821683f30eac0fc45ab8eb65f5a10bc0f329e2032410b8a8c8b3b02fc55545998526382a2cbc61903e5163e8cb8a848a4728a4517877b3005048e2a681230e2a148c3f4458d8316162620c838b071e0c9411a98b888bb11745b444a182c6056c5144485890a12822c3c5ab2eb5160e2cc836a8aaf15943ac453b816e33b4b7e452ba35e4c745d944138396104ca3d4275820e2a6a0ccc199213e43f413a4521a2ba165a28cc14b2261144e0a59368899b18942fb91c328d6053c05881b50a261594b2444b98bee56fc0c7876929d210748a344b38dfe55f2215c197083a1da41ca83470721078620e81e0882f18942b2913886870d0c1c843958ed21074adb4385883e48040c8806b1a110b9e3e287b484c7105c0e583d681b3150406c422f857e352c1614229857e5be416142158e4201ac8d941ebabc628fa0eac41f1409067e0ea93c2826b08548984125af7e323cbdf85451939040e6158b22815305641c24071875607aa01ec03d00e204d48f0819f005e02a448f830d02062d2c1d0812510c2220c13141e58a9a1c5427441259092309c5b6886d16b9040e48f830d0452040c1d0881b17f5040e114830d0206218c3f781e510ea049486491e717e61ae43958ddf0e1a425a0f2c30d0452040c4728bfa820710ac61381e507de040a114c30d2ede49d43868721045210b442483a1178108a642e8861156a220cbac8bf283cb21247af842a815317dcab4807b015104d6038819f007a00bc09a891f061a079411489cb139e2dec5e7841903f2601c2ce80dd020e21844318c9b25b61fbc941927f012e29a46464229861a26441148bfb17420e8420c980724460374083886110c6337c96d87ef250649fc04b8a6919a108a618685f7005e1da420d95bf04520e4c1d59223045e0f84430888304c6601c4428f0485af1894276864884c75d645a54229831e225c18685f7228e0e3c5a5822907421b04911885f10c2454c41391c3120e098a0f2c91f061a4b4c5e783a111ca488a09ac5f72ad201ecc5280a9812e2d2c1d083090d8202a426f8b6c8153063c1d586f3248a))) (q (ReplayFast.packedGroup 6 0x842014c15b0a4100060149163005202a4210817f0bee00040d8818f084a0e4c1d081b30a862d2a000c17f0052085c21283a1000245b41f68b42800300a40bf8217084a0e841c9818f0bee1dec3af8001015210345a585df22da490c8a18cf50846053c47a86b9036a1fc445080690b2a116c5a0832310da2e9c51d81af016e049c29c849709862d1a212c0a925ea00f210bc0290f32108420c81eb8c125f6a0bfc029015200f497a9095091a629401480a9007a450c47a87f10ebe1dec2ef8cf525ea45b421183ed07d242543cc8421032e1ef4aff817f211e07ac5158425161507ae1d092eb01ba289456e9283192506c6960845c819f0c4c10b4029809600a205ac5452e5501c644185dc8053127c05a85df000202a401480710bee063c0f584b92ad206c4ab49275019e5dbc5b48b4116d61c3437a853f09a20e84b8244b9947e28ec93a83a10d821f3452040718052127c84a80b5000201c4c528abf09722b048d588f111065d6455d44b990da2aec55e97572eb101c621085ab14564cb45124029893e02d400080290972063c293956900e22e645a78b710742599c1d584cc88bb2a043de86112ae900a624f9095016a28e4c528028836319648d5922911ea053c450911503621654043845c8cb3063c5b18b7707565de49228b748b5728a40f08a2280e355a45cc85f7093e0004b01806b00e223d445096b72efa053c88a92d518d101c68d585bf13aa01c2293c5f7150a2a4c8fc92288973127c05a8001097247840c78a4f16e255a45a783ab17320e84b3384cda48a2e4a25cc49f232a00a221bc55f279d0d0e37b98a113190a7e4369638816b012c05a41ad86860e5205ac1ad093e10dc18680b50bee56fc3b4818f053e000420d88970f5e0f445a08b4316920eac93381c30f0246ac1c78325064e2fac47a8237035e201c06384b30c3613343094437893e06b405a829f000249d418683d116810a7e05481eb8842303cbd083ab097102d684a80b5061a0f4455d40b5a12a0c3405a87af07a22b6a05ac0b509da10740cb8769112e42542ef8421240201ac1e88ad503861e048d58c1f17d60a7c47a80b1072622841ca838b0b2a08dc4d181eb035d0f461d098b283d70c9c22d84b30a2102d684a800108420c340f0892f0f5e453c2ef81eb085a0a7c3ad87610eba217c302877f23aa454c8529181016a1c342ca8797086e1bc432c41ad835a000405484210f7a0f445b887af1732423c5c986bf0a4e2dfc74387cc8a4f042c210886d169e1b3418c88c487a317dc0c58f6f1e7e4b443a941eba5221dc20d6c49f084200a43de8001212a2c143d78b99211e2ca435f81ad16264f6c3e641ad832e425420781cb064606b442f88db244616ac2ee41ada2a646043c986050ef2492436a83d080534254567400181520004972803c800302a401e9285113a23c41cb92410d821afc2ef81631f1a1a0c29383330e2600040f595692c662d22000c3330ea6066c1cb8333084247841f090311d7206b46f9802900021f6c40c89451bb51c4e19980a92f09149e1cb80a9007a488cbe59284893f02a401e43d5ac8e1d62108c7150e7a23240eac88d215a238a0e4d1bd2b61071e35f8b92828f4e1c43840c1831e0752054d51b0842012c0a38393072e0e8405492e70f7a12e45a040a9828e0e8c1c9804b2a36436429c80a907aa17bc31184210f7a21f45608a23038615b486091f3159242fc5638c2b0182108c20d8d34828f012ca8d80a907aa17bc3118421028e4b9c0c783e1038e1ef43b481c9218247cc3d687131aaa357c8638e891f8641547cf902b0e4a61020e4c04b14821f343608a3a838f051c311818f2c8e3e6ca8d84210f7a10743b4889703a9051e02585ef0c46071c0e490c123e608440a391e511b6127c5a386bf0edd08460e485ef23e6188c86081c7009602a45bb972516e907260e3804b01520f5452091e510be10b41848a3a838f546c2f786230b1618c42108197038e1ef43d897b0838f065ca8d90d90bde188c2c5863108421ef4108841d0ed2629c27681c9038e225c2eb85270af6441cc4d83b110f91e362a098e48dd71e3437546cb88761b2a43ec41d19f521d61448aae90b7632c4a445778a8258aa170c2e129451196202857684c71e24131426b875e09aa152c2a508c908961a88224905b04a44b4435386a65a123eac2ad319d1c462f987108dff0084c1746e38bf2621a367c4932db91b0e2af8cf08d5f0eb4c3446a18f12277230bc6931d8d151e2a3937e828f2b140a38ac6815b626c2bd40a9815a02a4973818f232a546c86c86230bde18c42c58421226e318c2b6807b0f5a3a246aa8d5f218e1ef43c487692ede104494c87130d421abc248964900221b8c31083c31f3e37c482a8fc3047e6102056c0a925ce46541ea951b21b214e4210804b147e1ef4bb7870d2f9e28ea054d51b232a185c89b8c63084201ec3de80ad0c4635546af86ff0dea3d7405490be8c2f46541ea804b1446127c51d452d8c6229a4538940c895b51ccc1581131b6d10ae31185ef058e0afc05084a487ab10ac97384212a361ef421583d5009612b430b8a690f5e14b41cb8b688c2f012c08585ef0ed2106cb988393105912b61ea842107c2546c3de842b0c46062cb2383852dfe3cf2215c3d5009610ac256887d074614b63d79223239e2dda256c3d50856) (q (ReplayFast.packedGroup 6 0x3fe07f800116ca2dcc18491aa81ff10640f58419314a00045838a2d00022be48d588f511424a1458d85ef0c46162c40381c3127624fc0cb8631238652e40a78b172e8e0c842ea89230eca1d1485e931101fd0c1e1838311232a0f6c1868acf04531d7c3bd840d04e20f3419783b3000245b41f9914310ae23ac87590ad0f3a56947f0950504510c361d69812860f00041838b651716450c184c8f111065e245a2430780024784ab18b1f1632450c180c8eb215a4e2217ec5e904cf1afc67a4237880e52cc0839508843b17ccae39558842f0eb40c7840301de3e6c37f41e5962646ac47888832f122b8a0d6c6f5162d049e51c87af166102ce05c8bd68003000421087c501660e8c0cd8f2f1e7e563c949411f832e10743b481ac816702cc08f88c1116a4604000842122fe1d22059c0b322c6085c09383a1023e230445a918123562f4a093c00108421efc09381e507563cba059c217023e02cc93c8b4f11ce2d0a10bc21d042e047c1f481e5024e51bc0a783ab06465a9488a4217842e58dc0f2811f118222fc43388b52302049c2168865072606bc0c7924b2dfa1dec08f80b3169e0bf45b0421d842e047c46085cd117d085e43681e483e71c349b541e5800210844e4842103ca0004bdd41e583e6079408f800108421f1494f916324f22f120f9c11f118222fc4338849072e22dc44188b52302587a0f2c00108422b4405981e516e21d8c08f88c1116642b49ae88b523024cd445f88670e5210b20f2c00108422b4408f839707661794932811f233a0e5c46088b7110622d48c085e5016625cc4ba83f70846456a08fc1e522c6047a0f2c0010166047c5a683a103ca4bd45cf41e583ca4b9c09341e5800202cc5a6811f16de1decbce8792823f0794025811e83cb000421089c90002074e0e9830917f9074e00083d117f9047e0598001024e2e8c1d5841b169a499c1d092611e4102ce08f8d31023e1e6409398a5016607cc0e983a103ca00045308bd1060226420f2c4190756621413f98a50002108413a8a9b064649ac03587bf2d4a2984169848d005a02dc180882d1c81074e0f9842100021e64059827f0756074c3df93ec83a710641d59885042209d454d832324d601ac3df96a505a60b749ea848d005a40047eb803b006e0a041418e20816762940f980b30742000453081af10da493c5e840b380021e640f9821708320eacc4298a50c5a10843df90352066361c1f683e31522274c5e8848d060e1dec75a842d200221744318867055e0a6485688cf1c9a3f5c9ae81d3016602e413386d303ca135c30342178756629420c8421153621b493587bf14e60b4cb1c900083e700040f9839707422f0a0f9d8a508321d7c0c5800124a2478c4e989d118a24dbc64f877517a200049b78c9f15220c1c216885f10c2218c8a988830fde276c6479281192e52e40dd81f301ba041c10b421182ca0c94988411f824e000421082110902230417e88bf10ce08dc960811f043a5ca4529411f883e113c46088bf0fe6219c45a915305fa062c4bb83012492152c2ae842d03760e4c0f980dd023e17e45f1423785fa08dcc528a62846f230445f87f310ce22d48a9818b12ee0c049248ad90a96157421681bb07d20e4c0f980dd020e047c2fc8ccc843b107c1d59885089e01ac0c587690b1200242468395046e499c193927504fe1d241f1861f061a477496681f3043a0b4caf28f7a891b05ac3ac405583960152108c1270422120222ec2eb010a237214fd78914c5084620c818b0002108410887490c3e052c0f983ab099a0e52108c211000210843df829f24a6123214fc45d04232a6c06e821104ea629446088b7110622cc44685e5053e29d44928ab310da2a142c796eb123e16e4315931717310a7e10884b910da0a7c43281ae89732a6c06e8275118222dc44188b5230222cc44698b50bca2f145fb97d12dd6152c9e04481824e062c00084210902107c25c83ab072a1d2430f81f3099b0bac1de44b98002144a240c12723c6000465198a515722ff41d08480823f02dc08f81dc894f02dc2ce449f81ae189c7c8448d87564f6222ec00108425eea211d6eb10b21dfc3be87610ede1e5c33f88c287df0dcc364430d8f0e183c8bc85f302de1ce210bca91193a4a0c64b41b18c4e474c31986990eca1fa2093c421084606c4093821700f62af417e8aba86071decb7e41b188ba0c340d888c1117e219c246830307de2004511448d88ba06c400088e708421e643e1830d024e2af49558ae688bb123422e82fd1002289222ec45d024e300a246c45d0002012c566445d88ba230445a88bf22a6219c24682fd06060fa40cb81ed03764924512448d88ba0004210812715ea1914513445d8002108404c8b3c83630c34000812715e628dc56680b7060206f41f792ba824f085c09388e70ebe5e3c56a8423042e1794093886d081a06c2212c7151281108e093830d8ebe085c473978f232a2b5210bc001042e0c34c068acc861b085c000812723d21f7c58842178002049c3cc84210f8628dc18689911622085c9558acc842f00040938a37061a26448ca8b108363000421087990f7e3d341f784a724c9049e0938001009606c45669253158106c600084210132049c00081b0842300047a941278096049a0d8cb1324a62cf2093c127253e05fe8ca8ace824f0004bc540a98d7e) (ReplayFast.packedGroup 6 0x3fe20f8127004a05d46228af31816123cc0580ff185d123e1d68c0b037a29cca6f802f2286144c47a8627100e52e461b4175883e049c012848f005e05d49728520891f107c093802502ea123c1d6848f09de1486628892118f513be27785213016495c0a7913f17a2135c6474521837a2484548877b0f26144c47a8627100e52e464b44ef99465f9c4d2448f967a24845884175883e049c247817489730eb418b8272891f0f6c1d6852082eb107c0938025167a2c0c1ed81bd22da0fa48a188f504e2201ca7e83cd03ae0cbc0a781750eee2b8220fc12700a7000462e80011982014c8a141998d822b5a093c025091e049c0cc80252be6053c0de918e84e70f6caee4199891e09cc572877b0ebe066401787530f26177c4758cf522d642b457b935d07b60c443969008833306f431185ef0016248457b8401062209c41ed83cd03320cbca8083532a0a10aa139c48f037a09cc495892d0ef645b43c983f111ea2b9c40388a1250a00bc2f7800b144e52e40eb8aed029e4a04491885284e709cc20f84818a4a00ba20fc6230bde002c8b683e907e228ac1ed8311074709c41e6832f2a020d4ca8282be84e706f4a6f802f124209cc3af914311ea23c440388832972075c585814f25022c244ed8ad484e706f4a6f802f07b60fe40de8623228623d41388807079a075c19786d68333188c2f7920f12e2162c31886a3228623d440381d7029e0c8494089230e861d0419784ef03321202093c025091e049c5828c0d0bee06f4af98429029e00e40eb983510062274b5b8273005d0c36ab4800b301631c4017977918d1049e012848f024e0c341d1841f14ea55a461c84df035d107e01781630bee0eb4af98429007205e40a4841f097255a4c058527a4523244bbc8c98897348a4549441f87b60fe493184428747002c53a83ad2be6053c4d28a93083e12e2186c025037a0e842fb830d00f21ebc61c8a71187e0e8c0d7430d8b1609ce1868272824f123c57a81271472002c017875302ee20a4a01922907b62c4a093c10b2be200bc2f781270a4e2c4c8d585d5134a23d44788b29029e21ec44187fc8a4f17bc4aa895707b60fe43518a710216077c59b80e30a9a149c940856f0da220c40848e828a4f5f54594448f8002123c57c8001037a01ec53c8527111e315a293cc5f00f629e42fb87bd2a5a16ec62c448f891e1ef4a8d803d0a4b058c9214513a2da0fa48a1822911ea053c8d044d78bd21dda247c001163e1ef42fb800100f62a7c3d78cb52a5a423c65d8cad07462f7a240c48f0bad11cec19875488cf066c23344538a7e114a1f6c4d9310507aebfb8c80804b00941f681eb09022dbc63d8c0b0a2662943af8393231200bc239919518a2070c2018197178626c44d9819b150601b497d814f0c12371426b8a0488e70e4c1ed843d18a2070cc5284030c122f0c4d889b303362a0c03686cf25f63744633814f08e623a2289cc0b0a2614863dd94188a27302c1ed8c51314a066cb388ce51786070c20189b113662a0c03692fb029e065c3048a051b86135e2398090899b02c45ca44b987f259fa246c4411e7d12061ea802488cf00bc0bb842d82b63aea211c5690912161c2338e60883f29d41ed8a9283d707ac1ea8b71083e4d8c017441f8ebe1dec2f685ef001628fc20f87af16d211ac940814f27d633d447e86b9271244445b5441f801628fc2f78b670f5e032c5b48a7116d50fde3118869080e06420f5d1a9037607ac8d7802e83d7100c30491950bde07ac619807887db009400083ed18ba4d8466043edae2214ac01e43d582b24fac46d87f526f10f461cd8b4c87474314bd343a1a9be00ba1cbc6bf0bd2157c3af85251122121c05492db0226128a1cac00118be4a1485288db06135e245ef41bf800227e44fd8120804b000401280f1037e2674579899b16be0c1e1fe83e50d5d06fe01281bf00f2124c1838b610ebe17a43bd98df19e90c1e00080f1043b478410b41bf95ea2b9403c80ff8bd21ddc0d7402581fe00940df821d159a2dbc5be91ab11ea0eb44509285005e495c6d28b7c845317cc0c782db23a21d943a2838a843b101c0cb8229075a271ca6498850c22041c10e806b005e5564c0085d9060e1deca278bc318ce1d7c362430799464ca463d42299622079658191ab11e2220cbc48ae0837f000462e8c852356014e478888300a5048620c818b0c120f52029d78917b9009607f802506220f6c02982291745014e07f802507b60c441fe8229167900960008c5d163a33040008b892ac632e497580dd314a2a740e589f713e227cc4fa83b322da57c48a183f3197a23ac47a88590c56053444688070fe232cc3f180b929721504ba68025024206fc0e080530f9103fe18380ff03ca0c242fb95f30852053c01c983504e600bc160d081107509ceaf985f7085200e420083ad2d4e6214188818f0c62188c0058f9b21b2059cb748235004656341398a69096e574cb4f96a124aa028c160430995822b3c3af8abf235623d44509285005e002c51188f11106201c0e194b9158e175456289db1575079610b960f020e07940f5802f02ee1d4c3bd94d120e22bfa0f5d60f020e01ac20081910c12085c0cb83110bde483c4348a0527f6438c857950f03d651dc15e81a5058e0b742598765072107ae871838b2dd21d9416e95050e6d079610b81e51609)))) (q (q (ReplayFast.packedGroup 6 0x20604980ef00a6049c0c480ed0f7600bc3a983ad3022210c19681790102085c21440ed87f20eb4c42818f27fe03b447d41c1b0162e442f48777169906260778093024e47a456681bd0ef600940c493ab165d06268a188eb215a4d74386973727122cd2093c18900a603bc0498025024e07043bd81bd10a22a0c555949f0d0e23d40178807075a243492b41c181de049c01284a704fe035c0c4805303ba07045b741dd831e0eb413f83fd08060f940c881f130625ba20e0c3ad04fe2e5c37d83d1038105fe0a7817e8383392c30b8e48824f062402980ef012600940938a83228623d447888a1108e4a1401783ad24ae053c530820707360d02093c0250312024c3bd860b00a603bc012827f024e2dbc4d989b1060d049e012805301de024c24083ad016e17cc9ff9257029e07041d6916d07d20a9cc42812716f907061d69257029e02dc00083b322da450c47588f511e642b4403883726ba076c0e083f310ae43ac37b83050e1e09bc14a41bf8ed626120c4c0ef03122cbc58180530126009451b877b293e23d4444890f166a228447590ad016e4d74942870d005e527c47a88070df613dc9d581dd08b613240a785390a9e4fbc2f8860d0b4106260778a370126009405b80ef1606014c8a188f511424a14017914311ea201c3bd875f03ba053c94082fd164d014e02980ef812600940c480ef037e06f43bd96fd11ea201c90395f2837f06f40df877b043a4eac57e421d8ebe1dec312821d005e177c4288cf514524304b5e421d837a002c5f58a28837f08740df802f02ee1d4c18641bf843a09fc311800b01ae546c38386f701fe06fc51896152a0e28ca10ec1bd0742002c5348851037f28bc082c75f0ef60bf2077c105037e03bc198827f0e0e521c0178753043a2da405f97791cc62d9cc0580d6866306fc240429f88fa3972077c1bf0bee1894ab48a6914e2192429c8481053e01ac07741bf8c46546c13f8187001606fc06b8707066243643bd86f72dfa23ac85680ff0ebe0bf49ba8a450ad2292207fc0b7060a03fa198c27f03160ff4b2383e51c46549421c8100853f0a7c51f41bf8016436429c8a690bee29c43bd96fd11d642b40df829f26ea292214fc77b2dfa23cc46787e12c8a1c5435f8b8c820b041401781770ea60a7c186877b0ebe177c67a86c115a50c3613f870702c61bdc75f42db91765df214fc02f14d20a7c57d82678ef61d7c2ef8266853f00bc534875302ee058c7618eb9087e3aa4182852323e6085e2ec944e820b002c13f810501ae6334a8d8707053e085ca4380fe853f436429c827f01ae061c17d83051c46288c32d956307c9085e005810504fe1c1cc6680d7104e09fc0c3818d2a4a38ec2018197059a07c20eac3351c6d06368ca83e4820b002c2f78105228629a453888eb145e07545194105816e09fc0c385ef0016188c0828a6914e2192c1fb93fb2d464ff488f8723103e10fc7059349215e42d2082c0b70bde25c4311920f0b161dec978853b11fa053c60f93750642248c5608ac90f1604120c4c18900490616000818483135c4413f83e705c5061605b80bf152d05d67d18e57050e3f7a049c025012605d40c240c5818a23ec0c4818d09c1061663d8025128a23c4441978917f905d60c2821702ea0c341a18a8482eb05d42fb81bd0016436429c829f150a263434f8beb0ffe29c4300961d18e90a7e0058343128a23c4441829e84cb10fcab68e06842f2c140c2817500160d0c51c4185800201ec1a18a9e812700940498c7b160a2dc40008c5f07fa314c13f83e503160c3454280b7030a00bc3a992291cb2053c4358d52830b000462f89b7031626d431188ee81270094049800119822e8c59e83fd1946070c0c58a21143e06140178163250a100c1d69801024e228c0f881912dd219a4b528cd31096202416e831b0662438c19f81db0cc20a1c35f86c71fd106160128093167a00046608ba31442287c2f98127831647f2049c12701260614017826502c6085c160426582c648a45894185824e024c0c2827f07ca188c00585ef0c6206fc5bf8a4f235602dc37b8305054e23cc0a7883705b65d1c14a86610cde1d0ca4982650e06127ca9241bf9f3603ba0c2c093001617bc311812704fe2c4c51c80b707ca46ac15388f3029e20dc37b83052e8e194414b96a30e8a0ce488f901c82ff1324a8e4175805e058cb5b889d11e22512093c09302fe0ff44a288f111065e245a740ff86c23952049c001163e00045c581bf072a00f2012c02501fe024c0939361037a302c00080f10ebe46bc017800b14ca3e840d74127a8123032049c127004a03fc1d181750126234462883db037a1dec1888271030a203447e933724724d72049c1bd0126123c89f81d7100617b48f692a7074a2eda247c181037a056c017800b124229dc8a188eb11ea435c8568807266e507c9ae94b901ba313438685331895024e0de848f03ae024c3ff83e921ae42b499b80dd062209c4bba82f4891f0f6c0a7815b005e188cba383210e8a450c47590d72e12530220fd141266d0e8e093802501fe05d463d8181033606f48d7802f0c4617bc0058a85091e0e8c629981d21ae507c20f8c7487470c441fc83a2891f002c54281bd07b6314cc0e90d7283e31d40058a85083f17bc538869e82eb0f5407f4127804a03fc02981bd000250248d7971118b5) (q (ReplayFast.packedGroup 6 0xac415582af053219143198f291b863b347048ef300da21d21b1c0f1071234320ccc19906320f741c68b0683331f341c68198861b000416087bd061a14ac01e836307ba18ac322ca871b861ebc0378c7f14d231f2315c001058218ac319c8a714ad18ae7818dc30232307a1b1c5ef0c6203c41f183890dee1e24b4d8ffd093e0d8c4bc430d80020c341ee838d0c0f2c1c0cc87cc871b06e41b38f2c861b03c4186803d21b233e43228a2c861b03c437b85df0f2e23d447888a111065adc2ca876f029e116c35c86bf037228b458a8645098d0b0621983d907be10fc3dc838d001600bc97a8d230c2e181c0ad97df26160b04198830d13aa03ac05f85eb1931181e2ef8b1315ea5c5c3e688f50d721afc4508b290b2a15d4bcb438d8f7210f421f83df07b218ac30343898e0e0e341b383888c5718ac295802f0bde188c3198a9314ea1e0437b96fd11e25ea45538a69264a1c1c06b8e488c571d7c8c4862b005d19460c88d088c672ba46e1811902263824a078e6a8c5743643af85ed0c6618ac37b94e48c5701e453397a911a223fc4488a3d26ba18ac53746338c8a436a303c3df0c0e185c57a8d111471185e2fb84288c0f0f7c1ec86070c16185c97a802f0c4618cc513830311d623c485697a9271228bcb0a8a328c67436431986458dee0c1405b8ffd1c72141438346338ef601e4bd4839711fe2bbc9ae862b8e1a08da30bca23157a1bdc18280b725ea3ff471c802f2ada4362305c1bd0ef624845158beb15cd181e0dc814f02de490c01745eb8ae660a22f1cb170f5e28b22e6c6f701fd16e635f970a8b5715bcbe3438b8ed2047c0cb841d314e1e9c2d5936d064e0d6c1c545ab883a065c1759083018d16762fb86f28b330d64acd458f96125de4587437f81ba15349db437d86fe0df22c4c77b0ebe4bccb754587829e4a5a16dcb1316522bd459d82db2cc515763ad91608a9f1fec54a454b816e14ce0ad83308a5b17dc6a98359278914962ef827c8a4706042f3933085671414159452184fe199a1c0c38131b1144e00089f289ef115c22c85ea89df0044a2b4019803235b226bcf9f1ca60a1c7ed44bfb1a2382a253c2931cb511f623e8dc4891f001c00880d089030284150945488fb382c0868e6c86e709fc06842cb8afe4c542c04115859e0b2c848811485133f4481682891f29045696687b280c7189c1b9405f8212017c0314019803233ba02fc05f021103a6027811501d1119e13f8db4885b09fc11143f7897e0fda02dc05b0859117e3488824856704cc15980d6885b00dc0989596855b1a5c156959e87ef1a9c86843f38d2a4ea21e8c5e925650f3eb4e83a902950e8e37a8b8287431bdc37a8c36820302dc05f95271242291a056c36506c6517a053c0a70dca040411b80ac872b17dc1ca8a7100d50e261c495d2872b17dc8a38a712c010e36ad883898a0243621b0c6610cde1c0a1a0c6e70f1d09f63af877b19e9029e053827c867f0e945a240a9860a02a2198d6b71146227440488f103b618143c9430da452306a183c14f15ea306c0b7922900790a9e296838c843f17dc10f426fab6217bc3119520843f062c0d942078002307c5b941dd8002290c05c8b82831b05ccc0796b882bb1bdc79c41279e0a382c1468ece81df3ce42cc8ece81db391c7ca82932059014e13f8318804b06340ee805301da024c2338025024e002c63d831501de05742244127833609fc1038a83016e396c06b821f024e4a0210fca830336319c0378df5006e4d34068420784fe42ec0c38fa7043e1b449b88e5b05260a1c103905d1fc6574c36f911e843f09fc0c38fa7217656c41038e5b1a9a035a103c0b7017e0a4c38b8a7c83bb0634076809300a6066c0008c5d2a3605dc2168c5a831b0f54029415d8002101c62e40ed804a014c04987bb03361ef4076800b02b903b63de819b01da05760bb94d7005d03b613f819b0f7a03b43689371030e17bc311827f1d9e382c14998d11e721b7c0acd3e70e0503b613f81870bde188c31897470ca25a8c3a18745223e3e4471183892a49024e0298025012609fc1f38753005e056c0cd81771d31024e07680250126014ca8d8c7b01de09fc0c640ed804a09fc1f291950126014c0768c7b01df2dbc3bd81bd275631bc0c081bd033617b43af80ef029e075c40191ed2ce24a9a077d2812cd103b613f83e7087e0f9431886230bde002c0c390d9043e127cab683c7115d024e049805302b2066c076843d01de546c55140ef804a09fc1f2809301da465421e805302b23a6cc658edb040e2d345fe81bd01dd03b6012827f07ca4654029809301da4d840ee40ed81da00bc0cd81770ea60572076c39d01d9087e2c5827f1c0a22ac1e2821da7ce16ca10bc0bf1c910776a048ba2824f1b449b840efb0464812076c27f07ca188c2f79477030e162c318827f15d23b34140828f051a3bcc7948e09078e0f148848706812744340124081851a0f3a029c08101de049c0298b033016319c2f480930ebe1dec3628bc28103049c02980ed0102117a0e0d5f5043e01140dc41898442178c10f4081804a09fc04083e481db020409380ef01262c44c5289211599020602980ef07f202040c483ad12090206029812723d203bc049802504fe06241d681c1037a03b4493808081db1204c0583ad24ae053c07698232a3903b666384d717dd) (ReplayFast.packedGroup 6 0x16143c99687287623d2054ca2d163e2c5458c97c301510a563bd839683331afc1b14043b1ba00f2020c041052a010c0cc8001314a01ec19f4043852a629402082950332000402142998a8a121cb06870a83db00f42c2977309ce4fca021c393071a010a0a0c4df1689040e03d8b44808701ec5614041808218e43dc802507be0f6414a800b005e10fc21981991a46010c383815b0206490c29341038336124c2ba807902821bdc8ec9694808718e401283930c15010614a87b9087e10cc0cc839300820a64b01800b005e161431c802507be0f6426285df00860b6c8d4827d165606ec35f81030b1d010e2fa85752182050409f8611267a07b40219124898b0a6469191f30bd629a407589550c12250a020c6390f7200941ef819907260a54219843f07b2185c383800b005e167431584930bea15d403c8141027e4cf40208043098a174c2e88ba7071e0d3c16e8f7e8c570b6c1338ac512422c2216dc2db1661185e3dc8d230c720094305c57323e6050409f85c50b866214b52838f064a018427046098bb221da1dad30b00790a560cc8295076a1ef41c9887c8a5b0e7453c43b5876a0a540cc89a307260e321dac295076a066400083a50f7a295c295803d0c1214b45a246098c4617bc31883dd0f1203c47c8838911bd14b63d78bc7030206f42f7981d21ae507c5eb8a7117b110a60de8b72876b0a540cc80010f7a0e4c1da8ac3145a1ebc58b8a69162a1afc2af842901e20f74583876908a6162c2f7881b303a29c415390d7111a2c640be8c0088a71e042af85e90d7e06f401e8793183e33d447588f10b7a435cb1a93ce88532634bcd9644876b33e40dc803d029e5adc451889d101223c499042958f720a5429f42998bee4f1214ac199052a0e94214843f08660e4c0cb91a90c1207c430f83df0c6214ac01785ef10360e247c8838705ba20bc0d7429587be0f64214852d0f7210fc219845315ea28e44ab8b1312aa1bdc18280b70f021e544798837052a194414c85ef0c460e2485780fe85330c1437b83df05320d3cb578ff3076a4032229c3df07b210a429687b9087e10cc22985ef0c4643641c4860b144e242c48486510fd642bca8780a7814e1a3a305c60b05fb1dec3af82fd00f1114e3bd83df005e1e4c2ef88eb11e618ac13e916d215a20dc37b86b90d7e1b049ae93890e5a114c51791831465114e1ef83d9016e0a6414a834f2d5e3fcc1da8ad488531ee429f845307be0e241ec84290f7210fc21983b90331182e37b94ea8773182c1d286170772293c5bf8bed16c10ee653187af0cb20ee460d4659837a17bc3c0981d17d6435c61c933714e258b230bc5ef0c2e28ec32c8b530dee0c1404d46598ef6070c5f581ae8c2f234452a81bd0ef61ebc5f585bb182629c460a460ba1b214e43058af5077228e2305c6230bde1dec3058a23157a02dc3f086f7060a38f438690af01a24fdc05082f48853114c2f7842888a71ee4229853f8c720092229c02f0f7210fc0cc83d907be196c30b85df0e0e0e4c32c862b0dee53ac3cb88f511425adc2ca814f08b65a6cba28a31319a28e45158a3308a614fc264465b87be00bc3dc819914d2185c32cd4d3072618ac37b879711ea2284b5b814f0cb20674b4d96af1b9d196637b879711ea201c32c86bf04fa2b3c4c68a388cb328bc5948851158918ae03c86bf04fa14ac57a45879b823c3412c8ec886c71bdc4c59644843b162c10e4199800206641b186390126161c31583e10cb219120cfc3d516c9057e58b84df15ad054e0de86bf0a8a1dbcbd488d911b6200c47893eb03b21e4c0af8153033d1966311858b0c6201ec89b8c6303de2e04b928b828c570f8431c80932ad2303c03d8b65170658cc47a88f11142220c942876f007a1afc6318b808b0f06641b1862b0b0e0ec2322c03d0a5657c457c458783320d8c31c809307c2000432285868b57137c52b4587981e290c0de8a790bee57c401e85870b5519160cc8639012600041b183e1181e17dc3d786451706161c0de87af27d6075c40688db10061dbc9bb97a90d72507c6529183195d19162fb8a6914e219142c393ea8c8b203446d876f26ee1afc5c08ca7037a507a319c76f11b2236c9e192f08c5706641b18001071a18ac53c83d5145918ae3d78dc30c560f5458b8f2d14d22c549fe92308c57315c57c8a6900de31522d5d3eb03ae236c404876f11ee1afcb198a950b562a5a303d78914ad16ae90c85aa871b17dc9f8436383320c3631c87b900490b065c087fb1689085e3fd8bde83330b0400087bd0332085c1ad83592e8e00f41559747007a01ec1b1830d07ba53bc0784363aad20c341ee813b01e22b0c37b82afab762eca155d30b0555085e157803d0c4617bc2c5819905821ef4000863100f644dc1b1838d0f120f740f78d3701e20e245c183a3042d0e360cc913718c60b040008c7d2e4a31fa1b1c199055e00f463182c100025dfc3e642af83320b043de800100f60abc1b191f3061a17149254363855e01ec2ce830d07ba03c438386f720820d9cb4d8319b14a2b0a186d8a516e50ac663f977918f90abe98592290f9a053c36081b915ad0aae1d983ab0c0d0666160800103320d6c1ac9747007a14ac15582af06310aae1ad82ab01e20abe1ee859d0c0d0aae14c859d14590a661828f1283330004160830d033214ac01e836307ba))) (q (ReplayFast.packedGroup 6 0x3c2094c0152a35030665a934b18fd016602c805d2179029e41e8446808717dc1538792802b000400a40418ae6144200ac0a70086030400a83e1232a067c8ca8ac2802b029c3de80430c620054094814102760f7407886f7055e00f42c5862303de1bdc0538041170602fcc5086230bde318c86c928d0a7205fa09dc0a7002a010c0948141314a2dcc5c194bb11e2220c9518b448253005405387bd0086224c0a0814707ba1e2409d80f112c21bdc157803d0a3e1ed40948b850d7e0a620a3c015314a029c0a0862500862dcc985803d0bde147c1604141802a029c02180c10631005605387bd00860304318801507ba03c437b81410e0e061406b8cf30bc60abc01e862303de290c90e8b828283029c00a83dd01e21bdc3de80c100820504157803d07120d920a0c0a7002a1ef402180c103c22b0a00ac0a70f7a03040208631002a178c295803d0bde188c16b4015814e0f8c3de8043018201043128141028e14ac01e85ef21e2147c9c5808b002a005c02c805d217a1eac0ca41478f7a2dcc0e883b48283029c3de893f12760e2c5614043800203040538041037a09bc0a083e707c209fc0a985ed0086060403d806921b207740a39465096e5cf20a9caf902be1914118810b15f224ec49c893d127e052c27187b51632268c0a98b1525022b5c0a7978927d6236a118ca2d0f5e2c5c0eeca69270e08c20a0c0a700f6029c0a083dd01e209bc3c481bd01820104034863106b606040ee803d0bde188c1c48f91067e0d9631185ef21e229a4409808b00b2017485e87a90dd654e21adc34314590506053807b04de029c0608041028201a40de818103ba00f431185ef0c620b5e3b486b283a3188c2f790f10b1629a440984ef0116004c02c805d03a2225485e84db2a7105063188a2d160e1ebc58b862514d21da458a814108a507762f0926902b637820a0c58b0bde4d02060c00103ba030405383e12ad218e40128c0f00f62d940a08b8283bb0304053804107c20b5c3de8c0f03ba00f42fb858b21b2282c1ad41dd83ba2a5c53c85a92c650d6e2fb858b21b215ec257929883bb177c1ad8b6503ba058c198435b8f5e5e4c62b42d78182029c3de83e1008218942fb806914e229a4324853905ae29e454c8101090e17a435f84a32186238430342d78c4a17dc0348c0f14e229a4324853905ae162c38f964925310b5e01e85df05ae2d945c28b81250a1afc377889e85af00f42ef81bd2f26457c62c8c55029e038c35f863331c60e4c0be81b285631844535426f814e1ef2060c0a700821ef4137800100f60d94ab480870556303c060803c855713145c1426f814e1ef493a800104dd0a9e47a88a10ca909be05387bd00820a9c16b80c1007a188c909835b04dd030615582b1137626f404280c085af029c3de85f705ad0aae914814f043e0e4c15542a7814e1ef402082a7040e00f40b795b1138a21c2103c36703ba081a1b3c5df0bee4d3a153c5f7014e1ef41d5818f222a1da41a683671a820a9a1b2d569010e188c69d826e867f1bdc0c28e128577143415d850e860f00045c3427d80022a1a11bc001148504a60008b808203000454a40a78f7218e4049810107be0f64053800b005e1ee421980410252071e2c2800b0b3a1bdc3cb88f51142071c5d98b1316620b6c0e18c2b21824efc59b41c7810e611c2934129a3e629a42e084452ad215cc31285df00d2071c37b879711ea23c44508bb316262ca456793cf067e1514094847a838f2bd49858c1a82030f7c21980a707b20404383800b005e10fc3bd85df04fa1e4c35c88eb215a1f449ae4101801600bcab491f314d211142ec936304fa45b435f96e7217d029e3dc86390126029c1ef83d90f72040438380d7038e1bdc9928e12838f306c53a846d1871040605383df07b21ee421e843f086601040348a6902020242082c55f279e23c2080ca690c4a17dc1ca8a710c9214e408086f70f2e23d4479880710f6233c0828ab3209a2a9a082c98d038e5912080c19b00f229d41838b61187e17a435f956502fa638a07fc26f005e02b6c239242814f04141ef850301ae1c1c1ec843f08661dec2ae86f7060603fc47590ad02024d749ba870d046e4d8c017862321b202b40534237846e28ca080c55d020a0f7c28180d70e0e0f641b287b9087e10cc08083b88abb04141ef860b00810ee61dc802e820b0f7c28183d9087a10fc137802f01ae1c1c0828079248604040a7821e84df17dc311816f073209ba080c30311d642b49ae86f70bbe09f4080872d1c79140e0208a69012218942fb86490a7229c421f843d0f7210cc1ca8a6907be0f643bd852d228600bc47588f102de0e2485695b126ea116c281955100f21734550452d8ef6177c3c9827d11d61afc8569375171a597c64543658f7218e41b28092846329a431285ef12465d1cad8832114e2022c9fd95e70e8208c21b2c7b9087a10fc02083df0c121c1c06b852d06ca00bc31180ad0aba30e48ba8a748a5b0f7c30480d70e0e14b421e843f00824bd40178623015a1574305cf7100f11826020852d14d202421b2c0d70e0e18241b295a1207518262ae859d80f25de461c452d8f7218e4049852d0b1f4b9c017455d8dee5b32296c4330bee44540c7814f0aba16620f5cc8718fe07ac5258c80898b2e04bbc8b86871b1c84b97852e86c714b4516433f8f02) (q (ReplayFast.packedGroup 6 0x2ee44192db0d85010e01483d9002a02ec0218801002a0f645f68b1081771bdc06580bb002a1bdc1ec8a91055e00bc28f80152e2e23c44418aa511ea44ac5aa8a60822b026c0f18f0c819b067490492e8819756a443c40bb81760c1421e8ae9016e10fc37b809b04ca3c2c2af8561002a14cc1d2802f0a3e2f9a060c0a1022902ee05b86f7017615847b48e190a0a3d6a05dc6f7016e0f7c00a852b1ed2386401786672046141428f8f5b0abe3dbc500874d2835010e51b8043145501c6bf9887880530f7c1ec801501ae1c1c014843f00e229b461b856101760304900857c81834ee478540bb94da2bb45ac81811c4a06ba038c6f711a62a2c5558043aef65c5a014c0150e0e1f0461b92531825005605d8043085e032c05d83df07b20304038801500860334383800b005e477cb618028819b0ebc4f340cb81760054021837101760f7c1ec80c1001600bc00a94c70086477c03881410e0e2c8457686bf0dee41bc9a890728183010c05d801530c60054a8d8043017610bc05d802f07b20f7c065801500e2010c05d91df01ae1c1c01480bf0181032e05d83df07b200bc038804323be005406581351066056c06683e901ba536c08f413596162bb4c668c1e823f02ec021969d0c1e01c400a94750af61932065c52b158d02ee08f8015017604ea039c3a500e502ee05d807b0196177c05d86f50f5e1e5c47588f5100e22842ca8585037a00041df81d901e2139c1ee93f304f9032e06580bb03be0004038807b152e0d0c07883dd040d032e2c980bb037a0004038814731ba06b43cb88eb11ea201c45083bf03b203c40f683dd160d02ee00a813b000201c400a8593019604d40a980bb0555054e0388001026a2b0c00083a3055d04d600a8134819701c4065823700021ebc5c1402980f25df444e88f123562d4c0148ae6828f06f400091af162d05065d9815b31ba228ca2e8b76826b04d4021411f823e0f82094c7212e25048e1d5818f02d602140da40cb8196010a08fc015253e010a014c1bd0051036e1f88a2a819b06f420f40c18dee399205dc57530b9010e31c802500e2005405d804301820f641ef918b001600bca638639004a3264985922905b6053c1d781c70371030602180bb000201c400a8e7f025232fca6397791959010e05d80150086002c01792f5072662448b64043817601c400a8043002a04ea021c77b0c720094921879302b623d4450804300022c5cbbe94c7162902ee31c8025017601c406083d907be03345498a7503ea2ab2066c0bb002a03fc00a8071017618e401280c107b2036c1ef877b24861e4c0a7815b11ea201caf98a2b019a289a06dc0db01ff546c48f40db951603fc9858a308183000405d8071002a2a7c54b875f0182247c85d950722862a644788569110604042f492c4818300043bd8919122e1614921879325ea45b40ad88eb11ea0e4c1f48a2d215a22848a3935d2efa08dc3868a95037a510c9ef8a9881770054a8d8639012601c4085801501b603041ef80d7075e00bc08f80b9017601e4249829e823f042c06b80ff038a30e207fc3af01fd036e08f80b900e2042c0608639004a0f7c06d40bb80e2005405d411f80e2025c08f852b1661047e03880970182047c3af80710c7200941ec852b22d62c2a08fc071012e03040388639004a0f6408f8ac726162dda08fc07102160f7c06b801525ea490c1c9916d02b60fa4576949d0896633473382d326a9030600080c100e21ebc65a40c18a7e030400a811f2176188c2fb807102de56c41cc847f0bee00b208fc07101820004091811f0f5e31fc04b87830085048e31c8092823f0004038810b07ba03c40c280db802a545205dc0bb0df6399c732969901b5030600080c100e2048a060c7af023e0f84000810b00e2005463f852b007a17bc311981d1016206c85680c107d22f5c1c383a500da08d48bb8dee823f0004038811f02471ebc58b411f8c72024c038810b07ba035c00080f1002a048c37d811e824701c408580d701e200542958185007a202c6968e4c823f1c1cb9c40718c4a0054aba8015297a01c2054c41b08f101c60388625002a3402038c123023e01c4054842f0246047c03883d914561e041ef8a27015228cc00a908f145e121c2f497c30d7e1bdc67a870b0eb652b2054c015015228e400a908f04ce28ba091c12900e2048c21780710246477c08f8015211e0f641ef8f6f02824d44a618aea828302dc60f83431581048e31c809300e200bc08f801507b20f7c0a0812315922cdc4288aee8247005484781230a5a2b3a091c0e302450506312908f0c965f0c2e2840702822c8c59b819915dd05060f880dd0247048c35f8f6326a23dba091cb29024601e208fc0152a3601c4295802e8153546c01740718002005484780a900e2546c01e852b145a2c545838453158501c605483e100e2032e00a934320fe0bac08f40a980e2005494f40718c4a005468080010c4a00548478071163e32b4295803d0bde085a038c0a9000220843128015211e1d7c038803d0282032c58a83971631050613e81411531032e2f7814701961fec5ec414798fa329c0a0d36509a901c63c9852b11e201c458a40a980d6000400a908f0c7202a454f8b1f195a32ec29586bf004a00f42a388130c062e2a054c001002a423c31c80a90277546c01e40a9a48600940ad83dd0152) (ReplayFast.packedGroup 6 0xf7c1ec813b0ef6060c01480150f7606641d781a718322df418188eb11ea42b440386e1131a0fa4c478a90834f0f7c00a81a712422d7a0d3c1c3075e1dec18188eb109e42b40d383f10f3e0edc3ad831b031e46320d3c58f002a14943608b4c83330f7c1ec813b0ef6060c00a819918322df418181bd27562fac4758c97152242b49ae93890e1a5cdc64e4199802a00a43dd83df0276060c0cc8af311a22d7a0ccc30311d6571418188f5100e23ac85686f726ba4e2440a870d173a293407d9737216e1c1cb45413b833204ec0c180010ef61d7c00a89f713e604845ee8cbd0d8249f20d1c015000203c41ee8c84833304ec0c58029002a0ebc3dd84072992271c225810705a601acc42986b071d05c670188ea827700540c1813b000205c48ca8c8482e300540c1813b00022c744fb89f307660f8c9b18cbd032e10649cf98a50c22187454e971b0f5e2814659817108ee53dc15d413b87be0f6431b877b0306005409d8b1118321bdc0cc8a91060a14ec3d78beb0136053c0ad8c97037600bc313858b2d0616ca0ccc01507b20f7c60c830311d642b498f9389193904ee1ef83d9030600540cc8af30ebe4d8c01798a514e604ec61b851f185e50742d74199830662943bd80150606070c47588f511e22fac9d590ad2256220c51b8aab27124d74558870d2c7629845aa8aa4832b100c1d5826b1a0d060e69880010052494c0c1819503320f644ea89d718362004549826b25ce2fa45bf819f837a05020ccc1832d1e03c20cac18303320f6458981951835066658f80f1032b586443c418387be0f74643417f831648420afc3a524e1050637b80a90f2e45c40c140f98406080413189ba81531bdc05f8555271900a60548029002a0262054c001028203e401480f1015201ec1ee925316e505060548029002a01ec5c440a98052005405497630e9102a600a8029171202a401480150756106c8a2834f2f2102a60148015163a00a400a80f901e20f74642930b197a06f401480150e92186c3078a9d01f203c44fb89f30f8a04a4054888f0e9a32ccc3d8475057504d637d98a1077d04960b78042820b00540008b8906862a7207cc02904fe0f8c075c01515a100a601480eb020a03e208fc14f02de48a40174105875e0f7c232980b06e20d3c1a5843f035e1b34a0b95731f5e093c80840f987be0ebc1ec84050ed2063c2cc80f9118222dc9298a6725ce44540dc802f0bf201a421b8c1081f3063c3b484050b320ebc1ef83d9002a29cc60c8781002a4b9c88a81b9188217e40348793020a30ba075c13500520ebc1ec8015028209ac08f817f032a102c0c581f11eda484407c802f00d60494075815f2625065609a81410052047c1ec86f7002a09ac0bf980b16ea343cad6417f96fa274c4e8951882bf053c10196fa828304d4014811f2d1e05020a9cf17118105061d783d9002a2df454889d313a2102c481818b03e21bdc182861f2ab2170c2fc87970f6e323c479870d0b7104d60de80290282047c0a988c1116a454c8c081d908ca0dc418d843f0269054e1ec80150052602c2328c8f069e051e35f86cd1ec10506b4783d9002a047c1a18a90823f00a4232834b069a0d3c1ef8371222a10fc2fc86cd1e263b6460f95a31ec1045677f843f1de101ce21f8f6e8053045401483df002a2bcc1ec811e805300a408a807307be00540a083df07b2494cc528b52828362945af4073822a00a40c081bd07be0c5403985e710f24cc445a88b701ba454c8f681d9016204dc034941d034d01ce0c081bd0a5600bc0a0843d07be00540a397e30a3e30f46178073035d051e00a870707425074794414187b200541ef8c19133610240a08147187a005438383a1186e36c46154115822a00a41ec8153087e057c0bf85e5032a62945604195ae2e1f3c47a91c50c7a14e42a4819523f617ec1c24195958e5f8c564417f802a6294566415fad1e054c08a83d9037a10fc01483df0ed20054588971711ea21ec403878112a2254c9d5946b165e02c4bf18b3502be0b8409e81370a7215c40348b272bfe0f420afc0b1317e381433383610d2e5fe20a9c153005101ce2a285ed00e50456b47811482a70ea44f3414181f6536a09ac79701621bb414888ab06963c0208ac3df022a138c37d8707026a0f6400a8153013504d60fa811580520f6400a8135192e1bdc157802f002a0f6428f8c8f0d7e1bdc1ef8141087e04540a9c2ff17a1050600a83d90a3e323c35f86f707b2005428f8c8f0c4e2744bf184090282049464e84750e9a121c8e3870b0b864f2209ac1350051051e20489e702820d640214135826a051c058946b101223dcb8b4147828e070c8d7802f183e1e0437b96fd11d6213c21e84330a3e070c1ef801502a60a3414183bb06365a94366885b2a923b520a9c43f07be0054aa48114828f386418a89e71e2a0d5c1468eda82835f8c0358478826b0f7c00a87070742026c17f8bee80530f7c1ec8015005204d409d8af315ce068c513413b802a04ec43c88b523021ebca5d8a66827729cc2368c18826b0f7c01484e30e0e02fc06b975c819717c42d240438c4e07ea014c02900860f7c1ec801501962bcc08fd25315cd032e1ef83d9002a032c539925314cd032e1ef80cb20ee22dc1ec852b005e147c05d92531821032e1ef83d9002a3064295802f0a3e30bc05d88f12355))))) (q (q (q (ReplayFast.packedGroup 6 0x2af20a3c94516c105069458066818f080c0fe81c680ff41e445a81bd0dfa281c6294067805e494c03380c700fe06f43a986fd14ee602c37e8147189101fe02a8a4116c6058c989855b00fd031e03881bd0dfa429c57b407180aa465c5b14067805e494c0bf83af00ce06c483c81bd00e211941938325031e340c2028915032222d48c0915b02821e5c3bc8a670dea031c54541b180aa290402a8639301607445ba82fb062e56b437b8b5282ff05f4017925320f222d4852806702fe2ecc515417f837a10141d4817e834f2ecc573417f805e00a4a268141313e2b9a0bec02f24a601548538ac082cb18540d340f98ae21b32033c02f24a6019c31c919714ee0c5420090a715ee0eb42db4067a4a6019c5498029005e429c58983af14a1019e017925300ce1d7c2ed802920f222dc44188b321ae06f407c83af02ca05f43b686c114a905f604390a902fa4eb4ab04165805e41e43af88b7110601c42ee8a8881f3494c07c8123869628aa07cc315005218e41d484012b15019e929802f00aa2dfc520875f00ce2d8c8518a35158201fec058b7480cf01543af895f12ba00bc2ed802901f20ebc1358123243661840b2802300fe595c4598b79215a1c5403387a2824728d45ba40f98ebe015456096bb168502f610b8a5080e30ebc038407f8c7a18ec2a48b752cae2de2038c02914a1019e1f4956080ab015403380771251019e02a8071089e01c4033925300ee000402a807f150e158431c8001040e1f1407c851902de02f207cc57f20a5019e02a8071089e494c03b800100aa01fc5439471116a42946419285188e26f407c807100ce494c03b80011902015403f8a8728e222dc96d812318f902f64de80f9036901fe960807080ab01fc03b800113f2015203fc07f017a01c42b082750c8222cc05e879900ee01c4000805513c62a6c06e8424824749fc5e340bda4a601dc00089bb0f320156929807700e218dc000807f1a62321c0e588c1116a454c091858b0be601548ad9287017a1de4207814f036239fa02ac12300ee00046989253190e01fc08586390f7e0152091c077000234c49298c8700e232fcaf8916f18be053c0c5840f07560c8c04681ba80ab01c413a806b00ee062c83480550e22019c014863900020aac2bc905280ff01c48f1807724a6629413e4067824608440c5841903ba05fcc5c85d100fe019a155d7812f6506d62fc818b083a1da41de83ab071e33a40c5845d03690a7e36582aa83e300ec4544013800e004c0b04191840619940fe86770e9e08d203bc071075a21f403883fd075a062c31c840303e206443dd829f08e501c60388077232a59640009253160d01c603b8639013201dc000807118be01dc000807115f221e445998a514f25c6cb07837f18b101de8ca82ff2cb20c64038814b114a0bfcc528307069a0d5c03b831b069e21e445b91ed116a46048a988b3109e0ad419f4357888221f203bc769032e102c03b8390869f052c452843d10f90d3643c88b5230220048d58bfe86971d7cb5d8a54867f256c5db431985fe596418c432187b6593218cc33f06960bfc03892eb01ba0c8418c8bc486970bfcb2c82ff10f222ccc528071150a4bacab180dd084a29fa19fc2ff2cb20bfc43c88b5230201c42df82ff064321e445b8883116a460445990ad0bce508a18cc06d061633fa183c879116a46048d58a7685ff4654c5282ff060e18e49298a2b22b61ebc46085610c0a2c2c45a88b70c4e454c8c093eb03b21e5c0a780b10dda4a04bc18b0908b65542183d197005d0bfe038925315ed0b8631c802f291e2eb2038c0710c7202643df80291e7d0b6e137899725d50b5e8e582c6811b0c9c04642c1aa5e1dca15dcc15182658ec60842b5838651ac3c08795099a0eea155c48d1e0901c61f5863900e10a6e00a8f3881830a6c06040938052024a153c0150f8901de20e8076853f00a4c0d4299805e0c1a137c0292359099e014910e84cb00a41b7426380520dd211ac02906d908c6014836a842f00a41f2420f80520f9a103c02907c107ee28483f283eb00a47a741ef8052592a0f6c0290569078e0148d3282c305840b941dd875616320e9c2fb1a550746014970e838f00a42c141c58052249a0ddc029287906b601495e4834f00a486641a3802a3c1203bc19700ed066619986b6832b188c190417b8ca661ea038c071032a05ec43c88b723da20044ad81ae80e305ec038417f820e01ac9ea417b86221eec0bd407182fe0654a288879116a460403891ab14cd06563dd932f0f7605fc0ca831102f506560ca9253030506569298a2a83072004573417f880e0c540bf417b805205ea0bfc0290f761122038c879116a4604038880106062a4a091c5f9024504ee00089f6826b10fc7024105841e12ec7154029830600a400a8105026a328c1ec813a826b00a400a8183020a04ec09a8781005200540c1810507be31143dd96fd023e23d44788807075e05fc4c68a13157105fe1d78a1f14422e8cc00819502fe06e46698ab919c201a421b4135805200540c18105026a04ee0e98cc0826b041400a802903062cf43c083df188a1bdc0e196fd27560abc4788cdb005e147c6698e7917f904160cc813b030606b40d181a7002a00040de830311d61d7c08290ad26f604d49c4870d19665cdc65c41ad830604ec0cc8921034f00540008b888333) (q (ReplayFast.packedGroup 6 0x1fe202814b00fe4daa038c63903a1010e929807100860154bd58b7680e3494c038407f9a061da431a818f30160332038c08d008601c40de97ab00fd01c60389253024a230445a8383016a210457340b5918222e44678125116a0e0c43f88b321ae22dc05d8043266e03741d484050ed218e405a964f31323054c748a66816b47b4441810b00021e648fa83f510aa20e442c86f5016a4a8c5e6830f09a656b45e440b58dea15543ee81810bce000426887f901ca039c2788451254625fc18786bd016a609c0d0412580862c2c46088b711064a8c5e540bb88020ea40148639120901fe62591551615010e0929253017606f403f804302a6455403f81250296494c05d804300ce189c3b4840503ce1edc0b283ad2c1208a20b2c7211619054e0a58769080a0592092d253024a34c446088b711065e245e94125a4a601fc021896d18a50336390940c818f3b2c19b8ecc817701fc033862700aa494c5b188c12cb234c445a8ac127d6031c5bf407f8086019c313858b00fe17cc092921302de16849ff874b2502116c92980bb019a18d41d781ef080a1da494c8d03005a43b435a83a70921033631c87bb037a0ebc01481532832306c51a8c10817701545ba88c10ac21afc9f288b680ff494c03f804300520ea406685e710f2060445a88b72662454c06e80e3131a02ec84c96a7182902eeb5380bb1821033602196a7030501fe02a817c808701fc0468042818f053c1d684050451023603385e50c7e22d48a983ad2fc101fe03f804300aa290402a806712ba4d1c5ba85f30c761afc2ad88b5116e220c96d93e9029e4faa03fc0670086179431f88b522a60eb42ff925680e34b9c033404382fe494c033804300e206f446088b725b622d48a9808d019a01fa046d6592502053c28d8bb680e305fc0219253118222dc96d88b522a601c404680c7019a2a22063c0672502053c28d8a54811b0ea48fa83e90302230445b91ed0bca019c0d680c7011906b646088b725b622d48a980cc811b230445990d723ea22d48a9889b037a07644e089bf266e1e64000809507ea5f8c42c8c8b01ce1af2021c17f037a494c46088b52302454c459888d00e2019c3138a2b0086052c8ad81d703b21e5c300814f01621bb4202936b25025b8c386807f2bd22c32021c067080a0ea4021808d1611010e1d48405118222dc96d8883116a454c033855b2a1a1afc49a8937008505fe02a925302fb2b0402a806702fa4a040a7851b168505f602a8b750fee2d0a063c5f1250211ac2cf8571029e031a066c0cd113502362f8928108d6167c2b8874d06aa2e9c1c391170985010e9f480430b8a0234091c1bf2ff103362ad86bf25621794066407180aa494c46088b3215a22d48c088b7110605f40388123152501c646088b5230218e43dd8071118222cc856817f2cb2314c3af877b0f3a4dd43869737189905fe6988b1280e300a41d48071240647d2038c3a900522c4c181941900e105f62f2942316fd050601495d4818f06841aa8069261101fe6249155161101c6a318af480cf00bc8cb807100fe031c0a0802f0bb6019c31f88b9119e15843c4976f0ed21c3439081e711f22efa0a0c02f0bb6019c038807f0c7e22d48a980c7131a050431c87bb07f600bc2ed863f116a0eb4190817e818f01c41fd802f0bb6019c03f863f1172233c02a85611a622dc43b493f50e1a23e45a0407f828201c40148d4f07f641a41d7818f09965d2c137808d04f22042038d25300e2031c033840100fe052c3b48165a6d6079c3908c4c80ff031c929807100fe00ba038c0c7005e176c31f88b5230246ac03840c7805e019c0a083af02fa6014014840103620c44a0c86390f76063c04681bf300a06f42ed863f116a4294063802922a645bc0a78165284e2604bfc8219035a0b5a0d8c5db0c7e22d48a9898d037a22e446788b725b6220c45990d70ac206bc18586c111f2496c3b6873f0e1a16f437a941f057505f69298d3102fa10140338561005e176c31f88b9119e22d48c080550f262d0c3bc81f311f105f602a925316fd050601785db00ce050483c814702fa4a2c45a9153131a2b941ed82e282fb0504033802f0bb618e483c814702fa201457b417d82fa05020cfc40508d105f6017806720f205f4014863930d905f645a90a522a6263492981a6828f22dc8f688b522a622cc86b81bd02b6060499b987d312d05060be8055005e4a2c8538abe80cf00bc8cb802f00ce05040a381cb118222d48c09153122624443a981db037a253c5038a850f125dbc3b48d03033e29941ed82d10361076e0bb84a11d31072e02a9197147d071e1fc98ae82ff281c6064147805e05040bf980b028e058c0e34147805e516c0a341c78ea61b340dad6bd1ec105fe01781472bde00bc0a39079116a51140bf814100ce1d4c4a7802f028e41e445a918122a606f40ad8959126224ccbb7819f15ca0f6c18b81b183b21e5c80480b10dda1cc416182c720ae09dc136417f8282019c017814720f222d4a229079116a46048a981bd02b60c0c57283db03b25fac99a414782fe0eb4c0580670972050401785db00aa06c40b18ba91146429444e8809116a23c431e8539289e168c0a38605253e5dbc681848303b610fc05882eb027906c602a8b512e922d9a0bfc14102ee019c01780550ea6429c55f82e1280622741ed88f1128a) (ReplayFast.packedGroup 6 0x6861e08bb482db010c1fc87d3008d0496a8f8eda808f18e4092804681772d64602940915d9011e02380af000606bc0b680bb031257d48ff85f1282e06a205dc047000606bc05d80af008605b40d0830b053d068600181af080a052c9b582e50ed2068422182d1059e145c1c3824129fa57eca8041a1800606bc21f98152bf602d4366859f029e23043d088b5288a2d620b6ca272cb22992023c0470c7204963e38042808f02ec202814b26d60b9431a8003024a0a7c21e816d1d9e4c1c1ae81892a3e08848ff85a70be23ce479b8627008d05b62c5828d051e382c79c80d70a12142c18f95230b4d049605d84050296000c092936b0ed24c1c0c4919f0442169c28b862705be0b44c604125808602ec202814b26d60b9431a8639024a1764b1e41258006127c073843f059e12fa073c003089a22ac702935f078a189c10e40bb815e02ecb4780cd8c721eec6a3858b000606bc8b985f103123b6c066839b1e7e3cbc14f843b04a63454bd68f6309620e02066cae512f63032057c58b000618e42f9968f015e602c97386cd282e01fc3dd8f62815f5a3c05792e702964b9c2f98003019a0624681858b0ed218d40c783ad000606bc16886e330290336202936b1a06162c2f987690c6a063c06640af800602bc0738042815f17cc00181890086000cb4781250c721eec05781ae829b0b3c1668718815f0eb41fc9885029a17cc0c7858b000606ccc3081c71a8e3cbc76d81a102da4abc12b82d305aa0b247b1871907de1b24031802301ae02ba092d68f0c721eec2f983ad00061b340c481af282e3ec481e8125047a3f1c6a19256836b41742538fa681973b6c7b482931c3103261d683f9310a063c5ab800301ce17cc2c5863502961da403f917908ca340c091976f063a127c39082df281a03242cf80cb0e0e467c34740c986a65414347409d82da5dc2001c09d037e032400a831700061eec8df40c9813a62940df8029036a0f6c00a81cb0192076c0e78bc283b714540f241cface2229a0e5c1bf07b6010a0dac1bf005202741ed8465041a01fc2f9802f0bb260b4c05804300521d4c00a81b526525e4c5be41b58d9a00a40da41b18c4e63520d6c7852e4506962b595ca833f17cc463950f2cea6352079c39b01e5057e2f6815e82cb158c1f64153880a076a0a0c5ef21b2471c29c973e8013188c2f78015028200240b241418c460054318842b02a60692092cfb1207a09546fc409d800602741888273028206fc00a8029008606b4570409d813a000c0d88043039502760a08003080a076c0d88043024a02741d281ce813b0e9404e80291e4104960218003080a076c092830b15d2067cb3841258006049451b41db802a5ffa0ebc6250c9107460498442839f0c2c57441bf80065a9a0a0c1bf062206c400184010886050400a804317862f444d295f1029e073a0dfc003037e0054b5341bf880206c40018043037e072a0e7d257005d06fe0d88043031e000c31a84651a061da418896a713fa052c106936b05d606fc04e981503da089425681b3007617e4b2a409d813a0e6c54141cb81265a9a0dfc6e30d9906de79e8c211e6d06c600198128063018c01841a19dde3b6c11e8f2e831b17042e981b680070ea400183cf0a7d000e001804303420ea40c681ad87aa2f0a0d0c3a900060eb40218393114e03220c6c3ad15c105fe033802481eb015401240f38bca1b0496497bc819f1d7c7d040c996220f54628409d914e2a4202fd07723de256a026c587009a36fc12f8ed480070f6c1fd8271079a0c4432f8d4f0006017c0d08d23013a0ca41a285ad019e0af415f8f2501921b6435880f50e45027600183db06220fec1388d23079a353c4ff832d06ee0bbc04e80f302fe53c406497e9151a55740f885ea80bf46540d683db07f609c41e6831100060e4c1d683a913fe0de41bb870d05de027402f802f036206fc0c68b04837f459c01741b18bbe53e202fc6310b1617bc86c852900bd06b6899800283430ffc3dc8448831b00bc0bb940483071b04aa040e582b65182001c00301ca060ca28802483070154072c3db000609c4188818307f60f341c981a1035a00940728345005e0afc376875f0ef606320d6c39317462cf4a04818118f648ac0728ce08343000c0c183af0049060e0018067075a03941ed83fb04e20f34188839313fe0ddc38682ef01ba060c70a88c08307060c460983d2ea622da0c6d6292e0d060e56783d516e1042601c818c80070f6c3c484130752000a026c58704a609446e540038f1251f40e683db07fe09c41e6871f0622060c10587530ed24fd4390806b0006253c1bb97f902fe0bba001c3ff0f1251f41ed8271079a1da49fa872100d6060c3a981cf0e3e0c441058799076610844a7837705de000c08483f5000e013442c96b101a61f2c259822f2eee08ac776418387b61e2420983db07fe082c3c483a9075a4a7cbb784410cbe09c4390947d29fa0f3403581cf039a0ddc19782ef191205fc084800710625ac4b4194f72ab6034a0bfc0f329e2032410d8a8c81cb0c44072417daa0243e4a7f4165894a06920a9d8790bf90496c09804281cf0ebc0b785f30646519c01682310732567a046c263011a099205ac6cd0062197405a40e580520fec13898590b6a0d241a3834523a2169c15f82bd0be207ea05ac0312202032a046c351316d))) (q (ReplayFast.packedGroup 6 0x7c00b801d0876003400d86650cee10c411c401d803a07f40ff8d1312f9007600b801d0006033200ec017310a0eb400a8003042e00c48ca894c802f000c02c8673040207f433287032691004e004820128a500460008c5c801f002400880128013005c05f806b0ce219ac33187010012003c363800113b2277c2a886bf0dea4194837856d0f89003e01081a500d5002600080bf004200247cd87c5024a003c00e801701a6198c338870126fa277a004c663002e19c4380802108aa007403f80150bde56c4ae9897120ea0da405780f1001101fe00080bf0f8a198c00b86710e0245f44ef4017804201ac00b85ef14e1005e01093ff017e04a4313806b08aa003c22c8017027601fc28785670ac61f14092808b1c32374408680ce80ff01fc05f813b00424ffc094850509ee0374067c00100aa148c4b1407f817e008431393ff00d611540b289ab2fca1f14058807f05f6000408f40bf819e00c40018059001e19c433187092a7e02bc50486fb017e399472a843f087a00a410b81091c7a3924b7a89b3044e0f040e940af8042115400a92ef015d033e001802100d611540078671003a198c31380cf01a21c0c4d540cf804219c43318627019d032e0018059029a10fc0654021800205b401080150cc6003c33881631a4605a44ef8701000603540b34169804201ac33886630c4a34e42b2870300062ef20b1c02102d205b401086750cc61d3c33889df0e02000c3dc816282db138c01080150cea198c3a786710e0205e40b680032bae416a0bcc663004201acaed944082db27bcbbc89d882c7575c839402180421f14230402180060164033802f0cea198c3a7800f004205b401481791366089c9428163113a3a7c19888f105261e5a0b6c00300b219d4331874f0ce21c0cbc6416980d619d433c84570cc608542ab4167844602ba0a9c31300b1053600188ab00b1042600186710cc654fc38481088253000449f41258002246208fc919127e27dc4ec82c120ed04260018059001e198c056868f0052089a078c14d00f1033e38197e4815f016403c814d1c4502b668b82c300b101fe69c806b1e2a3da4000891913ee15843988f5b1ec6158cb794079858a549402c407789b61b7428640659a061eea02cc05900ee009402c800101e2052cb4e805900f201dc605806525ca033a032c07700f20164605940915e6266c4ce814b0c6a0004078858b0be610141d68d0300fe4a6453980650f5e30dc38886270452053c0b389a500464a9460c407980ee0164012807700b20004078814b00f202b4b4e8b5e815b01dc00080f123be465460c91ab11e2220cbc481ae80f3302c8ef8b5080ef000403b4059821202bc056800100f203c41d4815300b2164c0c8811f0806049460d898f228e4d8c573412580b20004078930b245246ac0a788f12be6220c57a875f0bb9047e02c800101e22d4c9859229308e2af2056c0af0212000407883a902a601e402c811f18361d7c05685850bd218bc57381a70302056c8b28899092a283a08fc059000203c498592292356053c47595f32b8a2bd2057c00101e200c408f8af3075200a4057411f800203c401892e702123064014811f222a17e4aa481b68213000461840e7802a5582066c3fb042d01de01880f080b3033c02c8079000217a4078800b2c4e21dc53a4059819a016403b8623000203c421382fd16c1033602c862301ce109c06640e780b2062c31c800101e24934012405980f201dc07380cd23be01648998b5280b301dc07380cd23be2af43dc806f0926042c00a8dd31bea4e543b4805881cf01dc0848abd2e36039a084c5ef0c4630ca073caf5052a2bba03bc04b01e2042c2f7862300ee1ee4202969d05ca0f3c32394ab310a1e1409482150e9a05ea03bc04b01e218e403b95f302de009203bc04b01e201dc57a9409181a0ea400a80af835e0e947904077809603c44908077125624b4573853f080217bc31183a9064609bc057974b046209e40b440cf805e033600080f0817b1da40c794e9112e0eac20896ff040e3cf205dc001134102d60008982813b33dc6ad4077819e06ba038c5f30139011e00180bc8063019c03b8047062a01c401840afa1c22cfa047d3070d3900c605a800301ce02bc06682e5087a00c42f8929a8063010c1fc80b5015e000c07380cd05ca10f41058441035e04940189767017500c6001818902961da431a83f90b16189c018804d021243b48789281011d02d600180af01ce06bc0b680b50be21b34a0b8f2682db0e6cb5940b5808602bc00180e7019a06bc023831500060624bb79815016a00c4350817323b600e409b82eb12390496383862712e20d84333950527ce5404a7f867b2166073436f83d681cf02bc02183f9000618e4073829f024a1eec21e814b02da17642f8863f0d9a22d479b9153218e06f40ec82912b46246c79c416d83123b3c146828f1c163ce438383610a1654140be41258086000c79f816d0bb217c431f86cd116a3d8c8a990c7037a076414895a3024a3da20b6cd470006062476d828d051e0a0470c8f691dfe4d7c28583c50439039e02183f9008e000c0b6863505ca5dbc07385d90a2e18fc16f82eb116a1bdc8a991810f2a18140ec80b102b257d4a8f8137087e05720acc135097d039e0018189008618e418a83f90006110c07381a1115e4d7c28586d902b1) (q (ReplayFast.packedGroup 6 0x26e2c88022805f3c2c707810f1ce100460178015005200440178029002a000c37b809b038210f400796711e510706017802905ca009204dc015005200bc00b809b150500be0148031000200bc6988c5e805f00c4017409b80060c1437b829f001e026a03fc07f040d06fe0008c46836f000464240e7902e40541458e3e81570bdc17c80ab01cd05ce0ca832d2a0205cca828353215e01e203bc27f00ed00ce13f8032819b09fc06641af84fe43fa0c4c27f0311023e13f808e80b3537402c4003800601620d4c27f091d069e13f8360834b09fc9b841a184fe127a0c3c27f030d064613f85b282ff09fc356417d84fe548a0bdc27f06bd05e613f9454815709fc055416d84fe47320b4c27f063d059e13f822c82cb09fcc3a416384fe37920b0c27f2245053613f93b2828709fcacf413b84fe4c1a09ac27f284104a613f9430824b09fc88f4123915a0162090c27f2c45047e13f95a0822b09fc9fb410984fe547a082c2a100b103c6154805881d70a8c02c40e7853a016206bc2c700b1035615e805881a709fc10740c381860162048c00300b200540ae8ee10e0e1414280910314d2382c7998f37012202dc68e8dc481a321b402c4077891e034403b80a107a50336a4a869b2b3e06e2064c3870a2e0d4488a40c79e723b3c1478f048013002409140c580125fe205fc009024102f60048602814f002405340bb801207e2057c00902c102760048c88811b002484f4077801243f2033c0092465011e00491dc8087002433d40238012008a005c0af00160ea40bf4017875a019c02380770016005c0498904802f019c023809d0012010c00b808d0006016406283150906003c4554067808e01dc033831503a102be073804787f6011a00bc01702de07ba03bc40900ee0276040956080ef0c54ab4800300ee085cb5f4077ab9255a4001844d038a003c03b8d02811b17cc00181c104d605bc046874d044501de00182170052005402c87bb2ede032416f87531efd01ce138805880c300045c14035806a1e9406340359d1e3a4419a8e8c805f03ac103400f813a000c00a82170f76003c34b87030db25dba007c09d000600bc007813500b100be0018217013a00543dd976f013a10cc0d0400f813a10cc04080150a1613fc00786bb22360f1c01787bb0c6a4fd40a18620805f17242e79108801f00a4a4180810a1214140398003005e447c8e6800f0102138c0308f091d923c2c7818ea920220cec01a40618102138c001805900c201dc1408ef9015e1cd47e940af85023a8c19d80351fd101de76987351da901860308fab0e6a3ea2030c2811fce1cd47f2400f8052027400a800f02961eea007c0090006085c0fa803f0052520c040850b00e6003405f800e805f00a400183612a0a002436d80810a160274001836100e600a4a418061042e1b6400680bf005e00fc0fa800faa46442400790fc805f10cc01494830a12005437680bd005e35c488483c31bc6019c01293f527ba0abc58140618006085c0149483013a10cc039800300b202ec05f80611a420a046ac406180121b6c04084ff0a1602bc36c85090a0a000c014800d00ee028c1e181cd00c200fc0b0952280c3002401494830102000c02c800d002a378c18282f505e203744168061037213845148a830a4628fa05fc0031a3e016205dc00306c200a4a82409d800601ccbfa8216806b1a2401a8257092e539c109407380060d84014809d0eae01ca04ec00306c20204014862701760274b4180bd0e064c1c36f80be813b02ec0408627087e000c02c82b7019a02742cd8072813b4f9c10e87030dbe0272066c2b701761aec05fc43f05f6000c02c8e191db60a1c08a40bd8c4e54142d340bb80520204284862700060d84a8285a7036200fc368831501a102be5d8855303d241ea040c0af010102a68208ebf066e4082040c0211ed210f4794800300b2085c21f80a90102008401480bb04d252544178e9707820cdc78d40bb80423d9a057c003002a02ba054c0030102379401480030042521c7b3408b8bca545a040c02101960084040808b017a02ec0018059017e02c4001802900b2521c8ed80a92d2a251c45740a9805200545818afd0aaa132405440bd8102008404580030052521c794408b8102000c0149487004260fa040c021002a000c03f80bb0102022c057c0310741022e0018059015e022c21e80bc8117041480b82811fda0f04152808b1f2502be7cc843d1f69020604080bb0042000c02c8393015e02fe45782a5128e06e2040c0bb0042000c02c88ab00060164010807f017603340698081078202fc01491db1d1a0cdc76540d3804202ec067c003115e0162066c0210006016421e87c0817f02ec03f80210006016411d80811d9902f67ea80818782020205dc3150042000c06b80ca815f0084065408b8672195c755408181020a9404580af0526075471c40af9fe60cd47fe408b851a19f2040c68109d501fe001821680d720740e980811c9500860018706801b005c000800d1342008449d839d00aa51b44b04021802e000400680bd1a6227e200fc5e50b1100360108015002e19dc0fe801f001a199410180bb00d605cc3a8901e80d7009400b80bc8043005c289401d840207f4b62949700b1006e15f8f7b00b1005e0048673003e005c00e843d001a006c3328677086608e200ec0090ce6) (ReplayFast.packedGroup 6 0x2f60008bdc81631414c62407180e22a746988a9e80e318e408d8a79016201c448f85df0176290c0de818f0756045c01640718c4602c42fb8639004a00b40b780708163007c05d8a4300d202c4b88891e8177071c05e80c9153e033c48b80ba817b02f454380c9017e071a05ec1c7017a247c0648a9f00aa046c53c81bb003e056ca58916907260fa416d40c9817a247c0648c0f003e07841b1916681932a1c05e891f005a4c2c00f40bd817a2a7c064801f181e00b205ec055038e1e640698a87004a478400f85ef0c4602f43a695d314ae11c42a740d38f32071c06780d325ce007a064c1c70bde188c1ea8a7903c22a1c0648a970baa2a543fd8a5681a7066c05fc7bd003e4c2c07f40b1953e1d7c0c0912d14ad01a654e801f038e290c0879246805b2a1c0169253153900b654380b1017e290c0168a79235623c44418606805b032454b86230b1617dc0b7809f005a4a04490845b235601a454a8a9f11ea1afc2f4929910f6121205fc917017d02c6543891f0bbe16142fb8781019248a43c985a3152e053c47588f511e229e4312802d100e22841d580690b2a087c22d8a4328d64fcc05884cf0a1e14e42b793cf1529033e3cc80f481931bd4a5d88f511e24714403888901a6032400f930b123e43642ff80ce81a7230454e40c9a97623c447a88890dea1e042fb80c9123e4364067816f0b5629e2067c5392b62116caa884f1020213442b48a9881931bd42ef93a70b46053c88a8a78812702e43c68577029e22040e44031995e038c5c1401f8126007c51c8031146e1ee400a800303b21bdc847905d145e0754a94408b9166022a00fc001145a000c37b9335019228cc47590ad26ba1c34bbd8001145a28dc001801f0fda0762064c3012669024e0008a2c803f024c00f80ab8062034c0e0401f8126007c00840938f32024a00cc0290031027e0b789988123002c010800320123f841408fa48043008402bc43d001d0086067800b80061bdc005805700420c5422080030122027c2a685610abe02ac5f3966d17e902ae00184410042015c29c80ab0a42036c88180c881b70084220843f01d9027e0018441062a008402b800b087e036c04f80ab01db1b3412082ad04c1027e04f8a5881b7000c22083150042015c00580912cda297400184410042015c29c80ab033a032612098d3055a131a048c091318a02ae7948ee9021204cc11e811f1dad002e02b8021062a10e422080030f7202ac37b853921b2247c0058a630bbe1deca2487910e5605c2055c0030dee1ee402b8021062a10e4220800301b603b405580c91c260b340888e7481b7157c2ac85390d9a036c08a8be10a2e29c208ac1090482631415c81d081b7157c2a6853921b2332c5f1871d1999032618a843f000603b405598c88017000c00586c12f3d002e86c891f0d82177c1cd83a528922a1451c80c90bee075c005409f8ab6157c530409194b62fbc2ac8a6080cb1b7c0b6405781b6000c032843f013e12fc34b81590a42069c02b8021062a024421f87bb000612fc0fe80c4813f036c36f8003024a10fc79e4065887e036c1598f3480af036c010831508721104001813900ae073485a8373022a630c15982f90a1205a40d88065013e12740dc985308ce17e426185d30365027e0b481e304c638cc36c98c30a16027c0be865d0f4e1c8a032c4dd213214c4c29818c80af036c02b8021015601920acc43f1e6902ae0e9800280af056406d843f1e6a0b3416783150882015c2bf82cb0b024f342e085d3031a56340d940578006110409c8643318a13ec36f8003024a1ee431882cd059e008421c8441087e0c3411a80571a5e0f24055419d80060646290910282b310fc001844101b612fc09cc2ad018206e2084c1091e5104ce7948ee904923732084cee904963d72076ca693185008601080db887e057400140218592008421f800301b60ab425f40db8006148421f802105a611f416481ff062a10e422082fb0006554cc5481591e42371408486970182069c74981b9033a4a2c0628a2301b628e2010c2d5087e3cec01085051e6a1cac88c8f36813f630c1b9850b013e0642060c697008a10b2005c003002a06d40ed80c108821ee4c62800b318603b2060c1e503b606d4001813303ba000c00a80c100420a22099c1e503b6000c21a81e9318604cc327864d0b8604e20f4c1e503ba000a0f2c003002a008407741db800600540ed800303ca630c00a94a50015079600187b903bb002cc6141b5872606d400a965c83b7631405341b5800600540da87b9318a002c0ed41b5862a000c0da98c3002a0794b6b81dc83cb3e7400141dd802a41820dac003002a06d20edd8c301dd0766c6298c3319a1bdc72a41d58a4246e20e9ca693189074631284170fda136438d8166839f1414c6141cd806e00fc0dc40d7853e2ba2066c0330199015e3a3805681ab525c06a40af801a02ba053ce2301ad01c61cc818f075601c405341bb8bee062c89e83e9039901be653806f163104766908d6d050a364a08dc3330049045e206832316ae37540dd405787960d02009c057002500be01781171bfa046c7344117822e613a089c11d1e1639c40898dc8836b630c0da41cd984a30a48b441cb8e96570a0e3c0551539071676c83351e39070600a8003040e1f1494f80111a62230445b88830611043e0de91550021)))) (q (q (ReplayFast.packedGroup 6 0xc53c418980061f0a0bcc00316e505c60018ac28283000c6434087810e02d2091c4c70169040e0018001190102f62f98189033e01cc0b8407b800601ea05ac00100065dfc366807e81674a8402340a19296011a031c0030f79011e0008003008e02f446088b52302018c8d580a080c7000c0238ad10006011c05e8d3117bd011e00180470f321ef400180b50bea011c000806314ae423c5eb80b30ab2541c2118bd8816b000c36680012efe02bc0019129008d018e00180470f32000405a956915ae040c5ed87bd00c5040e9b18046816b000c000804717ae02d4001800117b61dec31681030ebe580c5ec8123038646545e341238006177c2c2800109ca4f7c46d88990ee25df45d9839317aa3db456b40b5a1b2000c02380010aea15b45ea91b717b1011e001800101322f5c0238bd52efe1b342a880a90006026405a800117be011cbbf86cd0246188c2c58bd70ada040c5ec81790142070c0b18c2a8247000c5ea8bd72ef22f6a05ac003000202645eb87af14ad011e0018001008e2ee404c8bd72c661bd447a801111122284b50928517b6188c63180b30281011e001800101322f5c5ef81230dea188c2fa80b500224f9cb54955d008e5cb2091c00300022f6c0ce80030002026409180a1134a307c0a780b325aa040a091c003000202645eb8bdf181e2d140818a57001650045ec81232c29026653480988343000c00580d0833b14ac56b409980060004bbf86cd013202ba0cdd8c50021066601480030f89008615c806a801f003c0104175801e05d20c6c00f09ad0076007801c80b3003c02c4187801e61420c2c00f033105f6007883e82f7003cc684179801e1ba2053c00f014d05de00789c282e7003c7284171801e53f206ac00f01a905be0078e2c82d3003c7294163801e363a0aec00f20a105660078e4e8293003c7404145801e3cca09dc00f1f7d04e6007904e8267003c82f4129801e40ba093c00f1f8901e60078078824b003c767411f801e376208ec00f1f29006e007801a8237003c6b64117801e34ca08ac00f1be104460079004821f003c82b4109801e3cf2082c00f1f090406007900281ff003c7e040f5801e382a077c00f1d6d03b60078e7c81d3003c77040e7801e3c1206dc00f1d41035e0078dc481a7003c81440cf801e379a066c00f1d09032e0078e7a8193003c6ff40c7801e0f3205fc00f1b7902de0078ff88163003c6f540af801e4162056c00f1be9000e00780028157003c805400380063cfa054c00f2095019e10a80668147003c79a40a180022f1a04cc00f01a502460078f2080ef003c697406780ce0b9a037c51d01d100d66b581048023003c79c400b801e014c0378091006a029c00881870ea6002c82d4011801e014c0378035014e004403b827b0e3e007404c8043019a0caa04cc00f0d3605948044035801e01bc029803500ef003c00e8789015a035434b81a7013901be00780913186189400887890c6a29ec0e7805300de12040bc811d014501be00780110122630c3128a7b039e031a008c00f0122004431281853186382a008c099012200442f7803d037a0d0c8d7801e80230264048800100de007c008940914f101be007809901221e2420a820b00dd00460078649003e1bdc14d852b318a02c4280891f1c16574c59f801131a101be05b806f0dee630cc628e1280df003c05b81df000229c45348e0b035201dcabd80371cda3714071806e8133003c04880010f1218d48468237158602dc2a582991c1617bc0d04091801e491a025c4210096026411b408f801e3662040c00f20a501fe0078f3680d7003c0ae4045801e346a01fc00f01dd00ce00780c680533cfc007c07f006600a4007802480670004055400f801e4a7a00bc6df224100562f78623002a01cc02c832f02e5002e80482911cb1000e01f800f00161b7c02291210005002e005800f0006031c00b80331e79005e0078003002e00fc050800b018e29440bc40458d263cf201fc0170016000c007815d1a320ae476740178016000c0078021001e000c0058017006b36e40934021b18e3c1200bcf391e0a0a4470540118dbe0492007c2a7002201ac1538011004210f40078433001600fc5da881e80230044153800b000610f4007808f008a0a9c0018163005204ec21e8081086602440d280af002e052401a40918da206c424e408f82c6024201ac1772d4a023a008c2a7087a003c153843d00060044054806b006902a60b194ec81233c4c7b382911c2d018e2b990ba80af070c214403f854e018c0148003001601fc02b803f078201ac0948163017e039a035c07f0782008201fc05700fe10cc21e800300520044035826702c6024401080a1006a00fc0d280af028a2d5a048c00302c6032a035c057001610f40018063002200a4035817b025202a40488291019e035a048c0c91c0101ae008843d01d9018e00880290d221a2c34680db01ea0a9c001843300fe02441e08de300d65a941528d050142018c1b9801702ed03d621e82a681db071479640db802a002c3e240d394d21b3479b80d300065dfa069c0d31e0a29a43668f37060a1cd479a85732c7d034e005815d318a014c53486cd1e6e629403d90c6816702cc52b40938a82024a067cea9066e3fd2047c627011d032672283371c9502fe0b180bf01920a1473140c982c6205a05fc2830ecd) (q (ReplayFast.packedGroup 6 0x5ac034802700a6013401581030092029403d40758176175a034c0630c9d013e4418068804f013c013804d21b1013e027807502d6308c3244075807a01c4c6e8006809f0134013c007004e00f45d988a30fae03940234027804e18c400385ef07aa06fc03a858b009e02fc0cb8769035a031404a85d680eb009c00383d5037e17bc31195b1238e25940ef402780e2009c00388730079009e03890d9000e00ac024810331d201ea011c30b008d001e03a8027036e03cc02980f9023e01ec00386f50046040c04280d900e102161588a7a804703cc02997cd0ed201d40c78027036e17dc00f8612800f009c0db80070056040a003c07501f2001c038811f280201ea003c075004e06dc0798053009e17dc0c592c7070a03f432180072c8e021401187530211047e01381b7009201d40138cfd036d03ce03a8027036e17dc07992e7222a150c01e40f3804e1e640124027804e01d2041c70d0e426024081402780aa01c42f28027029e020a013c0f300e203e408f80272229047e3b4814b03ce5f3408140f381f2014c3af811f075606fc0798046823f063c0c281bf25ce00f401394690365047602b88d68233265403d410d803e033429a40f981f20662085c0c32c1d03e602380f900f6021c08540f981f233f2085c5f709be1bcc0df400589ea13cc34284510009041608392ca81ff007c298408982160222005c13f0015029e053800a819b0334005407d80fa002a043c087001503ee0a9800a81f315cc00540f78256002a07ac131001503b607d800a818703dc00540218186002a004c41b0011003e010800e81b717840a340d38d225b6a05ac563016903362b580b4819712bc05a40c9895602d2060c4a9016902fe23880b4817712c405a40b7898202d203ec07d0169021604280b4812b122c05a407b800206a203ac001034d01c6000817880df00040dd406b800206d2029c0010281014600081b0809f00040d24009b10a0022025c04b039d013605a85750015012e93a81a8809315bc05a40418b96165a01fc54d0ab200040e8402b8ad202d2013c5f90169005e05b8f5680070104029800300e20102001c003002e05ec07a401781ea035c0158003007e032c086800b0082009c00b86df0592011c0c180a702c1005e01386df002e05b4091403f808e009c01f86df005603d406b8017000634fc020823f0412014c16482cf0306012c09d812702c2025427180f9017603fa01fc0f5000605ea015c0410092009c00b8191024500a60858052804f00fc001c017009a000c09181050331000e29c804105f6081403586ed00060a5c41a88cb01ae01ec0b78051002e0564015810b025a032402781690936093403a87d921e655fc39d40038082005c06b807b00d6009c03780530d2e07f408280290006106c0c4406f802e01040918053021604b40a480cd1a3a03b2013c0d700f6009c03780e9021a07dc03f406f802e02fa013c0d7021a002c035804f004e011a027c0f90241009e035812100d6035c03d804f0082009c07f824901a61f540ae40278082030400b8027024e092409487d50265013e03586971049009e271810d0016025402780270e1a01bc28e97370fce1f2c437800103aa074c3e480db0d4a08ca06dc13b01b612640aa8462820b1b3430a85750bea444a001c629031220ac001407b80f601aa05dc4990fca01ba03dc01700f60104c628053014f15c405a407bb0b6048a00bc04100a6010403898d3007e005cc62806188d602d2026c0530081005e05a8135002d01260968052802f013434a80490a0e018427e8167002e06bc0b981750e5620ac0c640618d2a0124237842c8093013434a8041029a05fc382804902ea05cc39591030319013628498c48083010405d816501cd01060cc80a7009a004408280410df2011403d80f700c1029e02698d3014d01360078db900ca01340234105801604140cc81a3023203d2082c305019d02fe06b807f09360512017c13d005e002a022c137095a002a010c021008902de0808729027102c605880b7019e095408240b784b6093c08f40b18162047412880b68177011c03880e701760ae40169119030d02ee03880e7002202ec06b81310e66028a05dc07101ce011c128825f048a049403f985b01d101c609780d7008e01c4035815280e30ae40928259047e01fc88c80e880b31bd40dc404b817e03b411f80ca805b0494129807e803f122405a400b8096000403880bb038e06840ce9409003e00b4005841100b2071418d832f0d820e6cbc4924111b6247c422833d032906860008071034200040e4800103ae007c8d588f111064a8c0e241d7800201c493a802c82bf1b04023406982be011a025c04b000201c2025c00100d2012c0eb802c83bf208c9cc416b8bea02d2033c0010371008e6a994bf02d6008a001c00300cd002e001800a80af000c02b4031800600c2016c003005902ee00180ba80e3000c0384069800601a20dbc003036d01860018060837f000c0df4165800605920eec00303d5076e00182e683b3000c73f41d780062b420eac00313c9074e00189e080a7000c02941d1800632ba0e7c00318ad07360018b828393000c54341c78006290a0e2c00314ad07060018cb68377000c58c41b980062c5a0dac003163d06c600189b88353000c63f41a780062c1a0d2c0031375067e00183b0833b) (ReplayFast.packedGroup 5 0x11c360816b0042018c00380270192017406580bb011202a401c854d007e0074ad880ef02b60702013c7690832065c2eb8613110a0102010c19902d6042c05780bb2da601249dd803f010100762a681bb020e013a00cc5b10331005ebc480468027561c07d400f808e002e073800f00160914074400f8026003c00d80d7005a117cb6980170e4e3c443998f64801f0064009800f004e0c2c01080d7006e002c016807d2dda026c185808701ea1a2cafc86c9008a00740f1819e804f006415c803501ae00dc016868b0026003c6938d251e0602dc36486a90d56007487681ab0111007603e80b70cda009c355401981ce00b406b801301aa60e400e868b003200ec35386d900860c9c017804c8077002c185803b008b01141218eeb0e5e3b92022c84d1e5500ee06b8013001603dc1794019805a035c00980d53072034c1a28019009a60e40f180b701760df2017c3f705da00ba009c01301ae002c074824501cd004e009800b030d00d600580351dba093c7624035848608f47644013805a5b4c01698390076078c01a802f002616440c980b729c5002e016985b001500ce0688004804f00dc0c7808d01120082005c0e7005a002c88c801a801700b416e800b008a5b4c017400b80660b7c078802d0016016c00b87330e5e3d92005c02d05ba002c05884bd2d96009a005c113001500ce0168065006500b6073802d00a20154029805f05721a5c02b800f05ba050c022405781d6015a02fc05300aa207c17482df0099015e1bd804c80a7014c073405581ce01441bb805381d2091c03f405181ce024412e807e809b05f40638004804f045c03b8380800f007c015838c800b009c0028007036e0134081854925fe22fc43380a0809b009c0db8007009a014400285e700e20604bde88b723da0e7c0234051803e01340388005004e06dc07680cd021a14c4386872109b2014c03d93b501150136026971b0205013601381b70a92009c0db800725fe22e44678005008e017c274897b01861c3494e8052800b01340028027036e001c02a80710a4603742aa854900f6040c027c4d901fd01360518005800a009c0db80070fee011a002c539004e06dc003805500e2148c06e8879116a21fc2f38051009e013406d808301c6038406f8103003e02d429b807b099e047405c815102ae0012026c04f014e033403d8103004e001c0db805500e247d41f48769009a076c386853c809f014c0278027036e001c02a807110f222cc44690d700ae287408180b50231013e0138007036e015403891f500a614e443c88b3014e03340ee879b009b009c0db800710f2013c45b4049820a041cb324027804e))) (q (ReplayFast.packedGroup 4 0x24007800700060ccc000809700ce07340e88031007e06f42dd804703b2177c360802111d646ac0254021800e000c00081cd037a435c9e1941f0b7a33d200cc2fb000e02e402385590d821bd4ba0974e8013003c0038003033200043118009013e05c486c809900b200ac03380d9037500260078007000606640008061001205c403390d9012600ac0374009817e018422d82fb000e000c0cc80010396011c3608019039a034400289210f9a07641c9818f0011006605c85590dea58bc27c400f801e001c2368032801f0664000816b0132003c0e8802b003e19248ac8068801f001c0018001033202640e68181037a507c40791ed0165001e003801901f6003a00ec00700331bdc0cd400781320662001c019032e0664318810b000e000c0688047000a1b0400e8063011e02b4057806d00d605ac29286ab007a440425a401d808e1b040cc810b032e18c43b492010042008c00e816b004d008e0e1819902c60454036806f0a9a30ac05484ed00cd007604a85c7033218c4000948d2202440c06095d3002200f437a930b00ce00740ae4021808e0c2c36081990c62044408d80cf00da05ac03785d70a9a5b2c08040078332042c0cb8631000e00840318769008e1b04185816b0222046c03a40218216008c05540078332042c00c86310002) (q (ReplayFast.packedGroup 3 0x2640cc80070c4617bc001863100021bd4b19801111ea17f4b5088070c3100060018199000e188c2f7800d0c7200940a5800100225a049f3809c8003000c0cc86390002073c01286ed001200148d588f11106005a004c1990006001c311858b003a01cc20a8177002a02f400381990bde188c004801d00f2004c00d4009aa1e42bc03c40078006000400381cf0dea000c0cc8639004a00443a9800302965cb40af95f9021d001eaf8803c800706640038003060a00a40d14003808e002c0cc800f0032000c015801f0012019c01180210a61008e16c852f0043183453d4009803e00ac02782d90aad000e0cc80190132) (ReplayFast.packedGroup 0 0x332)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39720 : (runProg 6 (evenMask 217) (s39720,get4 s39720 0) p39720).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.H2 := by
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
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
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
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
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
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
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
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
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
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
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
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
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
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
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
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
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
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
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
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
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
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1123 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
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
  have Z1201 := (m.sepC 23 (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1491 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1492 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1546 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1550 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1568 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1569 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1570 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1571 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1588 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1593 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1594 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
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
  have Z1625 := (m.sepC 31 (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1653 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1655 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1656 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1658 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1660 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1662 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1664 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1666 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1669 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1676 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1678 := (m.sepC 32 (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1697 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1743 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1745 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1753 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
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
  have Z1776 := (m.upC 33 1 [37, 49, 1] (by decide))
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
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1847 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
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
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1880 := (m.upC 35 1 [39, 43, 51] (by decide))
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
  have Z1904 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1905 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1913 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1953 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1968 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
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
  have Z1996 := (m.sepC 38 (by decide))
  have Z1999 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2028 := (m.upC 38 1 [39, 34, 54] (by decide))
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
  have Z2062 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2063 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2064 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2065 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2066 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2067 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2068 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2069 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2077 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2079 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2084 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2086 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2088 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2090 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2093 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2098 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2102 := (m.sepC 40 (by decide))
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
  have Z2197 := (m.upC 41 1 [43, 57, 9] (by decide))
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
  have Z2217 := (m.upC 42 0 [40, 58] (by decide))
  have Z2218 := (m.upC 42 0 [40, 10] (by decide))
  have Z2221 := (m.upC 42 0 [46, 10] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
  have Z2224 := (m.upC 42 0 [58, 10] (by decide))
  have Z2225 := (m.lowC 42 0 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2228 := (m.upC 42 1 [43, 34] (by decide))
  have Z2229 := (m.upC 42 1 [43, 58] (by decide))
  have Z2230 := (m.upC 42 1 [43, 10] (by decide))
  have Z2232 := (m.upC 42 1 [40, 34] (by decide))
  have Z2233 := (m.upC 42 1 [40, 58] (by decide))
  have Z2234 := (m.upC 42 1 [40, 10] (by decide))
  have Z2235 := (m.upC 42 1 [46, 34] (by decide))
  have Z2236 := (m.upC 42 1 [46, 58] (by decide))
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
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2327 := (m.upC 44 1 [60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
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
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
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
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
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
  have Z2575 := (m.sepC 50 (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2640 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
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
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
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
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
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
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3224 := (m.upC 62 0 [60, 58, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3238 := (m.upC 62 1 [63, 60, 58] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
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
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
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
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3954 := (m.poolC true [47] [16, 32] 0 1 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4069 := (m.poolC true [11, 25] [16] 0 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4081 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4083 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4085 := (m.poolC true [11, 35] [16] 0 0 (by decide))
  have Z4086 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4087 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4249 := (m.poolC true [14, 62] [16] 0 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4269 := (m.poolC true [19, 28] [16] 0 0 (by decide))
  have Z4272 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4445 := (m.poolC true [25, 41] [16] 0 0 (by decide))
  have Z4446 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4447 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4448 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4513 := (m.poolC true [28, 31] [16] 0 0 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4517 := (m.poolC true [28, 35] [16] 0 0 (by decide))
  have Z4519 := (m.poolC true [28, 35] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4529 := (m.poolC true [28, 41] [16] 0 0 (by decide))
  have Z4530 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [28, 41] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4557 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4559 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4561 := (m.poolC true [31, 38] [16] 0 0 (by decide))
  have Z4562 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4563 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4565 := (m.poolC true [31, 41] [16] 0 0 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4567 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4569 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4571 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4689 := (m.poolC true [41, 62] [16] 0 0 (by decide))
  have Z4691 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5899 := (m.poolC false [18] [40, 46] 1 0 (by decide))
  have Z5923 := (m.poolC false [30] [40, 46] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [40] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [40] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 57] [40] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6085 := (m.poolC false [5, 53] [40] 0 0 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6089 := (m.poolC false [5, 54] [40] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [40] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 15] [40] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 18] [40] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 27] [40] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 54] [40] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 57] [40] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [40] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 18] [40] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 27] [40] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 30] [40] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 33] [40] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 51] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 54] [40] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 57] [40] 1 0 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [15, 23] [40] 1 0 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [15, 24] [40] 1 0 (by decide))
  have Z6254 := (m.poolC false [15, 27] [40] 1 0 (by decide))
  have Z6257 := (m.poolC false [15, 29] [40] 0 0 (by decide))
  have Z6258 := (m.poolC false [15, 29] [40] 1 0 (by decide))
  have Z6259 := (m.poolC false [15, 29] [46] 0 0 (by decide))
  have Z6260 := (m.poolC false [15, 29] [46] 0 1 (by decide))
  have Z6261 := (m.poolC false [15, 30] [40] 0 0 (by decide))
  have Z6262 := (m.poolC false [15, 30] [40] 1 0 (by decide))
  have Z6277 := (m.poolC false [15, 53] [40] 0 0 (by decide))
  have Z6278 := (m.poolC false [15, 53] [40] 1 0 (by decide))
  have Z6282 := (m.poolC false [15, 54] [40] 1 0 (by decide))
  have Z6285 := (m.poolC false [15, 57] [40] 0 0 (by decide))
  have Z6286 := (m.poolC false [15, 57] [40] 1 0 (by decide))
  have Z6288 := (m.poolC false [15, 57] [46] 0 1 (by decide))
  have Z6289 := (m.poolC false [15, 63] [40] 0 0 (by decide))
  have Z6292 := (m.poolC false [15, 63] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [17, 18] [40] 1 0 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6310 := (m.poolC false [17, 27] [40] 1 0 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6318 := (m.poolC false [17, 30] [40] 1 0 (by decide))
  have Z6330 := (m.poolC false [17, 51] [40] 1 0 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6338 := (m.poolC false [17, 54] [40] 1 0 (by decide))
  have Z6342 := (m.poolC false [17, 57] [40] 1 0 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6362 := (m.poolC false [18, 27] [40] 1 0 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6370 := (m.poolC false [18, 30] [40] 1 0 (by decide))
  have Z6382 := (m.poolC false [18, 51] [40] 1 0 (by decide))
  have Z6386 := (m.poolC false [18, 53] [40] 1 0 (by decide))
  have Z6390 := (m.poolC false [18, 54] [40] 1 0 (by decide))
  have Z6394 := (m.poolC false [18, 57] [40] 1 0 (by decide))
  have Z6448 := (m.poolC false [20, 63] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6469 := (m.poolC false [23, 39] [40] 0 0 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6494 := (m.poolC false [24, 27] [40] 1 0 (by decide))
  have Z6498 := (m.poolC false [24, 29] [40] 1 0 (by decide))
  have Z6522 := (m.poolC false [24, 54] [40] 1 0 (by decide))
  have Z6526 := (m.poolC false [24, 57] [40] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 30] [40] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 51] [40] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 54] [40] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 57] [40] 1 0 (by decide))
  have Z6565 := (m.poolC false [27, 63] [40] 0 0 (by decide))
  have Z6570 := (m.poolC false [29, 30] [40] 1 0 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6577 := (m.poolC false [29, 39] [40] 0 0 (by decide))
  have Z6581 := (m.poolC false [29, 51] [40] 0 0 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6590 := (m.poolC false [29, 54] [40] 1 0 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6614 := (m.poolC false [30, 53] [40] 1 0 (by decide))
  have Z6618 := (m.poolC false [30, 54] [40] 1 0 (by decide))
  have Z6622 := (m.poolC false [30, 57] [40] 1 0 (by decide))
  have Z6642 := (m.poolC false [33, 54] [40] 1 0 (by decide))
  have Z6657 := (m.poolC false [39, 53] [40] 0 0 (by decide))
  have Z6669 := (m.poolC false [39, 63] [40] 0 0 (by decide))
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6678 := (m.poolC false [51, 54] [40] 1 0 (by decide))
  have Z6682 := (m.poolC false [51, 57] [40] 1 0 (by decide))
  have Z6690 := (m.poolC false [53, 54] [40] 1 0 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6697 := (m.poolC false [53, 63] [40] 0 0 (by decide))
  have Z6702 := (m.poolC false [54, 57] [40] 1 0 (by decide))
  have Z6705 := (m.poolC false [54, 63] [40] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [15, 23, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [15, 24, 27] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [15, 24, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [15, 24, 57] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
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
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [15, 54, 57] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 24, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 53, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [29, 30, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [29, 54, 57] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  intro h14 h16 h30 h56 h58 h60 h62 h64 h78 h80 h84 h87 h91 h120 h124 h126
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u23 := (R u87 Z1148 87)
  have u27 := (R u91 Z1360 91)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u46 := (R u62 (R u45 (R u14 Z2339 14) 45) 62)
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s39720 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3452,(R Z7651 u64 64),(R u1 Z3 1)⟩,⟨(R u113 (R u65 Z875 65) 113),Z4604,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u91 (R u87 Z1603 87) 91),Z5433,(R u91 (R u87 Z1603 87) 91),(R u91 (R u87 Z1603 87) 91)⟩,⟨(R u45 Z2309 45),(R Z6915 u58 58),(R u45 Z2309 45),(R u45 Z2309 45)⟩⟩,⟨⟨Z178,Z3671,Z178,Z178⟩,⟨Z1096,Z4832,Z1096,Z1096⟩,⟨Z1781,Z5710,Z1781,Z1781⟩,⟨(R u49 Z2525 49),(R Z7138 u30 30),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R u87 Z343 87),Z3884,(R u87 Z343 87),(R u87 Z343 87)⟩,⟨Z1215,Z4985,Z1215,Z1215⟩,⟨Z1981,(R Z6134 u30 30),Z1981,Z1981⟩,⟨(R (R Z2781 u120 120) u126 126),(R (R Z7332 u16 16) u80 80),(R (R Z2781 u120 120) u126 126),(R (R Z2781 u120 120) u126 126)⟩⟩,⟨⟨(R u43 Z519 43),(R Z4272 u84 84),(R u43 Z519 43),(R u43 Z519 43)⟩,⟨(R u91 Z1394 91),Z5268,(R u91 Z1394 91),(R u91 Z1394 91)⟩,⟨(R Z2101 u120 120),Z6554,(R Z2101 u120 120),(R Z2101 u120 120)⟩,⟨(R u62 (R u45 Z3115 45) 62),Z7423,(R u62 (R u45 Z3115 45) 62),(R u62 (R u45 Z3115 45) 62)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3498,(R Z7728 u58 58),(R u65 Z32 65)⟩,⟨(R Z931 u84 84),Z4708,(R Z931 u84 84),(R Z931 u84 84)⟩,⟨Z1625,Z5466,Z1625,Z1625⟩,⟨(R u109 Z2328 109),Z6936,(R u109 Z2328 109),(R u109 Z2328 109)⟩⟩,⟨⟨(R u65 Z226 65),Z3713,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1127,Z4869,Z1127,Z1127⟩,⟨Z1861,Z5742,Z1861,Z1861⟩,⟨Z2575,(R Z7206 u30 30),Z2575,Z2575⟩⟩,⟨⟨(R Z375 u16 16),Z4028,(R Z375 u16 16),(R Z375 u16 16)⟩,⟨Z1279,Z5021,Z1279,Z1279⟩,⟨Z2018,(R (R Z6242 u16 16) u80 80),Z2018,Z2018⟩,⟨(R u87 Z2833 87),(R (R (R Z7353 u16 16) u30 30) u80 80),(R u87 Z2833 87),(R u87 Z2833 87)⟩⟩,⟨⟨(R Z587 u16 16),Z4430,(R Z587 u16 16),(R Z587 u16 16)⟩,⟨(R u60 Z1431 60),Z5302,(R u60 Z1431 60),(R u60 Z1431 60)⟩,⟨Z2203,Z6642,Z2203,Z2203⟩,⟨(R Z3235 u64 64),(R Z7457 u30 30),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3559,(R Z7764 u58 58),(R u65 Z67 65)⟩,⟨Z993,Z4773,Z993,Z993⟩,⟨Z1669,Z5494,Z1669,Z1669⟩,⟨(R (R (R Z2459 u16 16) u46 46) u64 64),(R Z6981 u64 64),(R (R (R Z2459 u16 16) u46 46) u64 64),(R (R (R Z2459 u16 16) u46 46) u64 64)⟩⟩,⟨⟨Z270,Z3765,Z270,Z270⟩,⟨Z1144,Z4926,Z1144,Z1144⟩,⟨Z1883,Z5782,Z1883,Z1883⟩,⟨(R u60 (R u56 Z2646 56) 60),(R Z7289 u64 64),(R u60 (R u56 Z2646 56) 60),(R u60 (R u56 Z2646 56) 60)⟩⟩,⟨⟨(R Z405 u80 80),Z4085,(R Z405 u80 80),(R Z405 u80 80)⟩,⟨(R (R Z1333 u30 30) u58 58),(R Z5195 u84 84),(R (R Z1333 u30 30) u58 58),(R (R Z1333 u30 30) u58 58)⟩,⟨Z2053,(R (R (R Z6286 u16 16) u58 58) u80 80),Z2053,Z2053⟩,⟨(R u113 Z2921 113),(R (R Z7370 u16 16) u80 80),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u45 (R u14 Z627 14) 45),Z4519,(R u45 (R u14 Z627 14) 45),(R u45 (R u14 Z627 14) 45)⟩,⟨Z1497,(R Z5346 u84 84),Z1497,Z1497⟩,⟨(R u107 Z2228 107),(R (R Z6767 u16 16) u80 80),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R (R Z3314 u120 120) u126 126),(R Z7533 u30 30),(R (R Z3314 u120 120) u126 126),(R (R Z3314 u120 120) u126 126)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3616,(R (R (R Z7796 u30 30) u58 58) u64 64),(R u65 Z126 65)⟩,⟨Z1009,(R Z4794 u84 84),Z1009,Z1009⟩,⟨Z1745,Z5617,Z1745,Z1745⟩,⟨(R u113 Z2508 113),(R Z7026 u64 64),(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z305,Z3862,Z305,Z305⟩,⟨(R u87 Z1188 87),(R Z4947 u84 84),(R u87 Z1188 87),(R u87 Z1188 87)⟩,⟨Z1939,Z5856,Z1939,Z1939⟩,⟨(R u113 Z2718 113),(R (R (R Z7311 u16 16) u30 30) u80 80),(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨(R u14 Z477 14),Z4214,(R u14 Z477 14),(R u14 Z477 14)⟩,⟨Z1349,Z5221,Z1349,Z1349⟩,⟨(R u56 Z2069 56),Z6370,(R u56 Z2069 56),(R u56 Z2069 56)⟩,⟨(R u60 (R u43 Z3007 43) 60),(R (R (R Z7390 u16 16) u58 58) u80 80),(R u60 (R u43 Z3007 43) 60),(R u60 (R u43 Z3007 43) 60)⟩⟩,⟨⟨(R Z746 u16 16),Z4561,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R (R Z1568 u78 78) u126 126),(R Z5382 u84 84),(R (R Z1568 u78 78) u126 126),(R (R Z1568 u78 78) u126 126)⟩,⟨(R u43 Z2246 43),Z6796,(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨Z3375,(R (R Z7603 u30 30) u58 58),Z3375,Z3375⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3458,(R (R Z7658 u30 30) u58 58),(R u65 Z20 65)⟩,⟨Z896,Z4632,Z896,Z896⟩,⟨(R u87 Z1607 87),Z5437,(R u87 Z1607 87),(R u87 Z1607 87)⟩,⟨(R u109 Z2313 109),(R (R Z6922 u16 16) u80 80),(R u109 Z2313 109),(R u109 Z2313 109)⟩⟩,⟨⟨(R Z188 u84 84),Z3677,(R Z188 u84 84),(R Z188 u84 84)⟩,⟨Z1102,Z4850,Z1102,Z1102⟩,⟨(R u107 Z1815 107),Z5717,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u49 Z2532 49),(R Z7170 u58 58),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z348,Z3974,Z348,Z348⟩,⟨(R u56 Z1219 56),Z5003,(R u56 Z1219 56),(R u56 Z1219 56)⟩,⟨Z1988,Z6174,Z1988,Z1988⟩,⟨(R Z2785 u126 126),(R (R Z7336 u16 16) u80 80),(R Z2785 u126 126),(R Z2785 u126 126)⟩⟩,⟨⟨(R u107 Z542 107),(R Z4288 u84 84),(R u107 Z542 107),(R u107 Z542 107)⟩,⟨(R u91 Z1408 91),Z5272,(R u91 Z1408 91),(R u91 Z1408 91)⟩,⟨(R u45 (R u43 Z2115 43) 45),(R Z6570 u30 30),(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,⟨(R u109 Z3147 109),Z7430,(R u109 Z3147 109),(R u109 Z3147 109)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3517,(R Z7735 u30 30),(R u1 Z38 1)⟩,⟨Z936,Z4738,Z936,Z936⟩,⟨(R (R (R Z1649 u16 16) u30 30) u64 64),Z5473,(R (R (R Z1649 u16 16) u30 30) u64 64),(R (R (R Z1649 u16 16) u30 30) u64 64)⟩,⟨(R u45 (R u43 Z2383 43) 45),(R Z6944 u58 58),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩⟩,⟨⟨(R u65 Z233 65),Z3733,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1131,Z4877,Z1131,Z1131⟩,⟨Z1866,Z5755,Z1866,Z1866⟩,⟨(R u113 Z2603 113),(R Z7236 u58 58),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z380,Z4056,Z380,Z380⟩,⟨Z1286,Z5028,Z1286,Z1286⟩,⟨Z2032,(R (R Z6250 u16 16) u80 80),Z2032,Z2032⟩,⟨(R u56 Z2844 56),(R (R Z7358 u16 16) u80 80),(R u56 Z2844 56),(R u56 Z2844 56)⟩⟩,⟨⟨(R Z591 u16 16),Z4445,(R Z591 u16 16),(R Z591 u16 16)⟩,⟨(R u91 Z1440 91),(R Z5317 u84 84),(R u91 Z1440 91),(R u91 Z1440 91)⟩,⟨(R u43 Z2210 43),Z6678,(R u43 Z2210 43),(R u43 Z2210 43)⟩,⟨Z3242,Z7468,Z3242,Z3242⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3569,(R Z7777 u30 30),(R u65 Z71 65)⟩,⟨Z997,Z4777,Z997,Z997⟩,⟨(R Z1675 u80 80),Z5599,(R Z1675 u80 80),(R Z1675 u80 80)⟩,⟨(R Z2483 u80 80),Z6997,(R Z2483 u80 80),(R Z2483 u80 80)⟩⟩,⟨⟨Z285,Z3826,Z285,Z285⟩,⟨(R u87 Z1175 87),Z4930,(R u87 Z1175 87),(R u87 Z1175 87)⟩,⟨Z1887,Z5795,Z1887,Z1887⟩,⟨(R (R (R Z2676 u84 84) u120 120) u124 124),(R (R Z7295 u16 16) u80 80),(R (R (R Z2676 u84 84) u120 120) u124 124),(R (R (R Z2676 u84 84) u120 120) u124 124)⟩⟩,⟨⟨(R u65 Z440 65),Z4092,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1337,(R Z5200 u84 84),Z1337,Z1337⟩,⟨(R u56 Z2057 56),Z6294,(R u56 Z2057 56),(R u56 Z2057 56)⟩,⟨Z2942,(R (R Z7374 u16 16) u80 80),Z2942,Z2942⟩⟩,⟨⟨(R u109 Z659 109),Z4529,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1509,(R Z5364 u84 84),Z1509,Z1509⟩,⟨(R u107 Z2233 107),(R (R Z6773 u16 16) u80 80),(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z3321,Z7568,Z3321,Z3321⟩⟩⟩,⟨⟨⟨Z141,Z3620,(R Z7838 u58 58),Z141⟩,⟨(R Z1064 u23 23),Z4803,(R Z1064 u23 23),(R Z1064 u23 23)⟩,⟨Z1756,Z5624,Z1756,Z1756⟩,⟨(R u113 Z2512 113),(R (R Z7056 u16 16) u80 80),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R Z323 u23 23),Z3868,(R Z323 u23 23),(R Z323 u23 23)⟩,⟨(R u87 Z1192 87),Z4956,(R u87 Z1192 87),(R u87 Z1192 87)⟩,⟨Z1953,Z5990,Z1953,Z1953⟩,⟨(R u113 Z2726 113),(R (R Z7316 u16 16) u80 80),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z495,Z4228,Z495,Z495⟩,⟨Z1353,Z5239,Z1353,Z1353⟩,⟨Z2080,(R Z6394 u58 58),Z2080,Z2080⟩,⟨(R u107 (R u91 Z3044 91) 107),(R (R (R Z7394 u16 16) u64 64) u80 80),(R u107 (R u91 Z3044 91) 107),(R u107 (R u91 Z3044 91) 107)⟩⟩,⟨⟨Z761,Z4565,Z761,Z761⟩,⟨Z1572,(R Z5389 u84 84),Z1572,Z1572⟩,⟨(R u60 (R u43 Z2250 43) 60),Z6824,(R u60 (R u43 Z2250 43) 60),(R u60 (R u43 Z2250 43) 60)⟩,⟨Z3392,(R Z7625 u58 58),Z3392,Z3392⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3464,(R Z7680 u58 58),(R u65 Z24 65)⟩,⟨Z906,Z4656,Z906,Z906⟩,⟨(R u91 Z1611 91),Z5455,(R u91 Z1611 91),(R u91 Z1611 91)⟩,⟨(R u109 Z2317 109),(R (R Z6927 u16 16) u80 80),(R u109 Z2317 109),(R u109 Z2317 109)⟩⟩,⟨⟨(R Z192 u84 84),Z3683,(R Z192 u84 84),(R Z192 u84 84)⟩,⟨Z1111,Z4854,Z1111,Z1111⟩,⟨Z1833,Z5724,Z1833,Z1833⟩,⟨(R u113 Z2552 113),(R (R Z7178 u16 16) u80 80),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z357,Z3998,Z357,Z357⟩,⟨(R u87 Z1229 87),Z5007,(R u87 Z1229 87),(R u87 Z1229 87)⟩,⟨Z1992,Z6202,Z1992,Z1992⟩,⟨(R u56 Z2790 56),(R (R Z7340 u16 16) u80 80),(R u56 Z2790 56),(R u56 Z2790 56)⟩⟩,⟨⟨(R u107 Z551 107),Z4334,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R u91 Z1412 91),Z5280,(R u91 Z1412 91),(R u91 Z1412 91)⟩,⟨(R u109 (R u107 Z2141 107) 109),(R Z6582 u30 30),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨(R (R u62 (R (R Z3179 u46 46) u58 58) 62) u64 64),(R Z7442 u58 58),(R (R u62 (R (R Z3179 u46 46) u58 58) 62) u64 64),(R (R u62 (R (R Z3179 u46 46) u58 58) 62) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3524,(R (R Z7739 u30 30) u58 58),(R u1 Z42 1)⟩,⟨(R Z960 u27 27),Z4743,(R Z960 u27 27),(R Z960 u27 27)⟩,⟨Z1653,Z5480,Z1653,Z1653⟩,⟨(R u109 (R u107 Z2409 107) 109),(R Z6962 u30 30),(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩⟩,⟨⟨Z247,Z3756,Z247,Z247⟩,⟨Z1136,Z4884,Z1136,Z1136⟩,⟨Z1873,Z5762,Z1873,Z1873⟩,⟨(R u113 Z2614 113),Z7253,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z392,Z4070,Z392,Z392⟩,⟨Z1305,Z5035,Z1305,Z1305⟩,⟨Z2044,(R (R (R Z6259 u16 16) u30 30) u80 80),Z2044,Z2044⟩,⟨(R u56 Z2853 56),(R (R (R Z7362 u16 16) u30 30) u80 80),(R u56 Z2853 56),(R u56 Z2853 56)⟩⟩,⟨⟨(R Z613 u80 80),Z4450,(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R (R Z1465 u84 84) u124 124),(R Z5321 u84 84),(R (R Z1465 u84 84) u124 124),(R (R Z1465 u84 84) u124 124)⟩,⟨(R u43 Z2216 43),(R Z6697 u64 64),(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨Z3260,(R Z7482 u64 64),Z3260,Z3260⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3591,(R (R Z7785 u30 30) u58 58),(R u1 Z91 1)⟩,⟨Z1001,(R Z4784 u84 84),Z1001,Z1001⟩,⟨(R u49 (R u1 Z1688 1) 49),Z5603,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u49 Z2490 49),(R Z7003 u30 30),(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨(R Z294 u78 78),Z3830,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R u87 Z1179 87),(R Z4937 u84 84),(R u87 Z1179 87),(R u87 Z1179 87)⟩,⟨(R u45 Z1892 45),Z5806,(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R u49 Z2688 49),(R (R Z7299 u16 16) u80 80),(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨(R u14 Z460 14),Z4102,(R u14 Z460 14),(R u14 Z460 14)⟩,⟨Z1341,Z5209,Z1341,Z1341⟩,⟨(R u56 Z2061 56),Z6318,(R u56 Z2061 56),(R u56 Z2061 56)⟩,⟨(R (R Z2994 u124 124) u126 126),(R (R Z7379 u16 16) u80 80),(R (R Z2994 u124 124) u126 126),(R (R Z2994 u124 124) u126 126)⟩⟩,⟨⟨(R Z665 u78 78),Z4534,(R Z665 u78 78),(R Z665 u78 78)⟩,⟨Z1515,(R Z5368 u84 84),Z1515,Z1515⟩,⟨(R u107 Z2238 107),(R (R (R Z6778 u16 16) u64 64) u80 80),(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨Z3327,(R Z7588 u30 30),Z3327,Z3327⟩⟩⟩,⟨⟨⟨Z160,Z3639,(R (R Z7848 u58 58) u64 64),Z160⟩,⟨(R u87 Z1070 87),Z4807,(R u87 Z1070 87),(R u87 Z1070 87)⟩,⟨Z1771,Z5631,Z1771,Z1771⟩,⟨(R u113 Z2516 113),(R (R Z7062 u16 16) u80 80),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z331,Z3876,Z331,Z331⟩,⟨(R u87 Z1196 87),Z4960,(R u87 Z1196 87),(R u87 Z1196 87)⟩,⟨(R Z1964 u46 46),Z6085,(R Z1964 u46 46),(R Z1964 u46 46)⟩,⟨(R u62 (R u56 Z2745 56) 62),(R (R Z7320 u16 16) u80 80),(R u62 (R u56 Z2745 56) 62),(R u62 (R u56 Z2745 56) 62)⟩⟩,⟨⟨Z505,Z4236,Z505,Z505⟩,⟨Z1357,Z5246,Z1357,Z1357⟩,⟨Z2088,(R Z6486 u58 58),Z2088,Z2088⟩,⟨(R (R u60 (R Z3075 u58 58) 60) u64 64),Z7399,(R (R u60 (R Z3075 u58 58) 60) u64 64),(R (R u60 (R Z3075 u58 58) 60) u64 64)⟩⟩,⟨⟨(R Z775 u80 80),Z4569,(R Z775 u80 80),(R Z775 u80 80)⟩,⟨Z1588,(R Z5396 u84 84),Z1588,Z1588⟩,⟨(R u107 Z2270 107),(R Z6851 u30 30),(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨Z3397,Z7633,Z3397,Z3397⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3489,Z7693,(R u65 Z28 65)⟩,⟨Z927,Z4689,Z927,Z927⟩,⟨(R u91 (R u87 Z1615 87) 91),Z5459,(R u91 (R u87 Z1615 87) 91),(R u91 (R u87 Z1615 87) 91)⟩,⟨(R u109 Z2324 109),(R (R (R Z6931 u16 16) u64 64) u80 80),(R u109 Z2324 109),(R u109 Z2324 109)⟩⟩,⟨⟨(R u1 Z201 1),Z3707,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1123,Z4861,Z1123,Z1123⟩,⟨Z1850,Z5731,Z1850,Z1850⟩,⟨(R u113 Z2556 113),(R (R (R Z7186 u16 16) u58 58) u80 80),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z365,Z4012,Z365,Z365⟩,⟨(R (R Z1253 u84 84) u120 120),Z5014,(R (R Z1253 u84 84) u120 120),(R (R Z1253 u84 84) u120 120)⟩,⟨Z1996,Z6222,Z1996,Z1996⟩,⟨(R u87 Z2828 87),(R (R (R Z7344 u16 16) u30 30) u80 80),(R u87 Z2828 87),(R u87 Z2828 87)⟩⟩,⟨⟨(R u107 (R u91 Z558 91) 107),Z4344,(R u107 (R u91 Z558 91) 107),(R u107 (R u91 Z558 91) 107)⟩,⟨Z1427,Z5291,Z1427,Z1427⟩,⟨(R (R Z2178 u46 46) u58 58),(R (R Z6598 u30 30) u64 64),(R (R Z2178 u46 46) u58 58),(R (R Z2178 u46 46) u58 58)⟩,⟨Z3211,Z7449,Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3545,Z7759,(R u65 Z63 65)⟩,⟨(R u91 Z982 91),Z4750,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨Z1660,Z5487,Z1660,Z1660⟩,⟨Z2435,Z6972,Z2435,Z2435⟩⟩,⟨⟨(R u14 Z262 14),Z3761,(R u14 Z262 14),(R u14 Z262 14)⟩,⟨Z1140,Z4897,Z1140,Z1140⟩,⟨Z1877,Z5769,Z1877,Z1877⟩,⟨Z2628,(R (R Z7263 u30 30) u58 58),Z2628,Z2628⟩⟩,⟨⟨(R Z401 u80 80),Z4081,(R Z401 u80 80),(R Z401 u80 80)⟩,⟨Z1315,Z5042,Z1315,Z1315⟩,⟨Z2049,(R (R Z6277 u16 16) u80 80),Z2049,Z2049⟩,⟨(R (R u56 Z2862 56) u64 64),(R (R (R Z7366 u16 16) u30 30) u80 80),(R (R u56 Z2862 56) u64 64),(R (R u56 Z2862 56) u64 64)⟩⟩,⟨⟨(R Z617 u80 80),Z4513,(R Z617 u80 80),(R Z617 u80 80)⟩,⟨(R Z1490 u30 30),(R Z5342 u84 84),(R Z1490 u30 30),(R Z1490 u30 30)⟩,⟨(R u43 Z2222 43),Z6724,(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨Z3300,Z7502,Z3300,Z3300⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3609,(R (R Z7790 u30 30) u64 64),(R u65 Z116 65)⟩,⟨Z1005,(R Z4790 u84 84),Z1005,Z1005⟩,⟨(R u113 (R u65 Z1723 65) 113),Z5610,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u49 Z2499 49),(R (R Z7007 u30 30) u58 58),(R u49 Z2499 49),(R u49 Z2499 49)⟩⟩,⟨⟨(R Z298 u78 78),Z3858,(R Z298 u78 78),(R Z298 u78 78)⟩,⟨(R u87 Z1184 87),(R Z4943 u84 84),(R u87 Z1184 87),(R u87 Z1184 87)⟩,⟨(R u109 Z1918 109),Z5827,(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R u113 Z2708 113),(R (R (R Z7305 u16 16) u58 58) u80 80),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u14 Z471 14),(R Z4192 u84 84),(R u14 Z471 14),(R u14 Z471 14)⟩,⟨Z1345,Z5214,Z1345,Z1345⟩,⟨(R u56 Z2065 56),(R Z6342 u58 58),(R u56 Z2065 56),(R u56 Z2065 56)⟩,⟨(R (R Z2998 u124 124) u126 126),(R (R (R Z7386 u16 16) u58 58) u80 80),(R (R Z2998 u124 124) u126 126),(R (R Z2998 u124 124) u126 126)⟩⟩,⟨⟨(R (R (R (R u14 Z695 14) u16 16) u30 30) u46 46),Z4556,(R (R (R (R u14 Z695 14) u16 16) u30 30) u46 46),(R (R (R (R u14 Z695 14) u16 16) u30 30) u46 46)⟩,⟨Z1546,(R Z5375 u84 84),Z1546,Z1546⟩,⟨Z2242,(R Z6784 u30 30),Z2242,Z2242⟩,⟨Z3351,(R Z7599 u30 30),Z3351,Z3351⟩⟩⟩,⟨⟨⟨Z167,Z3656,Z167,Z167⟩,⟨(R u87 Z1082 87),Z4828,(R u87 Z1082 87),(R u87 Z1082 87)⟩,⟨Z1776,Z5642,Z1776,Z1776⟩,⟨(R u113 Z2520 113),(R (R (R Z7067 u16 16) u64 64) u80 80),(R u113 Z2520 113),(R u113 Z2520 113)⟩⟩,⟨⟨Z335,Z3880,Z335,Z335⟩,⟨(R u87 Z1200 87),Z4981,(R u87 Z1200 87),(R u87 Z1200 87)⟩,⟨(R Z1969 u46 46),Z6102,(R Z1969 u46 46),(R Z1969 u46 46)⟩,⟨(R u56 Z2750 56),(R (R Z7326 u16 16) u80 80),(R u56 Z2750 56),(R u56 Z2750 56)⟩⟩,⟨⟨(R Z510 u78 78),(R Z4254 u84 84),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨(R u91 Z1390 91),Z5261,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2097,(R Z6526 u58 58),Z2097,Z2097⟩,⟨Z3105,Z7413,Z3105,Z3105⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4586,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u91 Z1599 91),(R Z5403 u84 84),(R u91 Z1599 91),(R u91 Z1599 91)⟩,⟨(R u107 Z2277 107),(R Z6877 u64 64),(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨Z3436,(R Z7643 u30 30),Z3436,Z3436⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3454,(R Z7654 u30 30),(R u1 Z8 1)⟩,⟨(R u113 (R u65 Z876 65) 113),Z4620,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u91 Z1604 91),Z5434,(R u91 Z1604 91),(R u91 Z1604 91)⟩,⟨(R u45 Z2310 45),(R (R Z6917 u16 16) u80 80),(R u45 Z2310 45),(R u45 Z2310 45)⟩⟩,⟨⟨Z180,Z3672,Z180,Z180⟩,⟨Z1098,Z4833,Z1098,Z1098⟩,⟨Z1782,Z5711,Z1782,Z1782⟩,⟨(R u49 Z2526 49),(R Z7139 u30 30),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z344,Z3885,Z344,Z344⟩,⟨(R u56 Z1216 56),Z4986,(R u56 Z1216 56),(R u56 Z1216 56)⟩,⟨Z1982,Z6158,Z1982,Z1982⟩,⟨(R (R Z2782 u120 120) u126 126),(R (R Z7333 u16 16) u80 80),(R (R Z2782 u120 120) u126 126),(R (R Z2782 u120 120) u126 126)⟩⟩,⟨⟨(R u43 Z521 43),(R Z4274 u84 84),(R u43 Z521 43),(R u43 Z521 43)⟩,⟨(R u91 Z1395 91),Z5269,(R u91 Z1395 91),(R u91 Z1395 91)⟩,⟨Z2102,Z6558,Z2102,Z2102⟩,⟨(R u45 Z3121 45),Z7424,(R u45 Z3121 45),(R u45 Z3121 45)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3500,(R Z7729 u64 64),(R u65 Z34 65)⟩,⟨(R Z932 u84 84),Z4734,(R Z932 u84 84),(R Z932 u84 84)⟩,⟨Z1630,Z5467,Z1630,Z1630⟩,⟨(R u109 Z2356 109),(R Z6937 u30 30),(R u109 Z2356 109),(R u109 Z2356 109)⟩⟩,⟨⟨(R u65 Z227 65),Z3715,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1128,Z4870,Z1128,Z1128⟩,⟨Z1862,Z5746,Z1862,Z1862⟩,⟨(R u49 Z2579 49),(R Z7225 u58 58),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R Z377 u16 16),Z4032,(R Z377 u16 16),(R Z377 u16 16)⟩,⟨(R u91 Z1281 91),Z5022,(R u91 Z1281 91),(R u91 Z1281 91)⟩,⟨Z2020,(R (R Z6244 u16 16) u80 80),Z2020,Z2020⟩,⟨(R Z2834 u120 120),(R (R Z7354 u16 16) u80 80),(R Z2834 u120 120),(R Z2834 u120 120)⟩⟩,⟨⟨(R Z588 u16 16),Z4432,(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R u60 Z1432 60),Z5306,(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨Z2204,Z6657,Z2204,Z2204⟩,⟨(R Z3236 u64 64),(R Z7458 u30 30),(R Z3236 u64 64),(R Z3236 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3560,(R (R Z7768 u58 58) u64 64),(R u65 Z68 65)⟩,⟨Z994,Z4774,Z994,Z994⟩,⟨(R Z1672 u80 80),Z5498,(R Z1672 u80 80),(R Z1672 u80 80)⟩,⟨Z2475,Z6988,Z2475,Z2475⟩⟩,⟨⟨Z276,Z3769,Z276,Z276⟩,⟨Z1145,Z4927,Z1145,Z1145⟩,⟨Z1884,Z5789,Z1884,Z1884⟩,⟨(R u56 Z2647 56),(R (R Z7292 u58 58) u64 64),(R u56 Z2647 56),(R u56 Z2647 56)⟩⟩,⟨⟨(R u1 Z414 1),Z4086,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1334,(R Z5197 u84 84),Z1334,Z1334⟩,⟨Z2054,(R (R (R Z6288 u16 16) u58 58) u80 80),Z2054,Z2054⟩,⟨(R u113 Z2924 113),(R (R Z7371 u16 16) u80 80),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨(R u45 (R u14 Z628 14) 45),Z4520,(R u45 (R u14 Z628 14) 45),(R u45 (R u14 Z628 14) 45)⟩,⟨Z1498,(R Z5347 u84 84),Z1498,Z1498⟩,⟨(R u107 Z2229 107),(R (R Z6769 u16 16) u80 80),(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨(R (R Z3315 u120 120) u124 124),(R Z7534 u30 30),(R (R Z3315 u120 120) u124 124),(R (R Z3315 u120 120) u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3617,(R Z7826 u64 64),(R u65 Z127 65)⟩,⟨Z1014,(R Z4798 u84 84),Z1014,Z1014⟩,⟨Z1753,Z5618,Z1753,Z1753⟩,⟨(R u113 Z2509 113),(R Z7032 u58 58),(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z309,Z3863,Z309,Z309⟩,⟨(R u87 Z1189 87),(R Z4951 u84 84),(R u87 Z1189 87),(R u87 Z1189 87)⟩,⟨Z1943,Z5899,Z1943,Z1943⟩,⟨(R u113 Z2719 113),(R (R Z7312 u16 16) u80 80),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u14 Z478 14),Z4216,(R u14 Z478 14),(R u14 Z478 14)⟩,⟨Z1350,Z5236,Z1350,Z1350⟩,⟨Z2076,Z6382,Z2076,Z2076⟩,⟨(R u107 Z3037 107),(R (R (R Z7391 u16 16) u64 64) u80 80),(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨(R Z747 u16 16),Z4562,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R (R Z1569 u78 78) u126 126),(R Z5383 u84 84),(R (R Z1569 u78 78) u126 126),(R (R Z1569 u78 78) u126 126)⟩,⟨(R u43 Z2247 43),Z6801,(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨Z3378,(R (R Z7604 u30 30) u64 64),Z3378,Z3378⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3460,(R (R Z7659 u30 30) u64 64),(R u65 Z21 65)⟩,⟨Z898,Z4648,Z898,Z898⟩,⟨Z1608,Z5438,Z1608,Z1608⟩,⟨(R u109 Z2314 109),(R (R (R Z6923 u16 16) u30 30) u80 80),(R u109 Z2314 109),(R u109 Z2314 109)⟩⟩,⟨⟨Z189,Z3679,Z189,Z189⟩,⟨Z1105,Z4851,Z1105,Z1105⟩,⟨(R u107 Z1818 107),Z5718,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u113 Z2549 113),(R (R Z7172 u58 58) u64 64),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z353,Z3976,Z353,Z353⟩,⟨(R u56 Z1220 56),Z5004,(R u56 Z1220 56),(R u56 Z1220 56)⟩,⟨Z1989,Z6178,Z1989,Z1989⟩,⟨(R (R Z2786 u120 120) u126 126),(R (R Z7337 u16 16) u80 80),(R (R Z2786 u120 120) u126 126),(R (R Z2786 u120 120) u126 126)⟩⟩,⟨⟨(R u107 Z545 107),(R Z4296 u84 84),(R u107 Z545 107),(R u107 Z545 107)⟩,⟨(R u91 Z1409 91),Z5276,(R u91 Z1409 91),(R u91 Z1409 91)⟩,⟨(R u109 (R u107 Z2129 107) 109),(R Z6574 u30 30),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨(R u109 Z3150 109),(R Z7432 u58 58),(R u109 Z3150 109),(R u109 Z3150 109)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3519,(R Z7736 u30 30),(R u1 Z39 1)⟩,⟨(R (R Z957 u23 23) u27 27),Z4740,(R (R Z957 u23 23) u27 27),(R (R Z957 u23 23) u27 27)⟩,⟨(R (R Z1650 u16 16) u64 64),Z5474,(R (R Z1650 u16 16) u64 64),(R (R Z1650 u16 16) u64 64)⟩,⟨(R u45 (R u43 Z2393 43) 45),(R Z6945 u64 64),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩⟩,⟨⟨(R u65 Z237 65),Z3735,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1132,Z4878,Z1132,Z1132⟩,⟨Z1867,Z5756,Z1867,Z1867⟩,⟨(R u113 Z2604 113),(R Z7237 u64 64),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z386,Z4062,Z386,Z386⟩,⟨Z1287,Z5029,Z1287,Z1287⟩,⟨Z2038,(R (R Z6254 u16 16) u80 80),Z2038,Z2038⟩,⟨(R u56 Z2846 56),(R (R Z7359 u16 16) u80 80),(R u56 Z2846 56),(R u56 Z2846 56)⟩⟩,⟨⟨Z599,Z4446,Z599,Z599⟩,⟨(R u91 Z1442 91),(R Z5318 u84 84),(R u91 Z1442 91),(R u91 Z1442 91)⟩,⟨(R u43 Z2212 43),(R Z6682 u58 58),(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨Z3244,Z7469,Z3244,Z3244⟩⟩⟩,⟨⟨⟨Z87,Z3570,(R Z7782 u30 30),Z87⟩,⟨Z998,Z4778,Z998,Z998⟩,⟨(R Z1676 u80 80),Z5600,(R Z1676 u80 80),(R Z1676 u80 80)⟩,⟨(R Z2484 u80 80),(R Z6999 u58 58),(R Z2484 u80 80),(R Z2484 u80 80)⟩⟩,⟨⟨Z286,Z3827,Z286,Z286⟩,⟨(R u87 Z1176 87),Z4931,(R u87 Z1176 87),(R u87 Z1176 87)⟩,⟨Z1888,Z5796,Z1888,Z1888⟩,⟨(R (R Z2677 u84 84) u120 120),(R (R Z7296 u16 16) u80 80),(R (R Z2677 u84 84) u120 120),(R (R Z2677 u84 84) u120 120)⟩⟩,⟨⟨(R u65 Z446 65),Z4096,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1338,(R Z5202 u84 84),Z1338,Z1338⟩,⟨Z2058,Z6306,Z2058,Z2058⟩,⟨Z2982,(R (R (R Z7375 u16 16) u58 58) u80 80),Z2982,Z2982⟩⟩,⟨⟨(R u109 Z660 109),Z4530,(R u109 Z660 109),(R u109 Z660 109)⟩,⟨Z1510,(R Z5365 u84 84),Z1510,Z1510⟩,⟨(R u107 Z2234 107),(R (R Z6774 u16 16) u80 80),(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨Z3322,(R Z7569 u30 30),Z3322,Z3322⟩⟩⟩,⟨⟨⟨Z151,Z3632,(R Z7839 u64 64),Z151⟩,⟨(R Z1065 u23 23),Z4804,(R Z1065 u23 23),(R Z1065 u23 23)⟩,⟨Z1768,Z5625,Z1768,Z1768⟩,⟨(R u113 Z2513 113),(R (R Z7058 u16 16) u80 80),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z328,Z3873,Z328,Z328⟩,⟨(R u87 Z1193 87),Z4957,(R u87 Z1193 87),(R u87 Z1193 87)⟩,⟨Z1955,(R Z5994 u30 30),Z1955,Z1955⟩,⟨Z2731,(R (R Z7317 u16 16) u80 80),Z2731,Z2731⟩⟩,⟨⟨Z499,Z4230,Z499,Z499⟩,⟨Z1354,Z5240,Z1354,Z1354⟩,⟨Z2082,(R Z6448 u64 64),Z2082,Z2082⟩,⟨(R u107 (R u91 Z3045 91) 107),(R (R (R Z7395 u16 16) u58 58) u80 80),(R u107 (R u91 Z3045 91) 107),(R u107 (R u91 Z3045 91) 107)⟩⟩,⟨⟨(R Z772 u80 80),Z4566,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨Z1575,(R Z5390 u84 84),Z1575,Z1575⟩,⟨(R u43 Z2251 43),(R Z6839 u30 30),(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨Z3393,(R Z7628 u58 58),Z3393,Z3393⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3465,(R Z7681 u64 64),(R u65 Z25 65)⟩,⟨Z907,Z4672,Z907,Z907⟩,⟨(R u87 Z1612 87),Z5456,(R u87 Z1612 87),(R u87 Z1612 87)⟩,⟨(R u109 Z2320 109),(R (R Z6928 u16 16) u80 80),(R u109 Z2320 109),(R u109 Z2320 109)⟩⟩,⟨⟨(R Z193 u84 84),Z3684,(R Z193 u84 84),(R Z193 u84 84)⟩,⟨Z1114,Z4858,Z1114,Z1114⟩,⟨Z1837,Z5725,Z1837,Z1837⟩,⟨(R u113 Z2553 113),(R (R (R Z7179 u16 16) u30 30) u80 80),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z359,Z4000,Z359,Z359⟩,⟨(R u87 Z1230 87),Z5011,(R u87 Z1230 87),(R u87 Z1230 87)⟩,⟨Z1993,Z6206,Z1993,Z1993⟩,⟨(R u56 Z2793 56),(R (R (R Z7341 u16 16) u58 58) u80 80),(R u56 Z2793 56),(R u56 Z2793 56)⟩⟩,⟨⟨(R u107 (R u91 Z554 91) 107),Z4336,(R u107 (R u91 Z554 91) 107),(R u107 (R u91 Z554 91) 107)⟩,⟨Z1413,Z5284,Z1413,Z1413⟩,⟨Z2155,(R Z6586 u30 30),Z2155,Z2155⟩,⟨(R (R u62 (R (R (R Z3181 u30 30) u46 46) u58 58) 62) u64 64),(R Z7443 u64 64),(R (R u62 (R (R (R Z3181 u30 30) u46 46) u58 58) 62) u64 64),(R (R u62 (R (R (R Z3181 u30 30) u46 46) u58 58) 62) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3525,(R (R Z7740 u30 30) u64 64),(R u1 Z43 1)⟩,⟨(R (R Z962 u23 23) u27 27),Z4744,(R (R Z962 u23 23) u27 27),(R (R Z962 u23 23) u27 27)⟩,⟨Z1655,Z5481,Z1655,Z1655⟩,⟨(R u109 (R u107 Z2419 107) 109),Z6967,(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩⟩,⟨⟨(R u14 Z249 14),Z3758,(R u14 Z249 14),(R u14 Z249 14)⟩,⟨Z1137,Z4888,Z1137,Z1137⟩,⟨Z1874,Z5763,Z1874,Z1874⟩,⟨(R u113 Z2616 113),(R Z7255 u58 58),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z395,Z4072,Z395,Z395⟩,⟨Z1307,Z5036,Z1307,Z1307⟩,⟨Z2046,(R (R (R Z6260 u16 16) u30 30) u80 80),Z2046,Z2046⟩,⟨(R u56 Z2856 56),(R (R (R Z7363 u16 16) u30 30) u80 80),(R u56 Z2856 56),(R u56 Z2856 56)⟩⟩,⟨⟨(R Z614 u80 80),Z4452,(R Z614 u80 80),(R Z614 u80 80)⟩,⟨Z1466,(R Z5322 u84 84),Z1466,Z1466⟩,⟨(R u43 Z2217 43),(R Z6702 u58 58),(R u43 Z2217 43),(R u43 Z2217 43)⟩,⟨Z3261,(R Z7484 u58 58),Z3261,Z3261⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3595,(R (R Z7786 u30 30) u64 64),(R u1 Z92 1)⟩,⟨Z1002,(R Z4786 u84 84),Z1002,Z1002⟩,⟨(R u49 (R u1 Z1697 1) 49),Z5607,(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,⟨(R u49 Z2491 49),(R Z7004 u30 30),(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨(R Z295 u78 78),Z3831,(R Z295 u78 78),(R Z295 u78 78)⟩,⟨(R u87 Z1180 87),(R Z4939 u84 84),(R u87 Z1180 87),(R u87 Z1180 87)⟩,⟨(R u45 Z1904 45),Z5810,(R u45 Z1904 45),(R u45 Z1904 45)⟩,⟨(R u49 Z2694 49),(R (R Z7301 u16 16) u80 80),(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨(R u14 Z465 14),Z4104,(R u14 Z465 14),(R u14 Z465 14)⟩,⟨Z1342,Z5211,Z1342,Z1342⟩,⟨Z2062,Z6330,Z2062,Z2062⟩,⟨(R (R Z2995 u124 124) u126 126),(R (R (R Z7381 u16 16) u58 58) u80 80),(R (R Z2995 u124 124) u126 126),(R (R Z2995 u124 124) u126 126)⟩⟩,⟨⟨(R u14 Z676 14),Z4536,(R u14 Z676 14),(R u14 Z676 14)⟩,⟨Z1516,(R Z5372 u84 84),Z1516,Z1516⟩,⟨(R u107 Z2239 107),Z6779,(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨Z3328,Z7592,Z3328,Z3328⟩⟩⟩,⟨⟨⟨Z161,Z3641,(R (R Z7851 u58 58) u64 64),Z161⟩,⟨(R u87 Z1071 87),Z4808,(R u87 Z1071 87),(R u87 Z1071 87)⟩,⟨Z1772,Z5632,Z1772,Z1772⟩,⟨(R u113 Z2517 113),(R (R Z7063 u16 16) u80 80),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R u87 Z332 87),Z3877,(R u87 Z332 87),(R u87 Z332 87)⟩,⟨(R u87 Z1197 87),Z4961,(R u87 Z1197 87),(R u87 Z1197 87)⟩,⟨(R Z1965 u46 46),Z6086,(R Z1965 u46 46),(R Z1965 u46 46)⟩,⟨(R u56 Z2746 56),(R (R Z7322 u16 16) u80 80),(R u56 Z2746 56),(R u56 Z2746 56)⟩⟩,⟨⟨(R Z506 u78 78),Z4249,(R Z506 u78 78),(R Z506 u78 78)⟩,⟨Z1358,Z5258,Z1358,Z1358⟩,⟨Z2090,Z6494,Z2090,Z2090⟩,⟨(R u60 (R Z3076 u58 58) 60),Z7401,(R u60 (R Z3076 u58 58) 60),(R u60 (R Z3076 u58 58) 60)⟩⟩,⟨⟨Z776,Z4570,Z776,Z776⟩,⟨(R (R Z1593 u23 23) u27 27),(R Z5397 u84 84),(R (R Z1593 u23 23) u27 27),(R (R Z1593 u23 23) u27 27)⟩,⟨(R u107 Z2272 107),(R (R Z6854 u30 30) u58 58),(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨Z3399,Z7639,Z3399,Z3399⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3491,(R Z7695 u58 58),(R u65 Z29 65)⟩,⟨Z928,Z4691,Z928,Z928⟩,⟨(R u91 (R u87 Z1616 87) 91),Z5463,(R u91 (R u87 Z1616 87) 91),(R u91 (R u87 Z1616 87) 91)⟩,⟨(R u109 Z2325 109),Z6933,(R u109 Z2325 109),(R u109 Z2325 109)⟩⟩,⟨⟨(R u1 Z206 1),Z3708,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1124,Z4862,Z1124,Z1124⟩,⟨Z1853,Z5732,Z1853,Z1853⟩,⟨(R u113 Z2557 113),(R (R (R Z7187 u16 16) u64 64) u80 80),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z369,Z4016,Z369,Z369⟩,⟨Z1254,Z5015,Z1254,Z1254⟩,⟨Z1999,(R Z6226 u58 58),Z1999,Z1999⟩,⟨(R u87 Z2829 87),(R (R Z7349 u16 16) u80 80),(R u87 Z2829 87),(R u87 Z2829 87)⟩⟩,⟨⟨Z565,Z4350,Z565,Z565⟩,⟨(R u60 Z1428 60),Z5292,(R u60 Z1428 60),(R u60 Z1428 60)⟩,⟨Z2197,Z6614,Z2197,Z2197⟩,⟨Z3224,(R Z7451 u58 58),Z3224,Z3224⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3546,(R Z7761 u58 58),(R u65 Z64 65)⟩,⟨Z990,(R Z4768 u84 84),Z990,Z990⟩,⟨Z1662,Z5488,Z1662,Z1662⟩,⟨(R (R Z2456 u46 46) u64 64),(R Z6973 u30 30),(R (R Z2456 u46 46) u64 64),(R (R Z2456 u46 46) u64 64)⟩⟩,⟨⟨Z263,Z3762,Z263,Z263⟩,⟨Z1141,(R Z4921 u84 84),Z1141,Z1141⟩,⟨Z1879,Z5773,Z1879,Z1879⟩,⟨(R u60 (R u56 Z2639 56) 60),(R (R Z7264 u30 30) u64 64),(R u60 (R u56 Z2639 56) 60),(R u60 (R u56 Z2639 56) 60)⟩⟩,⟨⟨Z402,Z4082,Z402,Z402⟩,⟨Z1321,Z5046,Z1321,Z1321⟩,⟨Z2050,(R (R Z6278 u16 16) u80 80),Z2050,Z2050⟩,⟨(R (R u56 Z2864 56) u64 64),(R (R (R Z7367 u16 16) u30 30) u80 80),(R (R u56 Z2864 56) u64 64),(R (R u56 Z2864 56) u64 64)⟩⟩,⟨⟨Z618,Z4514,Z618,Z618⟩,⟨(R Z1491 u30 30),(R Z5343 u84 84),(R Z1491 u30 30),(R Z1491 u30 30)⟩,⟨(R u43 Z2223 43),(R (R Z6732 u16 16) u80 80),(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨(R (R (R Z3311 u120 120) u124 124) u126 126),Z7507,(R (R (R Z3311 u120 120) u124 124) u126 126),(R (R (R Z3311 u120 120) u124 124) u126 126)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3613,(R (R Z7792 u30 30) u58 58),(R u65 Z117 65)⟩,⟨Z1006,(R Z4791 u84 84),Z1006,Z1006⟩,⟨Z1731,Z5611,Z1731,Z1731⟩,⟨(R u49 Z2505 49),(R (R Z7008 u30 30) u64 64),(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨(R Z299 u78 78),Z3859,(R Z299 u78 78),(R Z299 u78 78)⟩,⟨(R u87 Z1185 87),(R Z4944 u84 84),(R u87 Z1185 87),(R u87 Z1185 87)⟩,⟨(R u109 Z1924 109),Z5831,(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨(R u113 Z2712 113),(R (R (R Z7306 u16 16) u64 64) u80 80),(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨(R u14 Z472 14),Z4204,(R u14 Z472 14),(R u14 Z472 14)⟩,⟨Z1346,Z5215,Z1346,Z1346⟩,⟨(R u56 Z2066 56),(R Z6348 u64 64),(R u56 Z2066 56),(R u56 Z2066 56)⟩,⟨Z2999,(R (R (R Z7387 u16 16) u64 64) u80 80),Z2999,Z2999⟩⟩,⟨⟨(R (R (R u14 Z696 14) u30 30) u46 46),Z4557,(R (R (R u14 Z696 14) u30 30) u46 46),(R (R (R u14 Z696 14) u30 30) u46 46)⟩,⟨Z1547,(R Z5376 u84 84),Z1547,Z1547⟩,⟨(R u43 Z2243 43),Z6786,(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨Z3352,(R Z7600 u30 30),Z3352,Z3352⟩⟩⟩,⟨⟨⟨Z172,Z3658,Z172,Z172⟩,⟨(R u87 Z1083 87),Z4829,(R u87 Z1083 87),(R u87 Z1083 87)⟩,⟨Z1778,Z5646,Z1778,Z1778⟩,⟨(R u113 Z2521 113),(R Z7073 u30 30),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R u87 Z336 87),Z3881,(R u87 Z336 87),(R u87 Z336 87)⟩,⟨Z1201,Z4982,Z1201,Z1201⟩,⟨Z1972,(R (R Z6106 u16 16) u80 80),Z1972,Z1972⟩,⟨(R u62 Z2754 62),(R (R Z7328 u16 16) u80 80),(R u62 Z2754 62),(R u62 Z2754 62)⟩⟩,⟨⟨(R Z511 u78 78),(R Z4256 u84 84),(R Z511 u78 78),(R Z511 u78 78)⟩,⟨(R u91 Z1391 91),Z5262,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R Z2098 u120 120),(R Z6534 u30 30),(R Z2098 u120 120),(R Z2098 u120 120)⟩,⟨(R u62 (R u45 Z3108 45) 62),(R Z7414 u30 30),(R u62 (R u45 Z3108 45) 62),(R u62 (R u45 Z3108 45) 62)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4588,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u87 Z1600 87),(R Z5407 u84 84),(R u87 Z1600 87),(R u87 Z1600 87)⟩,⟨(R Z2294 u124 124),(R (R Z6883 u58 58) u64 64),(R Z2294 u124 124),(R Z2294 u124 124)⟩,⟨Z3437,Z7647,Z3437,Z3437⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3455,(R Z7655 u30 30),(R u1 Z18 1)⟩,⟨Z883,Z4626,Z883,Z883⟩,⟨(R u91 Z1605 91),Z5435,(R u91 Z1605 91),(R u91 Z1605 91)⟩,⟨(R u45 Z2311 45),(R (R Z6919 u16 16) u80 80),(R u45 Z2311 45),(R u45 Z2311 45)⟩⟩,⟨⟨Z182,Z3674,Z182,Z182⟩,⟨Z1099,Z4837,Z1099,Z1099⟩,⟨Z1784,Z5712,Z1784,Z1784⟩,⟨(R u49 Z2528 49),(R Z7140 u30 30),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R u87 Z345 87),Z3886,(R u87 Z345 87),(R u87 Z345 87)⟩,⟨(R u56 Z1217 56),Z4990,(R u56 Z1217 56),(R u56 Z1217 56)⟩,⟨Z1985,(R Z6162 u58 58),Z1985,Z1985⟩,⟨(R Z2783 u120 120),(R (R (R Z7334 u16 16) u30 30) u80 80),(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨(R u43 Z525 43),(R Z4276 u84 84),(R u43 Z525 43),(R u43 Z525 43)⟩,⟨(R u91 Z1397 91),Z5270,(R u91 Z1397 91),(R u91 Z1397 91)⟩,⟨(R u45 (R u43 Z2103 43) 45),(R Z6562 u58 58),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨(R u109 Z3143 109),(R Z7425 u30 30),(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩⟩,⟨⟨⟨Z35,Z3501,(R (R Z7732 u58 58) u64 64),Z35⟩,⟨(R Z933 u84 84),(R Z4735 u84 84),(R Z933 u84 84),(R Z933 u84 84)⟩,⟨(R (R Z1647 u30 30) u64 64),Z5468,(R (R Z1647 u30 30) u64 64),(R (R Z1647 u30 30) u64 64)⟩,⟨(R u109 Z2357 109),Z6939,(R u109 Z2357 109),(R u109 Z2357 109)⟩⟩,⟨⟨(R u65 Z231 65),Z3716,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1129,Z4871,Z1129,Z1129⟩,⟨Z1863,Z5753,Z1863,Z1863⟩,⟨(R u49 Z2588 49),Z7227,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R Z378 u16 16),Z4046,(R Z378 u16 16),(R Z378 u16 16)⟩,⟨(R u91 Z1283 91),Z5023,(R u91 Z1283 91),(R u91 Z1283 91)⟩,⟨Z2021,(R (R Z6246 u16 16) u80 80),Z2021,Z2021⟩,⟨(R u56 Z2841 56),(R (R Z7356 u16 16) u80 80),(R u56 Z2841 56),(R u56 Z2841 56)⟩⟩,⟨⟨Z589,Z4436,Z589,Z589⟩,⟨(R u60 Z1433 60),(R Z5314 u84 84),(R u60 Z1433 60),(R u60 Z1433 60)⟩,⟨Z2205,(R Z6669 u64 64),Z2205,Z2205⟩,⟨Z3238,(R (R Z7459 u30 30) u58 58),Z3238,Z3238⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3564,(R Z7773 u30 30),(R u65 Z69 65)⟩,⟨Z995,Z4775,Z995,Z995⟩,⟨Z1673,Z5502,Z1673,Z1673⟩,⟨Z2478,(R Z6990 u58 58),Z2478,Z2478⟩⟩,⟨⟨Z277,Z3773,Z277,Z277⟩,⟨Z1146,Z4928,Z1146,Z1146⟩,⟨Z1885,Z5790,Z1885,Z1885⟩,⟨(R u60 Z2648 60),(R (R Z7293 u16 16) u80 80),(R u60 Z2648 60),(R u60 Z2648 60)⟩⟩,⟨⟨(R u65 Z434 65),Z4087,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1335,(R Z5198 u84 84),Z1335,Z1335⟩,⟨(R u56 Z2055 56),(R (R (R Z6289 u16 16) u64 64) u80 80),(R u56 Z2055 56),(R u56 Z2055 56)⟩,⟨(R u113 Z2928 113),(R (R Z7372 u16 16) u80 80),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u45 Z634 45),Z4524,(R u45 Z634 45),(R u45 Z634 45)⟩,⟨Z1500,(R Z5351 u84 84),Z1500,Z1500⟩,⟨(R u107 Z2230 107),(R (R (R Z6770 u16 16) u30 30) u80 80),(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R (R (R Z3316 u120 120) u124 124) u126 126),(R Z7536 u30 30),(R (R (R Z3316 u120 120) u124 124) u126 126),(R (R (R Z3316 u120 120) u124 124) u126 126)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3618,Z7833,(R u65 Z130 65)⟩,⟨Z1042,Z4800,Z1042,Z1042⟩,⟨Z1754,Z5619,Z1754,Z1754⟩,⟨(R u113 Z2510 113),(R Z7033 u64 64),(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z315,Z3864,Z315,Z315⟩,⟨(R u87 Z1190 87),Z4953,(R u87 Z1190 87),(R u87 Z1190 87)⟩,⟨Z1949,Z5923,Z1949,Z1949⟩,⟨(R u113 Z2720 113),(R (R Z7314 u16 16) u80 80),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z488,Z4220,Z488,Z488⟩,⟨Z1351,Z5237,Z1351,Z1351⟩,⟨Z2077,Z6386,Z2077,Z2077⟩,⟨(R u107 (R u91 Z3041 91) 107),(R (R Z7392 u16 16) u80 80),(R u107 (R u91 Z3041 91) 107),(R u107 (R u91 Z3041 91) 107)⟩⟩,⟨⟨(R Z748 u16 16),Z4563,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R (R Z1570 u78 78) u126 126),(R Z5384 u84 84),(R (R Z1570 u78 78) u126 126),(R (R Z1570 u78 78) u126 126)⟩,⟨(R u60 (R u43 Z2248 43) 60),Z6819,(R u60 (R u43 Z2248 43) 60),(R u60 (R u43 Z2248 43) 60)⟩,⟨Z3384,Z7612,Z3384,Z3384⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3462,Z7663,(R u65 Z22 65)⟩,⟨Z904,Z4650,Z904,Z904⟩,⟨(R u91 (R u87 Z1609 87) 91),Z5442,(R u91 (R u87 Z1609 87) 91),(R u91 (R u87 Z1609 87) 91)⟩,⟨(R u109 Z2315 109),(R (R Z6924 u16 16) u80 80),(R u109 Z2315 109),(R u109 Z2315 109)⟩⟩,⟨⟨(R Z190 u84 84),Z3680,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z1107,Z4852,Z1107,Z1107⟩,⟨(R u107 Z1819 107),Z5719,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u113 Z2550 113),(R (R Z7173 u16 16) u80 80),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z354,Z3984,Z354,Z354⟩,⟨(R u56 Z1221 56),Z5005,(R u56 Z1221 56),(R u56 Z1221 56)⟩,⟨Z1990,Z6194,Z1990,Z1990⟩,⟨Z2787,(R (R Z7338 u16 16) u80 80),Z2787,Z2787⟩⟩,⟨⟨(R u107 Z547 107),(R Z4312 u84 84),(R u107 Z547 107),(R u107 Z547 107)⟩,⟨(R u91 Z1410 91),Z5278,(R u91 Z1410 91),(R u91 Z1410 91)⟩,⟨(R u109 (R u107 Z2139 107) 109),(R Z6577 u30 30),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨(R u109 Z3151 109),(R Z7433 u64 64),(R u109 Z3151 109),(R u109 Z3151 109)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3521,(R Z7737 u30 30),(R u1 Z40 1)⟩,⟨(R (R Z958 u23 23) u27 27),Z4741,(R (R Z958 u23 23) u27 27),(R (R Z958 u23 23) u27 27)⟩,⟨(R (R (R Z1651 u16 16) u30 30) u64 64),Z5475,(R (R (R Z1651 u16 16) u30 30) u64 64),(R (R (R Z1651 u16 16) u30 30) u64 64)⟩,⟨(R u45 (R u43 Z2394 43) 45),(R Z6950 u30 30),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩⟩,⟨⟨(R u65 Z239 65),Z3739,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1134,Z4882,Z1134,Z1134⟩,⟨Z1869,Z5760,Z1869,Z1869⟩,⟨(R u113 Z2605 113),Z7244,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z389,Z4064,Z389,Z389⟩,⟨(R u91 Z1292 91),Z5030,(R u91 Z1292 91),(R u91 Z1292 91)⟩,⟨Z2041,(R (R (R Z6257 u16 16) u30 30) u80 80),Z2041,Z2041⟩,⟨(R u56 Z2847 56),(R (R (R Z7360 u16 16) u58 58) u80 80),(R u56 Z2847 56),(R u56 Z2847 56)⟩⟩,⟨⟨Z605,Z4447,Z605,Z605⟩,⟨(R u91 Z1445 91),(R Z5319 u84 84),(R u91 Z1445 91),(R u91 Z1445 91)⟩,⟨(R u43 Z2213 43),Z6690,(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨Z3246,Z7479,Z3246,Z3246⟩⟩⟩,⟨⟨⟨Z88,Z3581,(R Z7783 u30 30),Z88⟩,⟨Z999,Z4779,Z999,Z999⟩,⟨(R Z1677 u80 80),Z5601,(R Z1677 u80 80),(R Z1677 u80 80)⟩,⟨(R Z2485 u80 80),(R Z7000 u64 64),(R Z2485 u80 80),(R Z2485 u80 80)⟩⟩,⟨⟨Z289,Z3828,Z289,Z289⟩,⟨(R u87 Z1177 87),Z4932,(R u87 Z1177 87),(R u87 Z1177 87)⟩,⟨Z1889,Z5801,Z1889,Z1889⟩,⟨(R (R (R Z2679 u84 84) u120 120) u124 124),(R (R Z7297 u16 16) u80 80),(R (R (R Z2679 u84 84) u120 120) u124 124),(R (R (R Z2679 u84 84) u120 120) u124 124)⟩⟩,⟨⟨Z455,Z4098,Z455,Z455⟩,⟨Z1339,(R Z5203 u84 84),Z1339,Z1339⟩,⟨(R u56 Z2059 56),Z6310,(R u56 Z2059 56),(R u56 Z2059 56)⟩,⟨Z2992,(R (R (R Z7376 u16 16) u64 64) u80 80),Z2992,Z2992⟩⟩,⟨⟨(R u109 Z663 109),Z4531,(R u109 Z663 109),(R u109 Z663 109)⟩,⟨Z1513,(R Z5366 u84 84),Z1513,Z1513⟩,⟨(R u107 Z2235 107),(R (R Z6775 u16 16) u80 80),(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨Z3324,Z7574,Z3324,Z3324⟩⟩⟩,⟨⟨⟨Z158,Z3633,(R Z7841 u64 64),Z158⟩,⟨Z1067,Z4805,Z1067,Z1067⟩,⟨Z1769,Z5626,Z1769,Z1769⟩,⟨(R u113 Z2514 113),(R (R (R Z7059 u16 16) u30 30) u80 80),(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨(R u87 Z329 87),Z3874,(R u87 Z329 87),(R u87 Z329 87)⟩,⟨(R u87 Z1194 87),Z4958,(R u87 Z1194 87),(R u87 Z1194 87)⟩,⟨Z1956,(R Z6022 u58 58),Z1956,Z1956⟩,⟨Z2734,(R (R (R Z7318 u16 16) u58 58) u80 80),Z2734,Z2734⟩⟩,⟨⟨Z500,Z4232,Z500,Z500⟩,⟨Z1355,Z5241,Z1355,Z1355⟩,⟨Z2084,(R Z6458 u30 30),Z2084,Z2084⟩,⟨(R (R u60 (R Z3073 u58 58) 60) u64 64),(R (R (R Z7396 u16 16) u64 64) u80 80),(R (R u60 (R Z3073 u58 58) 60) u64 64),(R (R u60 (R Z3073 u58 58) 60) u64 64)⟩⟩,⟨⟨(R Z773 u80 80),Z4567,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨Z1576,(R Z5391 u84 84),Z1576,Z1576⟩,⟨(R u60 (R u43 Z2252 43) 60),Z6843,(R u60 (R u43 Z2252 43) 60),(R u60 (R u43 Z2252 43) 60)⟩,⟨Z3394,(R Z7629 u64 64),Z3394,Z3394⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3467,(R Z7683 u58 58),(R u65 Z26 65)⟩,⟨Z908,Z4674,Z908,Z908⟩,⟨(R u87 Z1613 87),Z5457,(R u87 Z1613 87),(R u87 Z1613 87)⟩,⟨(R u109 Z2322 109),(R (R Z6929 u16 16) u80 80),(R u109 Z2322 109),(R u109 Z2322 109)⟩⟩,⟨⟨(R u1 Z195 1),Z3686,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R Z1119 u30 30),Z4859,(R Z1119 u30 30),(R Z1119 u30 30)⟩,⟨Z1847,Z5726,Z1847,Z1847⟩,⟨(R u113 Z2554 113),(R (R Z7180 u16 16) u80 80),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z360,Z4008,Z360,Z360⟩,⟨(R u87 Z1235 87),Z5012,(R u87 Z1235 87),(R u87 Z1235 87)⟩,⟨Z1994,Z6214,Z1994,Z1994⟩,⟨(R u56 Z2795 56),(R (R (R Z7342 u16 16) u64 64) u80 80),(R u56 Z2795 56),(R u56 Z2795 56)⟩⟩,⟨⟨(R u107 Z556 107),Z4338,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1424,Z5286,Z1424,Z1424⟩,⟨(R (R Z2176 u46 46) u58 58),(R Z6590 u30 30),(R (R Z2176 u46 46) u58 58),(R (R Z2176 u46 46) u58 58)⟩,⟨(R (R u62 (R (R Z3182 u30 30) u46 46) 62) u64 64),(R Z7444 u30 30),(R (R u62 (R (R Z3182 u30 30) u46 46) 62) u64 64),(R (R u62 (R (R Z3182 u30 30) u46 46) 62) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3528,(R Z7747 u64 64),(R u1 Z45 1)⟩,⟨(R u91 (R u87 Z979 87) 91),Z4745,(R u91 (R u87 Z979 87) 91),(R u91 (R u87 Z979 87) 91)⟩,⟨Z1656,Z5482,Z1656,Z1656⟩,⟨(R u109 (R u107 Z2420 107) 109),(R Z6969 u58 58),(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩⟩,⟨⟨(R u14 Z258 14),Z3759,(R u14 Z258 14),(R u14 Z258 14)⟩,⟨Z1138,Z4889,Z1138,Z1138⟩,⟨Z1875,Z5767,Z1875,Z1875⟩,⟨(R u113 Z2617 113),(R Z7256 u64 64),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z398,Z4078,Z398,Z398⟩,⟨Z1309,Z5037,Z1309,Z1309⟩,⟨Z2047,(R (R Z6261 u16 16) u80 80),Z2047,Z2047⟩,⟨(R u56 Z2859 56),(R (R (R Z7364 u16 16) u30 30) u80 80),(R u56 Z2859 56),(R u56 Z2859 56)⟩⟩,⟨⟨Z615,Z4466,Z615,Z615⟩,⟨Z1477,(R Z5326 u84 84),Z1477,Z1477⟩,⟨(R u43 Z2218 43),(R Z6705 u64 64),(R u43 Z2218 43),(R u43 Z2218 43)⟩,⟨Z3262,(R Z7485 u64 64),Z3262,Z3262⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3606,(R Z7787 u30 30),(R u1 Z100 1)⟩,⟨Z1003,(R Z4788 u84 84),Z1003,Z1003⟩,⟨(R u113 (R u65 Z1714 65) 113),Z5608,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u49 Z2492 49),(R Z7005 u30 30),(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨Z296,Z3832,Z296,Z296⟩,⟨(R u87 Z1181 87),(R Z4941 u84 84),(R u87 Z1181 87),(R u87 Z1181 87)⟩,⟨(R u45 Z1905 45),Z5817,(R u45 Z1905 45),(R u45 Z1905 45)⟩,⟨(R u49 Z2699 49),(R (R Z7302 u16 16) u80 80),(R u49 Z2699 49),(R u49 Z2699 49)⟩⟩,⟨⟨(R u14 Z466 14),Z4118,(R u14 Z466 14),(R u14 Z466 14)⟩,⟨Z1343,Z5212,Z1343,Z1343⟩,⟨(R u56 Z2063 56),Z6334,(R u56 Z2063 56),(R u56 Z2063 56)⟩,⟨(R Z2996 u124 124),(R (R Z7383 u16 16) u80 80),(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨(R (R (R u14 Z693 14) u16 16) u46 46),Z4550,(R (R (R u14 Z693 14) u16 16) u46 46),(R (R (R u14 Z693 14) u16 16) u46 46)⟩,⟨Z1517,(R Z5373 u84 84),Z1517,Z1517⟩,⟨(R u107 Z2240 107),Z6781,(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨Z3337,Z7593,Z3337,Z3337⟩⟩⟩,⟨⟨⟨Z164,Z3653,Z164,Z164⟩,⟨Z1076,Z4812,Z1076,Z1076⟩,⟨Z1774,Z5637,Z1774,Z1774⟩,⟨(R u113 Z2518 113),(R (R Z7064 u16 16) u80 80),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z333,Z3878,Z333,Z333⟩,⟨(R u87 Z1198 87),Z4965,(R u87 Z1198 87),(R u87 Z1198 87)⟩,⟨(R Z1967 u46 46),Z6089,(R Z1967 u46 46),(R Z1967 u46 46)⟩,⟨(R u62 (R u56 Z2748 56) 62),(R (R (R Z7323 u16 16) u30 30) u80 80),(R u62 (R u56 Z2748 56) 62),(R u62 (R u56 Z2748 56) 62)⟩⟩,⟨⟨(R Z507 u78 78),Z4251,(R Z507 u78 78),(R Z507 u78 78)⟩,⟨Z1359,Z5259,Z1359,Z1359⟩,⟨Z2093,(R Z6498 u30 30),Z2093,Z2093⟩,⟨(R (R u60 Z3077 60) u64 64),Z7406,(R (R u60 Z3077 60) u64 64),(R (R u60 Z3077 60) u64 64)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4571,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R (R Z1594 u23 23) u27 27),(R Z5398 u84 84),(R (R Z1594 u23 23) u27 27),(R (R Z1594 u23 23) u27 27)⟩,⟨(R u107 Z2273 107),(R (R Z6855 u30 30) u64 64),(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨Z3433,(R Z7641 u58 58),Z3433,Z3433⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3495,(R Z7701 u30 30),(R u65 Z30 65)⟩,⟨Z929,Z4692,Z929,Z929⟩,⟨(R u91 Z1617 91),Z5464,(R u91 Z1617 91),(R u91 Z1617 91)⟩,⟨(R u109 Z2326 109),Z6934,(R u109 Z2326 109),(R u109 Z2326 109)⟩⟩,⟨⟨(R u65 Z221 65),Z3710,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1125,Z4863,Z1125,Z1125⟩,⟨Z1858,Z5733,Z1858,Z1858⟩,⟨(R u113 Z2558 113),Z7190,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z372,Z4020,Z372,Z372⟩,⟨(R Z1275 u27 27),Z5016,(R Z1275 u27 27),(R Z1275 u27 27)⟩,⟨Z2006,(R (R Z6234 u16 16) u80 80),Z2006,Z2006⟩,⟨Z2830,(R (R (R Z7351 u16 16) u58 58) u80 80),Z2830,Z2830⟩⟩,⟨⟨Z579,Z4352,Z579,Z579⟩,⟨(R u60 Z1429 60),Z5293,(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨Z2201,Z6618,Z2201,Z2201⟩,⟨(R Z3232 u64 64),(R Z7455 u30 30),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3553,(R Z7762 u64 64),(R u65 Z65 65)⟩,⟨Z991,Z4769,Z991,Z991⟩,⟨Z1664,Z5489,Z1664,Z1664⟩,⟨(R (R Z2457 u16 16) u46 46),Z6978,(R (R Z2457 u16 16) u46 46),(R (R Z2457 u16 16) u46 46)⟩⟩,⟨⟨(R u14 Z265 14),Z3763,(R u14 Z265 14),(R u14 Z265 14)⟩,⟨Z1142,Z4922,Z1142,Z1142⟩,⟨Z1880,Z5774,Z1880,Z1880⟩,⟨(R u56 Z2640 56),(R Z7281 u58 58),(R u56 Z2640 56),(R u56 Z2640 56)⟩⟩,⟨⟨(R Z403 u80 80),Z4083,(R Z403 u80 80),(R Z403 u80 80)⟩,⟨(R (R Z1330 u30 30) u58 58),Z5050,(R (R Z1330 u30 30) u58 58),(R (R Z1330 u30 30) u58 58)⟩,⟨Z2051,(R (R Z6282 u16 16) u80 80),Z2051,Z2051⟩,⟨(R (R u56 Z2865 56) u64 64),(R (R (R (R Z7368 u16 16) u30 30) u58 58) u80 80),(R (R u56 Z2865 56) u64 64),(R (R u56 Z2865 56) u64 64)⟩⟩,⟨⟨(R u45 (R u14 Z622 14) 45),Z4516,(R u45 (R u14 Z622 14) 45),(R u45 (R u14 Z622 14) 45)⟩,⟨Z1492,(R Z5344 u84 84),Z1492,Z1492⟩,⟨(R u43 Z2224 43),(R Z6739 u30 30),(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨(R (R (R Z3312 u120 120) u124 124) u126 126),Z7526,(R (R (R Z3312 u120 120) u124 124) u126 126),(R (R (R Z3312 u120 120) u124 124) u126 126)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3614,(R (R Z7793 u30 30) u64 64),(R u65 Z118 65)⟩,⟨Z1007,(R Z4792 u84 84),Z1007,Z1007⟩,⟨Z1742,Z5612,Z1742,Z1742⟩,⟨(R u113 Z2506 113),(R Z7021 u64 64),(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z300,Z3860,Z300,Z300⟩,⟨(R u87 Z1186 87),(R Z4945 u84 84),(R u87 Z1186 87),(R u87 Z1186 87)⟩,⟨(R u109 Z1925 109),Z5838,(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨(R u113 Z2713 113),(R (R Z7308 u16 16) u80 80),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z475,Z4210,Z475,Z475⟩,⟨Z1347,Z5216,Z1347,Z1347⟩,⟨Z2067,Z6362,Z2067,Z2067⟩,⟨(R u60 (R u43 Z3002 43) 60),(R (R Z7388 u16 16) u80 80),(R u60 (R u43 Z3002 43) 60),(R u60 (R u43 Z3002 43) 60)⟩⟩,⟨⟨(R (R (R (R u14 Z697 14) u16 16) u30 30) u46 46),Z4559,(R (R (R (R u14 Z697 14) u16 16) u30 30) u46 46),(R (R (R (R u14 Z697 14) u16 16) u30 30) u46 46)⟩,⟨Z1550,(R Z5377 u84 84),Z1550,Z1550⟩,⟨(R u43 Z2244 43),Z6788,(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨Z3353,(R Z7601 u30 30),Z3353,Z3353⟩⟩⟩,⟨⟨⟨Z174,Z3660,Z174,Z174⟩,⟨Z1093,Z4830,Z1093,Z1093⟩,⟨Z1779,Z5708,Z1779,Z1779⟩,⟨Z2522,(R Z7086 u30 30),Z2522,Z2522⟩⟩,⟨⟨(R u87 Z340 87),Z3882,(R u87 Z340 87),(R u87 Z340 87)⟩,⟨Z1212,Z4983,Z1212,Z1212⟩,⟨Z1975,Z6114,Z1975,Z1975⟩,⟨Z2770,(R (R (R Z7330 u16 16) u58 58) u80 80),Z2770,Z2770⟩⟩,⟨⟨Z512,(R Z4262 u84 84),Z512,Z512⟩,⟨(R u91 Z1392 91),Z5263,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R Z2099 u120 120),Z6538,(R Z2099 u120 120),(R Z2099 u120 120)⟩,⟨(R u62 (R u45 Z3111 45) 62),Z7419,(R u62 (R u45 Z3111 45) 62),(R u62 (R u45 Z3111 45) 62)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4592,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1601,(R Z5411 u84 84),Z1601,Z1601⟩,⟨(R u45 Z2306 45),(R (R Z6885 u16 16) u80 80),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3439,Z7648,Z3439,Z3439⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3456,(R Z7656 u30 30),(R u65 Z19 65)⟩,⟨Z894,Z4628,Z894,Z894⟩,⟨(R u87 Z1606 87),Z5436,(R u87 Z1606 87),(R u87 Z1606 87)⟩,⟨(R (R u45 Z2312 45) u46 46),(R (R Z6920 u16 16) u80 80),(R (R u45 Z2312 45) u46 46),(R (R u45 Z2312 45) u46 46)⟩⟩,⟨⟨Z185,Z3675,Z185,Z185⟩,⟨Z1101,Z4849,Z1101,Z1101⟩,⟨(R u43 Z1789 43),Z5716,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u49 Z2529 49),Z7160,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R u87 Z346 87),Z3954,(R u87 Z346 87),(R u87 Z346 87)⟩,⟨Z1218,Z5002,Z1218,Z1218⟩,⟨Z1986,(R Z6166 u64 64),Z1986,Z1986⟩,⟨(R (R Z2784 u120 120) u126 126),(R (R Z7335 u16 16) u80 80),(R (R Z2784 u120 120) u126 126),(R (R Z2784 u120 120) u126 126)⟩⟩,⟨⟨(R u43 Z530 43),(R Z4280 u84 84),(R u43 Z530 43),(R u43 Z530 43)⟩,⟨(R u91 Z1407 91),Z5271,(R u91 Z1407 91),(R u91 Z1407 91)⟩,⟨(R u45 (R u43 Z2114 43) 45),(R Z6565 u64 64),(R u45 (R u43 Z2114 43) 45),(R u45 (R u43 Z2114 43) 45)⟩,⟨(R u109 Z3145 109),Z7429,(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3510,(R Z7734 u30 30),(R u1 Z36 1)⟩,⟨Z934,Z4736,Z934,Z934⟩,⟨(R (R (R Z1648 u16 16) u30 30) u64 64),Z5472,(R (R (R Z1648 u16 16) u30 30) u64 64),(R (R (R Z1648 u16 16) u30 30) u64 64)⟩,⟨(R u109 Z2360 109),Z6942,(R u109 Z2360 109),(R u109 Z2360 109)⟩⟩,⟨⟨(R u65 Z232 65),Z3719,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1130,Z4875,Z1130,Z1130⟩,⟨Z1864,Z5754,Z1864,Z1864⟩,⟨(R u113 Z2602 113),Z7228,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R Z379 u16 16),Z4048,(R Z379 u16 16),(R Z379 u16 16)⟩,⟨(R u91 Z1284 91),Z5024,(R u91 Z1284 91),(R u91 Z1284 91)⟩,⟨Z2028,(R (R Z6248 u16 16) u80 80),Z2028,Z2028⟩,⟨(R u56 Z2843 56),(R (R Z7357 u16 16) u80 80),(R u56 Z2843 56),(R u56 Z2843 56)⟩⟩,⟨⟨(R Z590 u16 16),Z4444,(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R Z1434 u27 27),(R Z5316 u84 84),(R Z1434 u27 27),(R Z1434 u27 27)⟩,⟨Z2206,Z6674,Z2206,Z2206⟩,⟨Z3239,(R (R Z7460 u30 30) u64 64),Z3239,Z3239⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3566,(R (R Z7775 u30 30) u64 64),(R u65 Z70 65)⟩,⟨Z996,Z4776,Z996,Z996⟩,⟨(R Z1674 u80 80),Z5598,(R Z1674 u80 80),(R Z1674 u80 80)⟩,⟨Z2482,(R Z6992 u30 30),Z2482,Z2482⟩⟩,⟨⟨Z283,Z3774,Z283,Z283⟩,⟨Z1147,Z4929,Z1147,Z1147⟩,⟨Z1886,Z5791,Z1886,Z1886⟩,⟨(R (R Z2675 u120 120) u124 124),(R (R Z7294 u16 16) u80 80),(R (R Z2675 u120 120) u124 124),(R (R Z2675 u120 120) u124 124)⟩⟩,⟨⟨(R u65 Z437 65),Z4088,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1336,(R Z5199 u84 84),Z1336,Z1336⟩,⟨Z2056,(R (R (R Z6292 u16 16) u64 64) u80 80),Z2056,Z2056⟩,⟨(R u113 Z2937 113),(R (R Z7373 u16 16) u80 80),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R u109 Z657 109),Z4528,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1501,(R Z5363 u84 84),Z1501,Z1501⟩,⟨(R u107 Z2232 107),(R (R Z6771 u16 16) u80 80),(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨Z3317,(R Z7560 u64 64),Z3317,Z3317⟩⟩⟩,⟨⟨⟨Z139,Z3619,(R Z7836 u64 64),Z139⟩,⟨(R Z1063 u23 23),Z4802,(R Z1063 u23 23),(R Z1063 u23 23)⟩,⟨Z1755,Z5620,Z1755,Z1755⟩,⟨(R u113 Z2511 113),(R (R Z7036 u58 58) u64 64),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z318,Z3866,Z318,Z318⟩,⟨(R u87 Z1191 87),Z4955,(R u87 Z1191 87),(R u87 Z1191 87)⟩,⟨Z1950,Z5962,Z1950,Z1950⟩,⟨(R u113 Z2725 113),(R (R Z7315 u16 16) u80 80),(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨Z489,Z4224,Z489,Z489⟩,⟨Z1352,Z5238,Z1352,Z1352⟩,⟨Z2079,Z6390,Z2079,Z2079⟩,⟨(R u107 Z3042 107),(R (R (R Z7393 u16 16) u58 58) u80 80),(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨(R Z749 u16 16),Z4564,(R Z749 u16 16),(R Z749 u16 16)⟩,⟨(R (R Z1571 u78 78) u126 126),(R Z5385 u84 84),(R (R Z1571 u78 78) u126 126),(R (R Z1571 u78 78) u126 126)⟩,⟨(R u43 Z2249 43),(R Z6820 u30 30),(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨Z3385,Z7613,Z3385,Z3385⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3463,Z7678,(R u65 Z23 65)⟩,⟨Z905,Z4652,Z905,Z905⟩,⟨(R u91 Z1610 91),Z5454,(R u91 Z1610 91),(R u91 Z1610 91)⟩,⟨(R u109 Z2316 109),(R (R Z6926 u16 16) u80 80),(R u109 Z2316 109),(R u109 Z2316 109)⟩⟩,⟨⟨(R Z191 u84 84),Z3682,(R Z191 u84 84),(R Z191 u84 84)⟩,⟨Z1108,Z4853,Z1108,Z1108⟩,⟨(R u107 Z1828 107),Z5720,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u113 Z2551 113),(R (R Z7177 u16 16) u80 80),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z356,(R Z3988 u84 84),Z356,Z356⟩,⟨(R Z1222 u23 23),Z5006,(R Z1222 u23 23),(R Z1222 u23 23)⟩,⟨Z1991,(R Z6198 u30 30),Z1991,Z1991⟩,⟨(R u56 Z2789 56),(R (R Z7339 u16 16) u80 80),(R u56 Z2789 56),(R u56 Z2789 56)⟩⟩,⟨⟨(R u107 (R u91 Z548 91) 107),Z4328,(R u107 (R u91 Z548 91) 107),(R u107 (R u91 Z548 91) 107)⟩,⟨(R u91 Z1411 91),Z5279,(R u91 Z1411 91),(R u91 Z1411 91)⟩,⟨(R u109 (R u107 Z2140 107) 109),(R Z6581 u30 30),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨(R Z3153 u126 126),Z7440,(R Z3153 u126 126),(R Z3153 u126 126)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3522,(R Z7738 u30 30),(R u1 Z41 1)⟩,⟨(R Z959 u23 23),Z4742,(R Z959 u23 23),(R Z959 u23 23)⟩,⟨Z1652,Z5476,Z1652,Z1652⟩,⟨(R u45 (R u43 Z2395 43) 45),Z6959,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩⟩,⟨⟨Z244,Z3741,Z244,Z244⟩,⟨Z1135,Z4883,Z1135,Z1135⟩,⟨Z1870,Z5761,Z1870,Z1870⟩,⟨(R u113 Z2613 113),(R Z7246 u58 58),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z391,Z4069,Z391,Z391⟩,⟨(R u91 Z1293 91),Z5031,(R u91 Z1293 91),(R u91 Z1293 91)⟩,⟨Z2043,(R (R (R Z6258 u16 16) u30 30) u80 80),Z2043,Z2043⟩,⟨(R u56 Z2850 56),(R (R (R Z7361 u16 16) u64 64) u80 80),(R u56 Z2850 56),(R u56 Z2850 56)⟩⟩,⟨⟨(R Z612 u80 80),Z4448,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨Z1451,(R Z5320 u84 84),Z1451,Z1451⟩,⟨(R u43 Z2214 43),(R Z6694 u58 58),(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨Z3252,(R Z7481 u58 58),Z3252,Z3252⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3589,(R Z7784 u30 30),(R u1 Z89 1)⟩,⟨Z1000,Z4783,Z1000,Z1000⟩,⟨Z1678,Z5602,Z1678,Z1678⟩,⟨(R Z2486 u80 80),(R Z7002 u30 30),(R Z2486 u80 80),(R Z2486 u80 80)⟩⟩,⟨⟨Z292,Z3829,Z292,Z292⟩,⟨(R u87 Z1178 87),Z4936,(R u87 Z1178 87),(R u87 Z1178 87)⟩,⟨Z1890,Z5802,Z1890,Z1890⟩,⟨(R (R (R Z2680 u84 84) u120 120) u124 124),(R (R (R Z7298 u16 16) u30 30) u80 80),(R (R (R Z2680 u84 84) u120 120) u124 124),(R (R (R Z2680 u84 84) u120 120) u124 124)⟩⟩,⟨⟨Z459,Z4100,Z459,Z459⟩,⟨Z1340,(R Z5207 u84 84),Z1340,Z1340⟩,⟨Z2060,(R Z6314 u30 30),Z2060,Z2060⟩,⟨(R (R Z2993 u124 124) u126 126),(R (R Z7377 u16 16) u80 80),(R (R Z2993 u124 124) u126 126),(R (R Z2993 u124 124) u126 126)⟩⟩,⟨⟨(R u109 Z664 109),Z4532,(R u109 Z664 109),(R u109 Z664 109)⟩,⟨Z1514,(R Z5367 u84 84),Z1514,Z1514⟩,⟨(R u107 Z2236 107),(R (R (R Z6777 u16 16) u58 58) u80 80),(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨Z3325,(R Z7576 u58 58),Z3325,Z3325⟩⟩⟩,⟨⟨⟨Z159,Z3635,(R Z7845 u64 64),Z159⟩,⟨(R Z1068 u23 23),Z4806,(R Z1068 u23 23),(R Z1068 u23 23)⟩,⟨Z1770,Z5627,Z1770,Z1770⟩,⟨(R u113 Z2515 113),(R (R Z7060 u16 16) u80 80),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z330,Z3875,Z330,Z330⟩,⟨(R u87 Z1195 87),Z4959,(R u87 Z1195 87),(R u87 Z1195 87)⟩,⟨Z1962,(R Z6066 u30 30),Z1962,Z1962⟩,⟨(R u62 (R u56 Z2736 56) 62),(R (R (R Z7319 u16 16) u64 64) u80 80),(R u62 (R u56 Z2736 56) 62),(R u62 (R u56 Z2736 56) 62)⟩⟩,⟨⟨Z501,Z4234,Z501,Z501⟩,⟨Z1356,Z5242,Z1356,Z1356⟩,⟨Z2086,Z6469,Z2086,Z2086⟩,⟨(R (R u60 (R Z3074 u58 58) 60) u64 64),(R (R (R (R Z7397 u16 16) u58 58) u64 64) u80 80),(R (R u60 (R Z3074 u58 58) 60) u64 64),(R (R u60 (R Z3074 u58 58) 60) u64 64)⟩⟩,⟨⟨(R Z774 u80 80),Z4568,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨Z1582,(R Z5392 u84 84),Z1582,Z1582⟩,⟨(R u107 Z2269 107),(R Z6847 u64 64),(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨Z3395,(R (R Z7632 u58 58) u64 64),Z3395,Z3395⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3488,(R Z7684 u64 64),(R u65 Z27 65)⟩,⟨Z926,Z4676,Z926,Z926⟩,⟨Z1614,Z5458,Z1614,Z1614⟩,⟨(R u109 Z2323 109),(R (R (R Z6930 u16 16) u58 58) u80 80),(R u109 Z2323 109),(R u109 Z2323 109)⟩⟩,⟨⟨(R u1 Z200 1),Z3688,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R Z1121 u30 30),Z4860,(R Z1121 u30 30),(R Z1121 u30 30)⟩,⟨Z1849,Z5727,Z1849,Z1849⟩,⟨(R u113 Z2555 113),(R (R Z7184 u16 16) u80 80),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z363,Z4010,Z363,Z363⟩,⟨Z1241,Z5013,Z1241,Z1241⟩,⟨Z1995,Z6218,Z1995,Z1995⟩,⟨Z2827,(R (R Z7343 u16 16) u80 80),Z2827,Z2827⟩⟩,⟨⟨(R u107 (R u91 Z557 91) 107),Z4340,(R u107 (R u91 Z557 91) 107),(R u107 (R u91 Z557 91) 107)⟩,⟨(R u60 Z1426 60),Z5287,(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨(R Z2177 u46 46),(R (R Z6594 u30 30) u58 58),(R Z2177 u46 46),(R Z2177 u46 46)⟩,⟨(R (R u62 (R (R (R Z3184 u30 30) u46 46) u58 58) 62) u64 64),Z7448,(R (R u62 (R (R (R Z3184 u30 30) u46 46) u58 58) 62) u64 64),(R (R u62 (R (R (R Z3184 u30 30) u46 46) u58 58) 62) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3531,Z7754,(R u65 Z62 65)⟩,⟨(R u91 (R u87 Z980 87) 91),Z4746,(R u91 (R u87 Z980 87) 91),(R u91 (R u87 Z980 87) 91)⟩,⟨Z1658,Z5483,Z1658,Z1658⟩,⟨(R u109 (R u107 Z2421 107) 109),Z6971,(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩⟩,⟨⟨(R u14 Z261 14),Z3760,(R u14 Z261 14),(R u14 Z261 14)⟩,⟨Z1139,Z4893,Z1139,Z1139⟩,⟨Z1876,Z5768,Z1876,Z1876⟩,⟨Z2626,(R Z7260 u30 30),Z2626,Z2626⟩⟩,⟨⟨(R Z400 u80 80),Z4080,(R Z400 u80 80),(R Z400 u80 80)⟩,⟨Z1310,Z5041,Z1310,Z1310⟩,⟨Z2048,(R (R Z6262 u16 16) u80 80),Z2048,Z2048⟩,⟨(R (R u56 Z2861 56) u64 64),(R (R (R Z7365 u16 16) u30 30) u80 80),(R (R u56 Z2861 56) u64 64),(R (R u56 Z2861 56) u64 64)⟩⟩,⟨⟨(R Z616 u80 80),Z4468,(R Z616 u80 80),(R Z616 u80 80)⟩,⟨(R Z1489 u30 30),(R Z5341 u84 84),(R Z1489 u30 30),(R Z1489 u30 30)⟩,⟨(R u43 Z2221 43),(R (R Z6715 u16 16) u80 80),(R u43 Z2221 43),(R u43 Z2221 43)⟩,⟨Z3263,(R (R Z7488 u58 58) u64 64),Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3608,(R (R Z7789 u30 30) u58 58),(R u65 Z115 65)⟩,⟨Z1004,(R Z4789 u84 84),Z1004,Z1004⟩,⟨(R u113 (R u65 Z1720 65) 113),Z5609,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u49 Z2495 49),(R Z7006 u30 30),(R u49 Z2495 49),(R u49 Z2495 49)⟩⟩,⟨⟨(R Z297 u78 78),Z3854,(R Z297 u78 78),(R Z297 u78 78)⟩,⟨(R u87 Z1182 87),(R Z4942 u84 84),(R u87 Z1182 87),(R u87 Z1182 87)⟩,⟨Z1913,Z5823,Z1913,Z1913⟩,⟨(R u49 Z2700 49),(R (R Z7303 u16 16) u80 80),(R u49 Z2700 49),(R u49 Z2700 49)⟩⟩,⟨⟨(R u14 Z470 14),Z4120,(R u14 Z470 14),(R u14 Z470 14)⟩,⟨Z1344,Z5213,Z1344,Z1344⟩,⟨Z2064,Z6338,Z2064,Z2064⟩,⟨(R Z2997 u126 126),(R (R Z7384 u16 16) u80 80),(R Z2997 u126 126),(R Z2997 u126 126)⟩⟩,⟨⟨(R (R (R (R u14 Z694 14) u16 16) u30 30) u46 46),Z4552,(R (R (R (R u14 Z694 14) u16 16) u30 30) u46 46),(R (R (R (R u14 Z694 14) u16 16) u30 30) u46 46)⟩,⟨Z1518,(R Z5374 u84 84),Z1518,Z1518⟩,⟨(R u107 Z2241 107),Z6783,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z3339,(R Z7596 u64 64),Z3339,Z3339⟩⟩⟩,⟨⟨⟨Z166,Z3654,Z166,Z166⟩,⟨Z1077,Z4827,Z1077,Z1077⟩,⟨Z1775,Z5638,Z1775,Z1775⟩,⟨(R u113 Z2519 113),(R (R (R Z7066 u16 16) u58 58) u80 80),(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R u87 Z334 87),Z3879,(R u87 Z334 87),(R u87 Z334 87)⟩,⟨(R u87 Z1199 87),Z4980,(R u87 Z1199 87),(R u87 Z1199 87)⟩,⟨(R Z1968 u46 46),(R Z6100 u64 64),(R Z1968 u46 46),(R Z1968 u46 46)⟩,⟨(R u62 (R u56 Z2749 56) 62),(R (R Z7324 u16 16) u80 80),(R u62 (R u56 Z2749 56) 62),(R u62 (R u56 Z2749 56) 62)⟩⟩,⟨⟨(R Z508 u78 78),Z4252,(R Z508 u78 78),(R Z508 u78 78)⟩,⟨(R u91 Z1388 91),Z5260,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R Z2096 u120 120),Z6522,(R Z2096 u120 120),(R Z2096 u120 120)⟩,⟨(R (R u60 (R Z3078 u58 58) 60) u64 64),Z7411,(R (R u60 (R Z3078 u58 58) 60) u64 64),(R (R u60 (R Z3078 u58 58) 60) u64 64)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4572,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R (R Z1598 u23 23) u27 27),(R Z5402 u84 84),(R (R Z1598 u23 23) u27 27),(R (R Z1598 u23 23) u27 27)⟩,⟨(R u107 Z2275 107),Z6874,(R u107 Z2275 107),(R u107 Z2275 107)⟩,⟨Z3434,(R Z7642 u64 64),Z3434,Z3434⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3496,(R (R Z7703 u30 30) u58 58),(R u65 Z31 65)⟩,⟨(R Z930 u84 84),Z4706,(R Z930 u84 84),(R Z930 u84 84)⟩,⟨(R u87 Z1618 87),Z5465,(R u87 Z1618 87),(R u87 Z1618 87)⟩,⟨(R u109 Z2327 109),Z6935,(R u109 Z2327 109),(R u109 Z2327 109)⟩⟩,⟨⟨(R u65 Z225 65),Z3712,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1126,Z4867,Z1126,Z1126⟩,⟨Z1859,Z5738,Z1859,Z1859⟩,⟨Z2574,(R Z7200 u58 58),Z2574,Z2574⟩⟩,⟨⟨(R Z374 u16 16),Z4026,(R Z374 u16 16),(R Z374 u16 16)⟩,⟨(R Z1278 u27 27),Z5020,(R Z1278 u27 27),(R Z1278 u27 27)⟩,⟨Z2017,(R (R Z6236 u16 16) u80 80),Z2017,Z2017⟩,⟨(R u87 Z2831 87),(R (R (R Z7352 u16 16) u64 64) u80 80),(R u87 Z2831 87),(R u87 Z2831 87)⟩⟩,⟨⟨(R Z586 u16 16),Z4428,(R Z586 u16 16),(R Z586 u16 16)⟩,⟨Z1430,Z5298,Z1430,Z1430⟩,⟨Z2202,(R Z6622 u58 58),Z2202,Z2202⟩,⟨(R Z3234 u64 64),(R Z7456 u30 30),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3557,Z7763,(R u65 Z66 65)⟩,⟨Z992,Z4771,Z992,Z992⟩,⟨Z1666,Z5493,Z1666,Z1666⟩,⟨(R (R (R Z2458 u16 16) u46 46) u64 64),(R Z6980 u58 58),(R (R (R Z2458 u16 16) u46 46) u64 64),(R (R (R Z2458 u16 16) u46 46) u64 64)⟩⟩,⟨⟨(R u14 Z267 14),Z3764,(R u14 Z267 14),(R u14 Z267 14)⟩,⟨Z1143,Z4924,Z1143,Z1143⟩,⟨Z1882,Z5778,Z1882,Z1882⟩,⟨(R u60 (R u56 Z2645 56) 60),(R Z7288 u58 58),(R u60 (R u56 Z2645 56) 60),(R u60 (R u56 Z2645 56) 60)⟩⟩,⟨⟨(R Z404 u80 80),Z4084,(R Z404 u80 80),(R Z404 u80 80)⟩,⟨(R (R Z1332 u30 30) u58 58),(R Z5193 u84 84),(R (R Z1332 u30 30) u58 58),(R (R Z1332 u30 30) u58 58)⟩,⟨(R u56 Z2052 56),(R (R (R Z6285 u16 16) u58 58) u80 80),(R u56 Z2052 56),(R u56 Z2052 56)⟩,⟨(R (R u56 Z2866 56) u64 64),(R (R (R (R Z7369 u16 16) u30 30) u64 64) u80 80),(R (R u56 Z2866 56) u64 64),(R (R u56 Z2866 56) u64 64)⟩⟩,⟨⟨(R u45 (R u14 Z625 14) 45),Z4517,(R u45 (R u14 Z625 14) 45),(R u45 (R u14 Z625 14) 45)⟩,⟨Z1494,(R Z5345 u84 84),Z1494,Z1494⟩,⟨(R u43 Z2225 43),(R (R Z6764 u16 16) u80 80),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨(R (R Z3313 u124 124) u126 126),(R Z7532 u30 30),(R (R Z3313 u124 124) u126 126),(R (R Z3313 u124 124) u126 126)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3615,(R (R Z7794 u30 30) u58 58),(R u65 Z125 65)⟩,⟨Z1008,(R Z4793 u84 84),Z1008,Z1008⟩,⟨Z1743,Z5616,Z1743,Z1743⟩,⟨(R u113 Z2507 113),Z7023,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z302,Z3861,Z302,Z302⟩,⟨(R u87 Z1187 87),(R Z4946 u84 84),(R u87 Z1187 87),(R u87 Z1187 87)⟩,⟨(R u109 Z1931 109),Z5842,(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R u113 Z2714 113),(R (R Z7310 u16 16) u80 80),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u14 Z476 14),Z4212,(R u14 Z476 14),(R u14 Z476 14)⟩,⟨Z1348,Z5217,Z1348,Z1348⟩,⟨(R u56 Z2068 56),(R Z6366 u30 30),(R u56 Z2068 56),(R u56 Z2068 56)⟩,⟨(R u60 (R u43 Z3005 43) 60),(R (R Z7389 u16 16) u80 80),(R u60 (R u43 Z3005 43) 60),(R u60 (R u43 Z3005 43) 60)⟩⟩,⟨⟨Z724,Z4560,Z724,Z724⟩,⟨Z1556,(R Z5381 u84 84),Z1556,Z1556⟩,⟨(R u60 (R u43 Z2245 43) 60),Z6794,(R u60 (R u43 Z2245 43) 60),(R u60 (R u43 Z2245 43) 60)⟩,⟨Z3357,(R Z7602 u30 30),Z3357,Z3357⟩⟩⟩,⟨⟨⟨Z176,Z3670,Z176,Z176⟩,⟨Z1095,Z4831,Z1095,Z1095⟩,⟨Z1780,Z5709,Z1780,Z1780⟩,⟨(R u49 Z2523 49),Z7131,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z341,Z3883,Z341,Z341⟩,⟨(R u56 Z1214 56),Z4984,(R u56 Z1214 56),(R u56 Z1214 56)⟩,⟨Z1979,Z6130,Z1979,Z1979⟩,⟨Z2779,(R (R (R Z7331 u16 16) u64 64) u80 80),Z2779,Z2779⟩⟩,⟨⟨(R u43 Z516 43),(R Z4269 u84 84),(R u43 Z516 43),(R u43 Z516 43)⟩,⟨(R u91 Z1393 91),Z5267,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R Z2100 u120 120),Z6550,(R Z2100 u120 120),(R Z2100 u120 120)⟩,⟨(R u62 (R u45 Z3113 45) 62),(R Z7421 u58 58),(R u62 (R u45 Z3113 45) 62),(R u62 (R u45 Z3113 45) 62)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4600,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1602,Z5432,Z1602,Z1602⟩,⟨(R u45 Z2307 45),(R Z6892 u30 30),(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨Z3451,(R Z7650 u58 58),Z3451,Z3451⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39720 ok39720)
