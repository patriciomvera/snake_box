import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1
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
private def s38649 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3424537) (lf 87970057420808) (lf 57349)) (node (lf 10551960982613777367054) (lf 864785697394393132) (lf 1098981674580869162) (lf 10551960982613777367054)) (node (lf 11732696719620923899934) (lf 927836086473162780) (lf 11732696719620923899934) (lf 11732696719620923899934)) (node (lf 942187) (lf 1116998268757737530) (lf 942187) (lf 942187))) (node (node (lf 40134926082057) (lf 3178821) (lf 765688905688498188) (lf 40134926082057)) (node (lf 57727649128487) (lf 954873085252239432) (lf 57727649128487) (lf 57727649128487)) (node (lf 99135754527527676485861384) (lf 810734798238023710) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 136904835915945) (lf 1117009263874277460) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 43431850270727) (lf 3211631) (lf 846774596413046804) (lf 43431850270727)) (node (lf 16040583339) (lf 9371720687753653223440) (lf 16040583339) (lf 16040583339)) (node (lf 44535523156041) (lf 9371765736944066543656) (lf 44535523156041) (lf 44535523156041)) (node (lf 7852679219) (lf 10738098232) (lf 7852679219) (lf 7852679219))) (node (node (lf 99516071190661) (lf 98960543219740) (lf 8560036937906308562980) (lf 99516071190661)) (node (lf 1499191) (lf 7822194189957278826520) (lf 1499191) (lf 1499191)) (node (lf 8120967257) (lf 9371900847131911159852) (lf 8120967257) (lf 8120967257)) (node (lf 17114816755) (lf 116011227922480) (lf 17114816755) (lf 17114816755)))) (node (node (node (lf 1597575) (lf 3178789) (lf 855758700152225800) (lf 1597575)) (node (lf 105563922088080) (lf 98966986031156) (lf 130854501072944) (lf 105563922088080)) (node (lf 1441187619047669808) (lf 105557411708956) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 1876069) (lf 139646433230906) (lf 1876069) (lf 1876069))) (node (node (lf 110511187435657) (lf 3440973) (lf 855787292689154060) (lf 110511187435657)) (node (lf 128104447402121) (lf 1117005970372755534) (lf 128104447402121) (lf 128104447402121)) (node (lf 15772262603) (lf 86867861520414) (lf 15772262603) (lf 15772262603)) (node (lf 8255266859) (lf 1062972116733624328) (lf 8255266859) (lf 8255266859))) (node (node (lf 1187857) (lf 3219847) (lf 90170691289124) (lf 1187857)) (node (lf 1369129474381414440) (lf 7822320286348798918672) (lf 1369129474381414440) (lf 1369129474381414440)) (node (lf 1745107) (lf 9371846801737359360040) (lf 1745107) (lf 1745107)) (node (lf 136905641320661) (lf 1004400584444756004) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 10671562903) (lf 136352529055772) (lf 9002812838871671652388) (lf 10671562903)) (node (lf 855784546461073558) (lf 9371765728147973521432) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 680011) (lf 9150449850652492824628) (lf 680011) (lf 680011)) (node (lf 1148555359906676926) (lf 14966816824) (lf 1148555359906676926) (lf 1148555359906676926)))) (node (node (node (lf 4630683653) (lf 3326251) (lf 1071960074534895624) (lf 4630683653)) (node (lf 99517413531813) (lf 105564055535674) (lf 12617121848) (lf 99517413531813)) (node (lf 97926681079912863791333380) (lf 1117004865827602460) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15906676933) (lf 954868680561950784) (lf 15906676933) (lf 15906676933))) (node (node (lf 10403029131) (lf 3424599) (lf 103363622862862) (lf 10403029131)) (node (lf 15771984011) (lf 139646433230915) (lf 15771984011) (lf 15771984011)) (node (lf 59928551661581) (lf 9371873817837565493278) (lf 59928551661581) (lf 59928551661581)) (node (lf 15906726093) (lf 1004407179904008204) (lf 15906726093) (lf 15906726093))) (node (node (lf 79724190736521) (lf 878288798419763216) (lf 93469226434602) (lf 79724190736521)) (node (lf 1089971177462849698) (lf 83566776254488) (lf 1089971177462849698) (lf 1089971177462849698)) (node (lf 9002984002601856041108) (lf 7822230229749414133804) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 7986896951) (lf 103365233860646) (lf 7986896951) (lf 7986896951))) (node (node (lf 10330573028832560988168) (lf 918841536971112478) (lf 846770199574429734) (lf 10330573028832560988168)) (node (lf 35737953542169) (lf 918817893310365720) (lf 35737953542169) (lf 35737953542169)) (node (lf 1728667) (lf 1116991671688233012) (lf 1728667) (lf 1728667)) (node (lf 3227907) (lf 129756533588076) (lf 3227907) (lf 3227907)))) (node (node (node (lf 4764803079) (lf 3424567) (lf 801728703997820940) (lf 4764803079)) (node (lf 10847144904496058220550) (lf 918841539252813888) (lf 1099008064067895404) (lf 10847144904496058220550)) (node (lf 13893181639) (lf 7084306415907579953182) (lf 13893181639) (lf 13893181639)) (node (lf 16577781927) (lf 1144024264971386952) (lf 16577781927) (lf 16577781927))) (node (node (lf 81000834017446539126980612) (lf 3539297) (lf 1071944682177413140) (lf 81000834017446539126980612)) (node (lf 103915460059277) (lf 9150296708473952649232) (lf 103915460059277) (lf 103915460059277)) (node (lf 44535523139655) (lf 9150359772062875484200) (lf 44535523139655) (lf 44535523139655)) (node (lf 17114718439) (lf 1004392886789505044) (lf 17114718439) (lf 17114718439))) (node (node (lf 1220629) (lf 810737553325326360) (lf 12617777208) (lf 1220629)) (node (lf 11363716797751741415444) (lf 6346436649659320827928) (lf 11363716797751741415444) (lf 11363716797751741415444)) (node (lf 1728711) (lf 7600923344060025405484) (lf 1728711) (lf 1728711)) (node (lf 8121131065) (lf 950367284923760682) (lf 8121131065) (lf 8121131065))) (node (node (lf 3959660571) (lf 92369915953192) (lf 1071960076548161574) (lf 3959660571)) (node (lf 94905178124557991190806554) (lf 954849988058529820) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 14832795852) (lf 9150503894947532996662) (lf 14832795852) (lf 14832795852)) (node (lf 3244301) (lf 5460866824533992112136) (lf 3244301) (lf 3244301))))) (node (node (node (node (lf 90119) (lf 3375389) (lf 1098966279136378888) (lf 90119)) (node (lf 105014166282383) (lf 94564442800163) (lf 103366038798384) (lf 105014166282383)) (node (lf 12953575583) (lf 1144008871808172060) (lf 12953575583) (lf 12953575583)) (node (lf 1990885) (lf 1117002666804314170) (lf 1990885) (lf 1990885))) (node (node (lf 79791760605869319544422404) (lf 3293509) (lf 8707628891700623392780) (lf 79791760605869319544422404)) (node (lf 31339370061861) (lf 1117002671837872200) (lf 31339370061861) (lf 31339370061861)) (node (lf 1044953874296258756) (lf 9371756724247253647390) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 136904835899593) (lf 122605076635662) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 9961376916589078724614) (lf 3482023) (lf 1098959680723943444) (lf 9961376916589078724614)) (node (lf 16040386703) (lf 9371756716550672252944) (lf 16040386703) (lf 16040386703)) (node (lf 44535523123217) (lf 1116985074618155048) (lf 44535523123217) (lf 44535523123217)) (node (lf 16846348531) (lf 12617777247) (lf 16846348531) (lf 16846348531))) (node (node (lf 810731505810817156) (lf 10939219996) (lf 7010528450110397169700) (lf 810731505810817156)) (node (lf 34638441930791) (lf 7084360455804573614104) (lf 34638441930791) (lf 34638441930791)) (node (lf 8120901657) (lf 7084369478396991160372) (lf 8120901657) (lf 8120901657)) (node (lf 958573) (lf 14965932080) (lf 958573) (lf 958573)))) (node (node (node (lf 1335443) (lf 3309861) (lf 1071931485487235080) (lf 1335443)) (node (lf 352291) (lf 1144013272338382900) (lf 103366038847538) (lf 352291)) (node (lf 106115624304800) (lf 139646432919580) (lf 106115624304800) (lf 106115624304800)) (node (lf 7047258149) (lf 7822320312737077985344) (lf 7047258149) (lf 7047258149))) (node (node (lf 7379382255801213173892) (lf 3408207) (lf 1062952875548573708) (lf 7379382255801213173892)) (node (lf 1044928033423917192) (lf 1117009266760155220) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 15772246155) (lf 7600923336363444011038) (lf 15772246155) (lf 15772246155)) (node (lf 15906726059) (lf 87970326241292) (lf 15906726059) (lf 15906726059))) (node (node (lf 26939175854089) (lf 3441021) (lf 1044925284241702948) (lf 26939175854089)) (node (lf 11215908654132547092496) (lf 9150503874056812068880) (lf 11215908654132547092496) (lf 11215908654132547092496)) (node (lf 1744981) (lf 927833888658145320) (lf 1744981) (lf 1744981)) (node (lf 136905641205941) (lf 1004407181514620964) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 12282159251) (lf 878294296917508126) (lf 1044925280483213348) (lf 12282159251)) (node (lf 1107989974220062870) (lf 83569326637080) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 1007643) (lf 9371846808334429126708) (lf 1007643) (lf 1007643)) (node (lf 1040481) (lf 127550328823864) (lf 1040481) (lf 1040481)))) (node (node (node (lf 11074084997) (lf 3260721) (lf 1062924286098538504) (lf 11074084997)) (node (lf 99517413499013) (lf 113260637044794) (lf 1062977062656868408) (lf 99517413499013)) (node (lf 125908377247941) (lf 1117005965339246620) (lf 125908377247941) (lf 125908377247941)) (node (lf 15369543845) (lf 1144019866924875840) (lf 15369543845) (lf 15369543845))) (node (node (lf 11476787339) (lf 3359067) (lf 882808890587643918) (lf 11476787339)) (node (lf 26941055131661) (lf 7822104113566684741648) (lf 26941055131661) (lf 26941055131661)) (node (lf 130305886871749) (lf 1116979577060327454) (lf 130305886871749) (lf 130305886871749)) (node (lf 15906676909) (lf 1062972117002059788) (lf 15906676909) (lf 15906676909))) (node (node (lf 720655664502898824) (lf 878301992559493136) (lf 1098971778305130538) (lf 720655664502898824)) (node (lf 1482805) (lf 1116976278524887064) (lf 1482805) (lf 1482805)) (node (lf 974937) (lf 7084369473998944649260) (lf 974937) (lf 974937)) (node (lf 17114800375) (lf 122606687223846) (lf 17114800375) (lf 17114800375))) (node (node (lf 88520954912905) (lf 107212987695134) (lf 91264834207782) (lf 88520954912905)) (node (lf 35737953443865) (lf 9150512885654113337368) (lf 35737953443865) (lf 35737953443865)) (node (lf 9224371956932425629850) (lf 100062001053750) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 3293443) (lf 1004410481794383934) (lf 3293443) (lf 3293443)))) (node (node (node (lf 11208302727) (lf 3227961) (lf 87970326118412) (lf 11208302727)) (node (lf 15503532199) (lf 954870336271843392) (lf 15503532199) (lf 15503532199)) (node (lf 13893165191) (lf 9150341752166807830558) (lf 13893165191) (lf 13893165191)) (node (lf 57731139051561) (lf 954875277631717452) (lf 57731139051561) (lf 57731139051561))) (node (node (lf 112711552835723) (lf 3178857) (lf 738671706507608084) (lf 112711552835723)) (node (lf 130304812884133) (lf 7379454313390888255504) (lf 130304812884133) (lf 130304812884133)) (node (lf 61028197556295) (lf 7084360464600666636328) (lf 61028197556295) (lf 61028197556295)) (node (lf 1958095) (lf 122605479002132) (lf 1958095) (lf 1958095))) (node (node (lf 15944596496389) (lf 878307490654584856) (lf 130852622024760) (lf 15944596496389)) (node (lf 99517816152213) (lf 7084306412609045069848) (lf 99517816152213) (lf 99517816152213)) (node (lf 2023647) (lf 9371810775139363586092) (lf 2023647) (lf 2023647)) (node (lf 136905775554793) (lf 1062965521945559082) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 86871821664394) (lf 900827139132686376) (lf 855777391849898026) (lf 86871821664394)) (node (lf 12685050028) (lf 774711497837576220) (lf 12685050028) (lf 12685050028)) (node (lf 1040479) (lf 9371873831031705026614) (lf 1040479) (lf 1040479)) (node (lf 3293455) (lf 7010393326728413020168) (lf 3293455) (lf 3293455))))) (node (node (node (node (lf 1106053) (lf 3490077) (lf 747672308692598792) (lf 1106053)) (node (lf 8191210140627843072142) (lf 1116987276527599660) (lf 127550328602672) (lf 8191210140627843072142)) (node (lf 17114325175) (lf 98962489376796) (lf 17114325175) (lf 17114325175)) (node (lf 1990887) (lf 1144026463994478650) (lf 1990887) (lf 1990887))) (node (node (lf 92918464454791) (lf 3424585) (lf 1062926485121531916) (lf 92918464454791)) (node (lf 57728185999397) (lf 112161125564492) (lf 57728185999397) (lf 57728185999397)) (node (lf 1044953874296258696) (lf 819742000042917918) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 15638012073) (lf 122606285029384) (lf 15638012073) (lf 15638012073))) (node (node (lf 9731956871) (lf 3277173) (lf 1044938477575929876) (lf 9731956871)) (node (lf 130853293572238) (lf 9371765723749927010320) (lf 130853293572238) (lf 130853293572238)) (node (lf 53331750395921) (lf 864783493874843688) (lf 53331750395921) (lf 53331750395921)) (node (lf 2007157) (lf 10738098256) (lf 2007157) (lf 2007157))) (node (node (lf 954862087250813060) (lf 109964249595932) (lf 103365099257892) (lf 954862087250813060)) (node (lf 93694038668630720082395158) (lf 7822230218754297856024) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 16711885001) (lf 864790088797077556) (lf 16711885001) (lf 16711885001)) (node (lf 8523800687) (lf 134155384815664) (lf 8523800687) (lf 8523800687)))) (node (node (node (lf 872488965) (lf 3227943) (lf 855758700152291336) (lf 872488965)) (node (lf 1400995) (lf 878307492667850806) (lf 855787295239290930) (lf 1400995)) (node (lf 565315) (lf 105559559241756) (lf 565315) (lf 565315)) (node (lf 7852564549) (lf 7600977398250670227520) (lf 7852564549) (lf 7852564549))) (node (node (lf 7379454317793767399556) (lf 3211601) (lf 87970460073998) (lf 7379454317793767399556)) (node (lf 32438613270539) (lf 1144030862041055299) (lf 32438613270539) (lf 32438613270539)) (node (lf 44535388921869) (lf 9371810767442782191646) (lf 44535388921869) (lf 44535388921869)) (node (lf 16846250155) (lf 1004396184787566604) (lf 16846250155) (lf 16846250155))) (node (node (lf 44531361882121) (lf 3359103) (lf 91270202982438) (lf 44531361882121)) (node (lf 63225878470707) (lf 954842292282884112) (lf 63225878470707) (lf 63225878470707)) (node (lf 102762974726248130400632852) (lf 9150539916047970631720) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 1117027414004498612) (lf 1062972118612672548) (lf 1117027414004498612) (lf 1117027414004498612))) (node (node (lf 6715326495144419672198) (lf 819744752982736926) (lf 882808892064038948) (lf 6715326495144419672198)) (node (lf 31339772813337) (lf 7822284261949826400280) (lf 31339772813337) (lf 31339772813337)) (node (lf 1810635) (lf 9371864822732938641460) (lf 1810635) (lf 1810635)) (node (lf 991329) (lf 130849266360376) (lf 991329) (lf 991329)))) (node (node (node (lf 13221601413) (lf 3227955) (lf 846754804666581004) (lf 13221601413)) (node (lf 8412490009117514285188) (lf 13087014970) (lf 1098982775300456510) (lf 8412490009117514285188)) (node (lf 8412634141899923931268) (lf 1144030862041055260) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7449927719) (lf 9371864833728054919240) (lf 7449927719) (lf 7449927719))) (node (node (lf 1155085) (lf 3539291) (lf 1098981672701820942) (lf 1155085)) (node (lf 59926403964941) (lf 810727101253779472) (lf 59926403964941) (lf 59926403964941)) (node (lf 130305886822541) (lf 6715389554328785485864) (lf 130305886822541) (lf 130305886822541)) (node (lf 69826438324303) (lf 1004392886386851854) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 87970662154376) (lf 900827137522073616) (lf 107762877497392) (lf 87970662154376)) (node (lf 29140480991253) (lf 6641539518842936737816) (lf 29140480991253) (lf 29140480991253)) (node (lf 581655) (lf 9371765739143089799212) (lf 581655) (lf 581655)) (node (lf 16577880247) (lf 122606955397162) (lf 16577880247) (lf 16577880247))) (node (node (lf 7969714099905612644488) (lf 1144021518340046878) (lf 103365233541158) (lf 7969714099905612644488)) (node (lf 94298575369917379513745432) (lf 9371900836136794882072) (lf 94298575369917379513745432) (lf 94298575369917379513745432)) (node (lf 6510321693) (lf 7822284278442500816950) (lf 6510321693) (lf 6510321693)) (node (lf 3547567) (lf 122608700489796) (lf 3547567) (lf 3547567)))) (node (node (node (lf 11208417415) (lf 3440955) (lf 6272631652368769122316) (lf 11208417415)) (node (lf 8486322021408760414342) (lf 107215269396544) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 57729796874309) (lf 774706001218994206) (lf 57729796874309) (lf 57729796874309)) (node (lf 13282128667113555558440) (lf 1144026463994642508) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 112711552835717) (lf 3309929) (lf 846767999343181844) (lf 112711552835717)) (node (lf 1062952877763674276) (lf 9150341744470226436112) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 100949364644900102929465358) (lf 810740298346299432) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16040960233) (lf 1004410478975811604) (lf 16040960233) (lf 16040960233))) (node (node (lf 46732801155093) (lf 1144003925751349272) (lf 129754989854828) (lf 46732801155093)) (node (lf 134702859460773) (lf 756688306724732952) (lf 134702859460773) (lf 134702859460773)) (node (lf 2023575) (lf 918828888426643500) (lf 2023575) (lf 2023575)) (node (lf 136905708437720) (lf 1099000916034355242) (lf 136905708437720) (lf 136905708437720))) (node (node (lf 1279072873654468628) (lf 1116985077504344104) (lf 103365501976618) (lf 1279072873654468628)) (node (lf 69823350956091) (lf 92365419511836) (lf 69823350956091) (lf 69823350956091)) (node (lf 1826975) (lf 1116992771199860790) (lf 1826975) (lf 1826975)) (node (lf 3522833) (lf 720657313366704136) (lf 3522833) (lf 3522833))))) (node (node (node (node (lf 1597573) (lf 3440927) (lf 846770197561163784) (lf 1597573)) (node (lf 106113677910161) (lf 107214463778868) (lf 107764756545584) (lf 106113677910161)) (node (lf 1581121) (lf 954863182198259740) (lf 1581121) (lf 1581121)) (node (lf 1990851) (lf 116554675683386) (lf 1990851) (lf 1990851))) (node (node (lf 92918464454789) (lf 3260747) (lf 855760899175546892) (lf 92918464454789)) (node (lf 57727649128457) (lf 954876381639639118) (lf 57727649128457) (lf 57727649128457)) (node (lf 7181295691) (lf 900806791725006878) (lf 7181295691) (lf 7181295691)) (node (lf 7449976939) (lf 122604673761288) (lf 7449976939) (lf 7449976939))) (node (node (lf 10671480971) (lf 3408249) (lf 1071938082557263892) (lf 10671480971)) (node (lf 26941055115281) (lf 7822284257551779889168) (lf 26941055115281) (lf 26941055115281)) (node (lf 696403) (lf 7600959370658021179432) (lf 696403) (lf 696403)) (node (lf 66528305913909) (lf 1004393987374891044) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 2080563219) (lf 6442737692) (lf 1062939679261065252) (lf 2080563219)) (node (lf 93696104730988573316399126) (lf 7084369463003828371480) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 761931) (lf 7379562419573154644020) (lf 761931) (lf 761931)) (node (lf 140204578824383) (lf 1004407182454145074) (lf 140204578824383) (lf 140204578824383)))) (node (node (node (lf 1409392645) (lf 3162411) (lf 882808890184990728) (lf 1409392645)) (node (lf 88255274414894044227608610) (lf 1116992774085738550) (lf 1098981675117740082) (lf 88255274414894044227608610)) (node (lf 1663171) (lf 109957605818396) (lf 1663171) (lf 1663171)) (node (lf 16443580645) (lf 9371864829330008408128) (lf 16443580645) (lf 16443580645))) (node (node (lf 5033271307) (lf 3473749) (lf 846766899428884494) (lf 5033271307)) (node (lf 10994736881380184383522) (lf 136347495694403) (lf 10994736881380184383522) (lf 10994736881380184383522)) (node (lf 44535388872717) (lf 918821191845249054) (lf 44535388872717) (lf 44535388872717)) (node (lf 7315742765) (lf 122604942196748) (lf 7315742765) (lf 7315742765))) (node (node (lf 10035389073414974177288) (lf 3506559) (lf 801734202898137130) (lf 10035389073414974177288)) (node (lf 100617462112403) (lf 1143993478645809168) (lf 100617462112403) (lf 100617462112403)) (node (lf 134704470204565) (lf 9372062974519473537064) (lf 134704470204565) (lf 134704470204565)) (node (lf 1117027413064843444) (lf 122606686961702) (lf 1117027413064843444) (lf 1117027413064843444))) (node (node (lf 10330428896601853558792) (lf 864780749256523806) (lf 1071960076413943844) (lf 10330428896601853558792)) (node (lf 31339772715033) (lf 7822320290746845429784) (lf 31339772715033) (lf 31339772715033)) (node (lf 2056415) (lf 9371873829932193398836) (lf 2056415) (lf 2056415)) (node (lf 3162371) (lf 122608298721342) (lf 3162371) (lf 3162371)))) (node (node (node (lf 7231862348606289805445) (lf 3506485) (lf 8707529812508821061644) (lf 7231862348606289805445)) (node (lf 30239321546759) (lf 139651063988282) (lf 1071964476071067716) (lf 30239321546759)) (node (lf 5302198343) (lf 6346436652957855711262) (lf 5302198343) (lf 5302198343)) (node (lf 15638257831) (lf 954873078608461896) (lf 15638257831) (lf 15638257831))) (node (node (lf 42333143965709) (lf 3440993) (lf 87970862727188) (lf 42333143965709)) (node (lf 59926403915789) (lf 1143993478645252112) (lf 59926403915789) (lf 59926403915789)) (node (lf 1062962225558880396) (lf 7527046293573482151976) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 1648386740300070990) (lf 122608164126734) (lf 1648386740300070990) (lf 1648386740300070990))) (node (node (lf 10134659219) (lf 1116999919636250640) (lf 130852622024752) (lf 10134659219)) (node (lf 64325255864357) (lf 7822131139562495524888) (lf 64325255864357) (lf 64325255864357)) (node (lf 1827033) (lf 1116987273641410604) (lf 1827033) (lf 1827033)) (node (lf 9372063017957968363702) (lf 116011094589482) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 972865490711117960) (lf 810740296400142376) (lf 882808892198256678) (lf 972865490711117960)) (node (lf 34638576115755) (lf 756691601501437980) (lf 34638576115755) (lf 34638576115755)) (node (lf 761933) (lf 900819987475267638) (lf 761933) (lf 761933)) (node (lf 3293449) (lf 130856849883216) (lf 3293449) (lf 3293449)))) (node (node (node (lf 40134925950983) (lf 3350935) (lf 7010501415318493364236) (lf 40134925950983)) (node (lf 22542605918217) (lf 1144019869408149568) (lf 22542605918217) (lf 22542605918217)) (node (lf 99135754527527676485877828) (lf 774706003769131038) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 16712016103) (lf 9371900865823608832078) (lf 16712016103) (lf 16712016103))) (node (node (lf 918828891648401546) (lf 3244397) (lf 801722100888240148) (lf 918828891648401546)) (node (lf 12819194023) (lf 7084324422609508073488) (lf 12819194023) (lf 12819194023)) (node (lf 999912930287337614) (lf 7084369471799921393704) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 1949932) (lf 116009886548010) (lf 1949932) (lf 1949932))) (node (node (lf 83418980840616371454885892) (lf 107213658325020) (lf 747687701318516772) (lf 83418980840616371454885892)) (node (lf 1098981675319574692) (lf 774702702684110872) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 5973385289) (lf 9150512896649229615148) (lf 5973385289) (lf 5973385289)) (node (lf 2056315) (lf 14965735472) (lf 2056315) (lf 2056315))) (node (node (lf 1302559) (lf 819749701120606252) (lf 103365502173226) (lf 1302559)) (node (lf 34638576148511) (lf 819749693805658140) (lf 34638576148511) (lf 34638576148511)) (node (lf 942181) (lf 918839882200645690) (lf 942181) (lf 942181)) (node (lf 3277077) (lf 666607517010395144) (lf 3277077) (lf 3277077)))))) (node (node (node (node (node (lf 90117) (lf 3473689) (lf 87970057486344) (lf 90117)) (node (lf 86441664369572064459407374) (lf 878307491996762156) (lf 8707718980185845383210) (lf 86441664369572064459407374)) (node (lf 12953575607) (lf 954857684640038940) (lf 12953575607) (lf 12953575607)) (node (lf 106994141370981130044981282) (lf 1144019866924613690) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 79790579942186610048679940) (lf 3195205) (lf 765688906225369100) (lf 79790579942186610048679940)) (node (lf 31338833174537) (lf 109962102308936) (lf 31338833174537) (lf 31338833174537)) (node (lf 128106595147913) (lf 7822230222052832739358) (lf 128106595147913) (lf 128106595147913)) (node (lf 16712016101) (lf 1144030862041153620) (lf 16712016101) (lf 16712016101))) (node (node (lf 43432789811215) (lf 3244399) (lf 9002812830075578630164) (lf 43432789811215)) (node (lf 16040419471) (lf 7527082309176361648144) (lf 16040419471) (lf 16040419471)) (node (lf 53331750412365) (lf 864783491727310888) (lf 53331750412365) (lf 53331750412365)) (node (lf 16577896691) (lf 14966587448) (lf 16577896691) (lf 16577896691))) (node (node (lf 117108257235077) (lf 107214463729692) (lf 765702099828031524) (lf 117108257235077)) (node (lf 34638441930803) (lf 774702705234247704) (lf 34638441930803) (lf 34638441930803)) (node (lf 6510288921) (lf 1116987273641721900) (lf 6510288921) (lf 6510288921)) (node (lf 17114816747) (lf 122608297689136) (lf 17114816747) (lf 17114816747)))) (node (node (node (lf 1204363) (lf 3195173) (lf 74772159791112) (lf 1204363)) (node (lf 105563922038928) (lf 107214464090164) (lf 134153036005424) (lf 105563922038928)) (node (lf 106115691421857) (lf 116553870163996) (lf 106115691421857) (lf 106115691421857)) (node (lf 7315726437) (lf 1144050653250650170) (lf 7315726437) (lf 7315726437))) (node (node (lf 110512261177481) (lf 3457357) (lf 882808890453426188) (lf 110512261177481)) (node (lf 128104447385737) (lf 1144027568137027662) (lf 128104447385737) (lf 128104447385737)) (node (lf 13758980235) (lf 1116979577060016158) (lf 13758980235) (lf 13758980235)) (node (lf 7181262891) (lf 1004380791624548364) (lf 7181262891) (lf 7181262891))) (node (node (lf 9346855575561) (lf 3375485) (lf 90170691354660) (lf 9346855575561)) (node (lf 1369121227708629008) (lf 9150485859658302554128) (lf 1369121227708629008) (lf 1369121227708629008)) (node (lf 1728707) (lf 918826689403387944) (lf 1728707) (lf 1728707)) (node (lf 136905641320629) (lf 122606552809508) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 10268893319) (lf 139648916504604) (lf 103365099323428) (lf 10268893319)) (node (lf 1107989974220161190) (lf 864774695634288664) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 679963) (lf 9371810779537410097204) (lf 679963) (lf 679963)) (node (lf 1148553160883421374) (lf 122608297689144) (lf 1148553160883421374) (lf 1148553160883421374)))) (node (node (node (lf 4630814725) (lf 3178801) (lf 855758701360300040) (lf 4630814725)) (node (lf 125905692598437) (lf 107215269134394) (lf 127555966140472) (lf 125905692598437)) (node (lf 97926681115941660810297348) (lf 1144026463994478620) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 15906676901) (lf 9150539929242110165056) (lf 15906676901) (lf 15906676901))) (node (node (lf 11476770955) (lf 3473751) (lf 846774596010393614) (lf 11476770955)) (node (lf 1053936882281627786) (lf 139651063988320) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 100344827939109294114947140) (lf 954849988864278558) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 15906726061) (lf 1004410478438940684) (lf 15906726061) (lf 15906726061))) (node (node (lf 88520417992845) (lf 878294295977984016) (lf 1044928582776586282) (lf 88520417992845)) (node (lf 8929043885775664726162) (lf 864774695634042904) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 9003002017000365523092) (lf 810742497369554988) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 8523800631) (lf 122608164323366) (lf 8523800631) (lf 8523800631))) (node (node (lf 10330573028832560971784) (lf 927831144039825438) (lf 91263223595046) (lf 10330573028832560971784)) (node (lf 31339638497305) (lf 9150503878454858579992) (lf 31339638497305) (lf 31339638497305)) (node (lf 2056395) (lf 1144013269855109172) (lf 2056395) (lf 2056395)) (node (lf 3252619) (lf 129757338894444) (lf 3252619) (lf 3252619)))) (node (node (node (lf 2617368583) (lf 3506487) (lf 87970325921804) (lf 2617368583)) (node (lf 88859811120682653817520134) (lf 927847087293972544) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 15503794375) (lf 7379454321087469649950) (lf 15503794375) (lf 15503794375)) (node (lf 15503777959) (lf 9372062992111659581512) (lf 15503777959) (lf 15503777959))) (node (node (lf 81000834017453136196747268) (lf 3162467) (lf 6272631656766815633428) (lf 81000834017453136196747268)) (node (lf 130304812884139) (lf 9371657637358869921808) (lf 130304812884139) (lf 130304812884139)) (node (lf 61028331806795) (lf 9371720700947792756776) (lf 61028331806795) (lf 61028331806795)) (node (lf 1958119) (lf 1004393986301149204) (lf 1958119) (lf 1958119))) (node (node (lf 15944596496403) (lf 878301993096364056) (lf 104464342564920) (lf 15944596496403)) (node (lf 103915996995749) (lf 6641584554839210524696) (lf 103915996995749) (lf 103915996995749)) (node (lf 2023635) (lf 7822284272944942678060) (lf 2023635) (lf 2023635)) (node (lf 66528306077753) (lf 1004410480452206634) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 3959676955) (lf 107213658472488) (lf 1098981674312433702) (lf 3959676955)) (node (lf 106115557138605) (lf 86867861291036) (lf 106115557138605) (lf 106115557138605)) (node (lf 1826911) (lf 9371864823832450269238) (lf 1826911) (lf 1826911)) (node (lf 3260685) (lf 720652915320127496) (lf 3260685) (lf 3260685))))) (node (node (node (node (lf 155655) (lf 3391773) (lf 738665109437841416) (lf 155655)) (node (lf 8191075032088930599054) (lf 94568939520044) (lf 12616925232) (lf 8191075032088930599054)) (node (lf 17114341567) (lf 864790088797028380) (lf 17114341567) (lf 17114341567)) (node (lf 1876163) (lf 1144024264971190330) (lf 1876163) (lf 1876163))) (node (node (lf 79791760605869320014209030) (lf 3342661) (lf 76969572433932) (lf 79791760605869320014209030)) (node (lf 26940786647049) (lf 1144024269602144328) (lf 26940786647049) (lf 26940786647049)) (node (lf 972888033719779464) (lf 819741997492781086) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 136904835899561) (lf 14966816851) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 9961593089371192508422) (lf 3178869) (lf 855787293226024980) (lf 9961593089371192508422)) (node (lf 16040583311) (lf 819734300911386640) (lf 16040583311) (lf 16040583311)) (node (lf 53331750412305) (lf 1144006672785031208) (lf 53331750412305) (lf 53331750412305)) (node (lf 16577880243) (lf 14966816928) (lf 16577880243) (lf 16577880243))) (node (node (lf 954846693886673028) (lf 13086703644) (lf 8707628904894762926116) (lf 954846693886673028)) (node (lf 65425170178103) (lf 7379508360984463310872) (lf 65425170178103) (lf 65425170178103)) (node (lf 14564368585) (lf 819754094670823476) (lf 14564368585) (lf 14564368585)) (node (lf 1711434936395595868) (lf 127558314950704) (lf 1711434936395595868) (lf 1711434936395595868)))) (node (node (node (lf 1597587) (lf 3326245) (lf 1098953083654111240) (lf 1597587)) (node (lf 417827) (lf 1144021519816441908) (lf 855781789896474674) (lf 417827)) (node (lf 12953567392) (lf 900825483422728220) (lf 12953567392) (lf 12953567392)) (node (lf 7852630117) (lf 900825485033406528) (lf 7852630117) (lf 7852630117))) (node (node (lf 7379454313395251101828) (lf 3440975) (lf 1071960074803331084) (lf 7379454313395251101828)) (node (lf 127554691580040) (lf 1117009268907638868) (lf 127554691580040) (lf 127554691580040)) (node (lf 1679437) (lf 7822284265248361283614) (lf 1679437) (lf 1679437)) (node (lf 16846282987) (lf 122606285062156) (lf 16846282987) (lf 16846282987))) (node (node (lf 44531361898505) (lf 3473789) (lf 1062939682751217700) (lf 44531361898505)) (node (lf 1466419) (lf 9371864802941729341456) (lf 1466419) (lf 1466419)) (node (lf 64327135043605) (lf 9150512894450206359592) (lf 64327135043605) (lf 64327135043605)) (node (lf 136905641074869) (lf 1004410480049553444) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 10671546503) (lf 774708756708950046) (lf 1062939679261130788) (lf 10671546503)) (node (lf 9076653868811560468630) (lf 1116976278525132824) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 104576584825608356753915930) (lf 7822338320538517733428) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 1040449) (lf 127558314950712) (lf 1040449) (lf 1040449)))) (node (node (node (lf 13221568645) (lf 3309873) (lf 1071931485487497224) (lf 13221568645)) (node (lf 125906229502117) (lf 116559171977274) (lf 1099005860212703288) (lf 125906229502117)) (node (lf 117111747289221) (lf 1144027563506122780) (lf 117111747289221) (lf 117111747289221)) (node (lf 7449944167) (lf 9372062987713613070400) (lf 7449944167) (lf 7449944167))) (node (node (lf 11476885643) (lf 3391835) (lf 103363623125006) (lf 11476885643)) (node (lf 59926672416811) (lf 684626314640162832) (lf 59926672416811) (lf 59926672416811)) (node (lf 130305886871693) (lf 1144001175227203614) (lf 130305886871693) (lf 130305886871693)) (node (lf 15906480301) (lf 1071979316256817164) (lf 15906480301) (lf 15906480301))) (node (node (lf 79724123619464) (lf 89619861815312) (lf 97867272699952) (lf 79724123619464)) (node (lf 31339638579237) (lf 1143997876691763224) (lf 31339638579237) (lf 31339638579237)) (node (lf 729111) (lf 7822239236948668891180) (lf 729111) (lf 729111)) (node (lf 16712130791) (lf 1062972118746890278) (lf 16712130791) (lf 16712130791))) (node (node (lf 119307817394325) (lf 1116982328389730334) (lf 1044926379994775590) (lf 119307817394325)) (node (lf 66524816023593) (lf 9371873814539030609944) (lf 66524816023593) (lf 66524816023593)) (node (lf 6510321749) (lf 1116992771199549494) (lf 6510321749) (lf 6510321749)) (node (lf 3318163) (lf 1044957721847988286) (lf 3318163) (lf 3318163)))) (node (node (node (lf 13355786375) (lf 3277113) (lf 1044923083876270092) (lf 13355786375)) (node (lf 127005875314855) (lf 105559559241763) (lf 127005875314855) (lf 127005875314855)) (node (lf 8486430125394151096454) (lf 9371702681051725103134) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 66527500509225) (lf 9150539935839179931724) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 95117487743109) (lf 3211625) (lf 846766899831537684) (lf 95117487743109)) (node (lf 130303739076749) (lf 7600815242275805528080) (lf 130303739076749) (lf 130303739076749)) (node (lf 61028197556239) (lf 7379508369780556333096) (lf 61028197556239) (lf 61028197556239)) (node (lf 17114718443) (lf 122605479067668) (lf 17114718443) (lf 17114718443))) (node (node (lf 29139004497941) (lf 89620398997528) (lf 104466222415934) (lf 29139004497941)) (node (lf 134702322573477) (lf 7379454317788934766616) (lf 134702322573477) (lf 134702322573477)) (node (lf 1826967) (lf 900814489917128748) (lf 1826967) (lf 1826967)) (node (lf 136905641238745) (lf 1062972119015325738) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 15944730714125) (lf 918841537642201128) (lf 1062942977795948586) (lf 15944730714125)) (node (lf 1564735) (lf 810740295393411100) (lf 1564735) (lf 1564735)) (node (lf 778271) (lf 954863183003811894) (lf 778271) (lf 778271)) (node (lf 3375377) (lf 630578719991365640) (lf 3375377) (lf 3375377))))) (node (node (node (node (lf 1138821) (lf 3522845) (lf 846767998537875464) (lf 1138821)) (node (lf 8191210140077751713934) (lf 1116999921515298860) (lf 129749620293680) (lf 8191210140077751713934)) (node (lf 140200551833759) (lf 1116991671687872540) (lf 140200551833759) (lf 140200551833759)) (node (lf 1892547) (lf 113256140750906) (lf 1892547) (lf 1892547))) (node (node (lf 92919001325703) (lf 3457353) (lf 846774595876175884) (lf 92919001325703)) (node (lf 57727112224777) (lf 112163273048140) (lf 57727112224777) (lf 57727112224777)) (node (lf 1044953874296242312) (lf 9150404802561591132190) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 136904835670185) (lf 1004392885984198664) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 10671497359) (lf 3342709) (lf 1062952876085444628) (lf 10671497359)) (node (lf 130854635782286) (lf 79171280125968) (lf 130854635782286) (lf 130854635782286)) (node (lf 53331750363153) (lf 9150449844055423057960) (lf 53331750363153) (lf 53331750363153)) (node (lf 7852679253) (lf 14966587472) (lf 7852679253) (lf 7852679253))) (node (node (lf 1237015) (lf 112161125400604) (lf 855774093315014692) (lf 1237015)) (node (lf 93696104730989123407855654) (lf 810731502253277208) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 14564270233) (lf 98962489425972) (lf 14564270233) (lf 14564270233)) (node (lf 8523735103) (lf 122607492333618) (lf 8523735103) (lf 8523735103)))) (node (node (node (lf 1409359877) (lf 3260711) (lf 74772159856648) (lf 1409359877)) (node (lf 1466531) (lf 900827140072210486) (lf 882808893003563058) (lf 1466531)) (node (lf 614467) (lf 1116998268757737500) (lf 614467) (lf 614467)) (node (lf 7852564517) (lf 7822338327135587500096) (lf 7852564517) (lf 7852564517))) (node (node (lf 1138699) (lf 3375445) (lf 855771899660582926) (lf 1138699)) (node (lf 58827831877675) (lf 1144030866671910996) (lf 58827831877675) (lf 58827831877675)) (node (lf 59928551710789) (lf 900806793335734302) (lf 59928551710789) (lf 59928551710789)) (node (lf 15772246187) (lf 76971384373260) (lf 15772246187) (lf 15772246187))) (node (node (lf 44533509398541) (lf 3383707) (lf 103365234393126) (lf 44533509398541)) (node (lf 92487031319406406334308386) (lf 9150539902853831098384) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 134704738771141) (lf 9371900844932887904296) (lf 134704738771141) (lf 134704738771141)) (node (lf 1117027414004367540) (lf 1071979317867429924) (lf 1117027414004367540) (lf 1117027414004367540))) (node (node (lf 1253401) (lf 878301993499017246) (lf 103365099520036) (lf 1253401)) (node (lf 66524279136309) (lf 864774697781821464) (lf 66524279136309) (lf 66524279136309)) (node (lf 2056413) (lf 7822347327737772490804) (lf 2056413) (lf 2056413)) (node (lf 991297) (lf 130856849883192) (lf 991297) (lf 991297)))) (node (node (node (lf 11074183301) (lf 3375413) (lf 639588118269378572) (lf 11074183301)) (node (lf 8412526037914533249156) (lf 136350381572154) (lf 107764756643908) (lf 8412526037914533249156)) (node (lf 8412670170696942895236) (lf 136347495694364) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 16040927463) (lf 927851480844189768) (lf 16040927463) (lf 16040927463))) (node (node (lf 15944059559947) (lf 3318163) (lf 9002866869972572291086) (lf 15944059559947)) (node (lf 26941055082509) (lf 864770297587531792) (lf 26941055082509) (lf 26941055082509)) (node (lf 130306960629901) (lf 774711498777133096) (lf 130306960629901) (lf 130306960629901)) (node (lf 69826438291535) (lf 950352989393338382) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 1204243) (lf 89619862126608) (lf 10738073648) (lf 1204243)) (node (lf 64324987412517) (lf 6715326495137909162008) (lf 64324987412517) (lf 64324987412517)) (node (lf 974871) (lf 864785690750566444) (lf 974871) (lf 974871)) (node (lf 17114783975) (lf 950357389318963242) (lf 17114783975) (lf 17114783975))) (node (node (lf 972865490711134356) (lf 774711505823563816) (lf 855775192826708006) (lf 972865490711134356)) (node (lf 94300641436780481776877608) (lf 1116976278525444120) (lf 94300641436780481776877608) (lf 94300641436780481776877608)) (node (lf 6241820749) (lf 864791190456238134) (lf 6241820749) (lf 6241820749)) (node (lf 3178761) (lf 1062972120760156228) (lf 3178761) (lf 3178761)))) (node (node (node (lf 13356032135) (lf 3506491) (lf 738667307924226060) (lf 13356032135)) (node (lf 1384489) (lf 1116998271643877440) (lf 1384489) (lf 1384489)) (node (lf 44535120437257) (lf 7084324430306089467934) (lf 44535120437257) (lf 44535120437257)) (node (lf 108807751456828358694338600) (lf 9372062994310682837068) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 774698310208405636) (lf 3342697) (lf 765693303735009300) (lf 774698310208405636)) (node (lf 1062944631225090188) (lf 9371702673355143708688) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 100949364644900102929432590) (lf 9150395800859894513704) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 15973843176) (lf 1062972117538930708) (lf 15973843176) (lf 15973843176))) (node (node (lf 46731190509573) (lf 1144021517937393688) (lf 134153036365940) (lf 46731190509573)) (node (lf 134702859460757) (lf 9371702677753190219800) (lf 134702859460757) (lf 134702859460757)) (node (lf 9076798002143725928598) (lf 9150503889449974857772) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 1121531563521933528) (lf 97862105317424) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 1279072873654468620) (lf 1116999921246863400) (lf 1044928579018096682) (lf 1279072873654468620)) (node (lf 35738356211743) (lf 1116985074618007580) (lf 35738356211743) (lf 35738356211743)) (node (lf 12986944728738600517712) (lf 1144014369366736950) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3424531) (lf 666607514862911496) (lf 3424531) (lf 3424531))))) (node (node (node (node (lf 1138823) (lf 3473695) (lf 765686708812726280) (lf 1138823)) (node (lf 106113677861009) (lf 864790095440904244) (lf 12617121840) (lf 106113677861009)) (node (lf 35738356228145) (lf 100062001020956) (lf 35738356228145) (lf 35738356228145)) (node (lf 1990819) (lf 1117009263874179130) (lf 1990819) (lf 1990819))) (node (node (lf 92919001325701) (lf 3342667) (lf 1044912086343680012) (lf 92919001325701)) (node (lf 57728185999369) (lf 113260637192270) (lf 57728185999369) (lf 57728185999369)) (node (lf 5302214667) (lf 918821190502924318) (lf 5302214667) (lf 5302214667)) (node (lf 7315742795) (lf 122608164077576) (lf 7315742795) (lf 7315742795))) (node (node (lf 10671480967) (lf 3424633) (lf 9003056024455457079316) (lf 10671480967)) (node (lf 35737416605713) (lf 864770299735310352) (lf 35737416605713) (lf 35737416605713)) (node (lf 680003) (lf 7822320299542938452008) (lf 680003) (lf 680003)) (node (lf 7852564565) (lf 950352990869733412) (lf 7852564565) (lf 7852564565))) (node (node (lf 2080563207) (lf 10939531292) (lf 1098968476816900132) (lf 2080563207)) (node (lf 105015642841255) (lf 7822239225953552613400) (lf 105015642841255) (lf 105015642841255)) (node (lf 1007709) (lf 7527136372163099492404) (lf 1007709) (lf 1007709)) (node (lf 140204310388927) (lf 1004410480989077554) (lf 140204310388927) (lf 140204310388927)))) (node (node (node (lf 2483134469) (lf 3195179) (lf 103363220471816) (lf 2483134469)) (node (lf 88255274378863047984037892) (lf 1116999922186387510) (lf 9002866889763781591090) (lf 88255274378863047984037892)) (node (lf 1613893) (lf 1117002666804314140) (lf 1613893) (lf 1613893)) (node (lf 15638241477) (lf 927847082797678656) (lf 15638241477) (lf 15638241477))) (node (node (lf 2885804043) (lf 3490133) (lf 846767998940528654) (lf 2885804043)) (node (lf 10994736873683535806474) (lf 136352529055840) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 59929625501773) (lf 9150503881753393463326) (lf 59929625501773) (lf 59929625501773)) (node (lf 7315693613) (lf 116011094343692) (lf 7315693613) (lf 7315693613))) (node (node (lf 10035389090457605750796) (lf 3539327) (lf 93469226237994) (lf 10035389090457605750796)) (node (lf 133602945179827) (lf 9372062961325334003728) (lf 133602945179827) (lf 133602945179827)) (node (lf 9003002018649834406084) (lf 6715425585324827770924) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 2023543) (lf 122606687027238) (lf 2023543) (lf 2023543))) (node (node (lf 10330573011789929414664) (lf 878307491057238046) (lf 1098981674178215972) (lf 10330573011789929414664)) (node (lf 66524279136297) (lf 900803494800850968) (lf 66524279136297) (lf 66524279136297)) (node (lf 1826971) (lf 954862083492184116) (lf 1826971) (lf 1826971)) (node (lf 3187075) (lf 122608701374532) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1105927) (lf 3522869) (lf 738678309214519308) (lf 1105927)) (node (lf 56628540137479) (lf 900825489529700416) (lf 129754989428816) (lf 56628540137479)) (node (lf 6912811079) (lf 6641584558137745408030) (lf 6912811079) (lf 6912811079)) (node (lf 16577847527) (lf 9150539933640156676168) (lf 16577847527) (lf 16577847527))) (node (node (lf 42334217707533) (lf 3473761) (lf 103364831641620) (lf 42334217707533)) (node (lf 103915460059301) (lf 6641539514444890226704) (lf 103915460059301) (lf 103915460059301)) (node (lf 1062970472097464460) (lf 7600833269868454576168) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 17114718443) (lf 122605076611086) (lf 17114718443) (lf 17114718443))) (node (node (lf 10403094675) (lf 1144021517400522768) (lf 134151156957232) (lf 10403094675)) (node (lf 64325255864341) (lf 711652310450946072) (lf 64325255864341) (lf 64325255864341)) (node (lf 1777863) (lf 1144008871808286764) (lf 1777863) (lf 1777863)) (node (lf 2039929) (lf 122608164356138) (lf 2039929) (lf 2039929))) (node (node (lf 1269787) (lf 878300894658461736) (lf 103365233737766) (lf 1269787)) (node (lf 11585104751532957909018) (lf 774706000279355420) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 6241755165) (lf 9150485880549023481910) (lf 6241755165) (lf 6241755165)) (node (lf 3326217) (lf 1062977070374420584) (lf 3326217) (lf 3326217)))) (node (node (node (lf 22541666230281) (lf 3375425) (lf 8707601870102859120652) (lf 22541666230281)) (node (lf 57727112241189) (lf 1144019866924638272) (lf 57727112241189) (lf 57727112241189)) (node (lf 99135164195684672269221896) (lf 9150359766565317345310) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 15638257865) (lf 1117005965339394126) (lf 15638257865) (lf 15638257865))) (node (node (lf 918828891447050372) (lf 3309933) (lf 103364025516052) (lf 918828891447050372)) (node (lf 11476983951) (lf 7527046280379342618640) (lf 11476983951) (lf 11476983951)) (node (lf 1071978770998050958) (lf 7822239234749645635624) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 1949928) (lf 122606956314666) (lf 1949928) (lf 1949928))) (node (node (lf 99516071190675) (lf 94568939094044) (lf 747687701855387684) (lf 99516071190675)) (node (lf 1098981675319574676) (lf 7084324427007554584600) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 8120901717) (lf 9371873825534146887724) (lf 8120901717) (lf 8120901717)) (node (lf 1040507) (lf 14161510448) (lf 1040507) (lf 1040507))) (node (node (lf 10551960965571011592206) (lf 878301994438541356) (lf 1044938479052324906) (lf 10551960965571011592206)) (node (lf 69823216705591) (lf 94561892663324) (lf 69823216705591) (lf 69823216705591)) (node (lf 876647) (lf 927847081589604410) (lf 876647) (lf 876647)) (node (lf 3326229) (lf 8707529810309797806088) (lf 3326229) (lf 3326229)))))) (node (node (node (node (node (lf 155653) (lf 3490073) (lf 87970057682952) (lf 155653)) (node (lf 88521357615247) (lf 954857689941966892) (lf 9003074050948594499626) (lf 88521357615247)) (node (lf 106115691372703) (lf 94564442800156) (lf 106115691372703) (lf 106115691372703)) (node (lf 1892581) (lf 927851479636181050) (lf 1892581) (lf 1892581))) (node (node (lf 79791760533807327459983364) (lf 3227973) (lf 846770197829599244) (lf 79791760533807327459983364)) (node (lf 57728185999399) (lf 109964249792584) (lf 57728185999399) (lf 57728185999399)) (node (lf 128106595131529) (lf 810734800788160542) (lf 128106595131529) (lf 128106595131529)) (node (lf 15638241481) (lf 9372062998708729348180) (lf 15638241481) (lf 15638241481))) (node (node (lf 43432789794827) (lf 3285391) (lf 103364025581588) (lf 43432789794827)) (node (lf 12819161231) (lf 810727104206766096) (lf 12819161231) (lf 12819161231)) (node (lf 44535523155985) (lf 954855485616898088) (lf 44535523155985) (lf 44535523155985)) (node (lf 16846332147) (lf 12617777235) (lf 16846332147) (lf 16846332147))) (node (node (lf 117110136316053) (lf 100066497314844) (lf 765702100364902436) (lf 117110136316053)) (node (lf 31339772796967) (lf 9150359763266782461976) (lf 31339772796967) (lf 31339772796967)) (node (lf 8120901705) (lf 1144008871808598060) (lf 8120901705) (lf 8120901705)) (node (lf 139654823035114) (lf 116011630624816) (lf 139654823035114) (lf 139654823035114)))) (node (node (node (lf 1335435) (lf 3227941) (lf 1044909887320358920) (lf 1335435)) (node (lf 303139) (lf 1116991674574110772) (lf 1062953972912341040) (lf 303139)) (node (lf 106115624304800) (lf 6442926108) (lf 106115624304800) (lf 106115624304800)) (node (lf 7852597349) (lf 7527172407557188288576) (lf 7852597349) (lf 7852597349))) (node (node (lf 110512261243017) (lf 3539277) (lf 103363488907276) (lf 110512261243017)) (node (lf 92919873962120) (lf 116559172075604) (lf 92919873962120) (lf 92919873962120)) (node (lf 15772278987) (lf 1144001175226892318) (lf 15772278987) (lf 15772278987)) (node (lf 16040960235) (lf 1004384090159480844) (lf 16040960235) (lf 16040960235))) (node (node (lf 26939175854093) (lf 3391869) (lf 103365100175396) (lf 26939175854093)) (node (lf 1369129474381414416) (lf 9371846788543219826704) (lf 1369129474381414416) (lf 1369129474381414416)) (node (lf 1990867) (lf 9150503887250951602216) (lf 1990867) (lf 1990867)) (node (lf 134706483601589) (lf 116011094540324) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 12282175639) (lf 139651063988252) (lf 855774093315080228) (lf 12282175639)) (node (lf 1107989974220161174) (lf 918817891968040984) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 1007691) (lf 900818887963639860) (lf 1007691) (lf 1007691)) (node (lf 9408965512754617893054) (lf 122608700391480) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 9463472261) (lf 3211569) (lf 882780299124572168) (lf 9463472261)) (node (lf 99517145063557) (lf 109964249595962) (lf 129754989428792) (lf 99517145063557)) (node (lf 97926681115943859833552900) (lf 954876376337989660) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 16443547845) (lf 9371900858127027437632) (lf 16443547845) (lf 16443547845))) (node (node (lf 13624254603) (lf 3490135) (lf 103363622928398) (lf 13624254603)) (node (lf 1417261) (lf 1144050655733727352) (lf 1417261) (lf 1417261)) (node (lf 100344237589254090412032012) (lf 9150539910550412492830) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 130307900154029) (lf 122604942393356) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 88520417992841) (lf 810737552788455440) (lf 1062942981286101034) (lf 88520417992841)) (node (lf 1089970077883973778) (lf 954846689523630104) (lf 1089970077883973778) (lf 1089970077883973778)) (node (lf 729171) (lf 9371756731943835041836) (lf 729171) (lf 729171)) (node (lf 7986798647) (lf 1004407181648838694) (lf 7986798647) (lf 7986798647))) (node (node (lf 88520954929301) (lf 954870333990141982) (lf 103365233475622) (lf 88520954929301)) (node (lf 66524279119913) (lf 9371864807339775852568) (lf 66524279119913) (lf 66524279119913)) (node (lf 1663131) (lf 9372062981116543303732) (lf 1663131) (lf 1663131)) (node (lf 3260675) (lf 130856850522222) (lf 3260675) (lf 3260675)))) (node (node (node (lf 9597689991) (lf 3178809) (lf 103364831576076) (lf 9597689991)) (node (lf 12282306727) (lf 927848738507571264) (lf 12282306727) (lf 12282306727)) (node (lf 13490512007) (lf 7822176178857304195102) (lf 13490512007) (lf 13490512007)) (node (lf 9076870068535266164902) (lf 927853679867445324) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 95117487743115) (lf 3228003) (lf 738671705970737172) (lf 95117487743115)) (node (lf 130303739125901) (lf 6641584550441164013584) (lf 130303739125901) (lf 130303739125901)) (node (lf 44535523139599) (lf 6715425583125804515368) (lf 44535523139599) (lf 44535523139599)) (node (lf 17114718415) (lf 950352989795991572) (lf 17114718415) (lf 17114718415))) (node (node (lf 46730922074131) (lf 107212584730648) (lf 10738073656) (lf 46730922074131)) (node (lf 103915996995733) (lf 6715371531134182948888) (lf 103915996995733) (lf 103915996995733)) (node (lf 1728663) (lf 864785692898099244) (lf 1728663) (lf 1728663)) (node (lf 8121032761) (lf 116009885892650) (lf 8121032761) (lf 8121032761))) (node (node (lf 10671579283) (lf 864783498371137576) (lf 93462246850602) (lf 10671579283)) (node (lf 12886450356) (lf 1116979577059786780) (lf 12886450356) (lf 12886450356)) (node (lf 794719) (lf 927841585239539766) (lf 794719) (lf 794719)) (node (lf 3293453) (lf 630578717843881992) (lf 3293453) (lf 3293453))))) (node (node (node (node (lf 548875) (lf 3440925) (lf 846766899026231304) (lf 548875)) (node (lf 8191210140627843104918) (lf 94564442988588) (lf 104457765847088) (lf 8191210140627843104918)) (node (lf 140200686117023) (lf 927840484519739420) (lf 140200686117023) (lf 140200686117023)) (node (lf 1876131) (lf 112156629106746) (lf 1876131) (lf 1876131))) (node (node (lf 79791760605869320014209028) (lf 3375433) (lf 103363488645132) (lf 79791760605869320014209028)) (node (lf 57727649128485) (lf 954875282128011340) (lf 57727649128485) (lf 57727649128485)) (node (lf 1044945627757707400) (lf 7084369466302363254814) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 16712016073) (lf 1004379691844468744) (lf 16712016073) (lf 16712016073))) (node (node (lf 87420906365067) (lf 3195253) (lf 882808890990297108) (lf 87420906365067)) (node (lf 104465014505614) (lf 819734303461523472) (lf 104465014505614) (lf 104465014505614)) (node (lf 53331750395977) (lf 7379562412976084877352) (lf 53331750395977) (lf 53331750395977)) (node (lf 16846315699) (lf 122608298491966) (lf 16846315699) (lf 16846315699))) (node (node (lf 954862087250813074) (lf 105564055535644) (lf 9002776810074652622884) (lf 954862087250813074)) (node (lf 31339772698647) (lf 7527082313574408159256) (lf 31339772698647) (lf 31339772698647)) (node (lf 16711885013) (lf 9150404814656219037748) (lf 16711885013) (lf 16711885013)) (node (lf 2089087) (lf 129757338239024) (lf 2089087) (lf 2089087)))) (node (node (node (lf 7158066364012550996100) (lf 3162407) (lf 801715505831755784) (lf 7158066364012550996100)) (node (lf 1351843) (lf 107214597996598) (lf 1044932977064607794) (lf 1351843)) (node (lf 12953551008) (lf 918839882200645660) (lf 12953551008) (lf 12953551008)) (node (lf 7315693637) (lf 9150485886046581620800) (lf 7315693637) (lf 7315693637))) (node (node (lf 7379454317793297612932) (lf 3457359) (lf 1098981672567603212) (lf 7379454317793297612932)) (node (lf 127554691563656) (lf 1144030862041055267) (lf 127554691563656) (lf 127554691563656)) (node (lf 44535388921925) (lf 864777996316704798) (lf 44535388921925) (lf 44535388921925)) (node (lf 16040943819) (lf 1004392886252634124) (lf 16040943819) (lf 16040943819))) (node (node (lf 44533509398543) (lf 3506557) (lf 765703206855852070) (lf 44533509398543)) (node (lf 32439284441139) (lf 927820694518611984) (lf 32439284441139) (lf 32439284441139)) (node (lf 102762974726248130400632900) (lf 9371873823335123632168) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 134705544077493) (lf 122606553006116) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 12282224791) (lf 878296495940796446) (lf 1098968476816965668) (lf 12282224791)) (node (lf 35737953558581) (lf 1143997876692008984) (lf 35737953558581) (lf 35737953558581)) (node (lf 1827037) (lf 918833286473154612) (lf 1827037) (lf 1827037)) (node (lf 8523817057) (lf 129749620514872) (lf 8523817057) (lf 8523817057)))) (node (node (node (lf 10000375941) (lf 3162419) (lf 1098953083654373384) (lf 10000375941)) (node (lf 6641602578041397330052) (lf 116561319460922) (lf 882809993186279486) (lf 6641602578041397330052)) (node (lf 8412670172896167502018) (lf 116554675683356) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 7047274535) (lf 918844281589432392) (lf 7047274535) (lf 7047274535))) (node (node (lf 13624500363) (lf 3440987) (lf 1044938477173276686) (lf 13624500363)) (node (lf 24741897609229) (lf 9150269686876188377104) (lf 24741897609229) (lf 24741897609229)) (node (lf 130306960629957) (lf 9372062969021915398174) (lf 130306960629957) (lf 130306960629957)) (node (lf 1067481769849749676) (lf 1099000914021089292) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 87970662170764) (lf 107212047859728) (lf 10737877040) (lf 87970662170764)) (node (lf 31339638579221) (lf 6198817661073102192664) (lf 31339638579221) (lf 31339638579221)) (node (lf 680007) (lf 819749696624312364) (lf 680007) (lf 680007)) (node (lf 16712130743) (lf 1099000915765919782) (lf 16712130743) (lf 16712130743))) (node (node (lf 119307817394313) (lf 1116999920575774750) (lf 801731996895559718) (lf 119307817394313)) (node (lf 66524816023577) (lf 954846690329395224) (lf 66524816023577) (lf 66524816023577)) (node (lf 6510321741) (lf 1144014369366425654) (lf 6510321741) (lf 6510321741)) (node (lf 3326211) (lf 1062972120357503038) (lf 3326211) (lf 3326211)))) (node (node (node (lf 11208351879) (lf 3359035) (lf 1062937482385784844) (lf 11208351879)) (node (lf 12282290311) (lf 105564055797824) (lf 12282290311) (lf 12282290311)) (node (lf 1646665) (lf 6641602572536254922782) (lf 1646665) (lf 1646665)) (node (lf 13282196222757368004680) (lf 9371900864724097204300) (lf 13282196222757368004680) (lf 13282196222757368004680))) (node (node (lf 112709673787525) (lf 3228009) (lf 8707601874500905631764) (lf 112709673787525)) (node (lf 130304812884109) (lf 7822176171160722800656) (lf 130304812884109) (lf 130304812884109)) (node (lf 100949364644900102929465414) (lf 7600869298665473605672) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 17114718439) (lf 122608164175892) (lf 17114718439) (lf 17114718439))) (node (node (lf 46731190542357) (lf 107212585041944) (lf 107764757299268) (lf 46731190542357)) (node (lf 134702322573461) (lf 7527028270378879615000) (lf 134702322573461) (lf 134702322573461)) (node (lf 2023623) (lf 9150485875051465343020) (lf 2023623) (lf 2023623)) (node (lf 1121531563521933528) (lf 1071972721200316458) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 1279038238836817932) (lf 92369916264488) (lf 1098971775351783466) (lf 1279038238836817932)) (node (lf 35738356244535) (lf 819747494782369820) (lf 35738356244535) (lf 35738356244535)) (node (lf 1827023) (lf 9150539923744552026166) (lf 1827023) (lf 1827023)) (node (lf 3408145) (lf 846754804398145544) (lf 3408145) (lf 3408145))))) (node (node (node (node (lf 1204357) (lf 3359007) (lf 747672310303211528) (lf 1204357)) (node (lf 88521357598865) (lf 1144008874291871788) (lf 134148203675696) (lf 88521357598865)) (node (lf 17114325151) (lf 1144013269854748700) (lf 17114325151) (lf 17114325151)) (node (lf 1990891) (lf 1117005965339246650) (lf 1990891) (lf 1990891))) (node (node (lf 110511187370119) (lf 3162443) (lf 7010564465713276665868) (lf 110511187370119)) (node (lf 31339370061833) (lf 1117004868713644108) (lf 31339370061833) (lf 31339370061833)) (node (lf 1663051) (lf 9371765731446508404766) (lf 1663051) (lf 1663051)) (node (lf 9150634525732254580904) (lf 950352988990685192) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 113810124972175) (lf 3252619) (lf 1071960075340202004) (lf 113810124972175)) (node (lf 130854635749518) (lf 1116971880478621712) (lf 130854635749518) (lf 130854635749518)) (node (lf 12396576851988690042896) (lf 9371810772940340330536) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 8121131093) (lf 129757338665068) (lf 8121131093) (lf 8121131093))) (node (node (lf 2080579607) (lf 116559171977244) (lf 90165322580004) (lf 2080579607)) (node (lf 93696104730989123407855638) (lf 9150395792063801491480) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 16711884953) (lf 1116991671687921716) (lf 16711884953) (lf 16711884953)) (node (lf 115457101795695841518534718) (lf 122608164421682) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))) (node (node (node (lf 2483101701) (lf 3309863) (lf 1044909887320424456) (lf 2483101701)) (node (lf 1351717) (lf 100066497658934) (lf 1044938479589195826) (lf 1351717)) (node (lf 1614019) (lf 1144019866924613660) (lf 1614019) (lf 1614019)) (node (lf 6778560549) (lf 918839883542921280) (lf 6778560549) (lf 6778560549))) (node (node (lf 1006739467) (lf 3391829) (lf 87970460336142) (lf 1006739467)) (node (lf 58827831861259) (lf 136347495694371) (lf 58827831861259) (lf 58827831861259)) (node (lf 59928551710733) (lf 9150485867354883948574) (lf 59928551710733) (lf 59928551710733)) (node (lf 9224444023324234301610) (lf 122604942131212) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 44533509398537) (lf 3408255) (lf 91270203179046) (lf 44533509398537)) (node (lf 92487031301390908245950482) (lf 9371900831738748370960) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 119311307415701) (lf 1116985074618466344) (lf 119311307415701) (lf 119311307415701)) (node (lf 9150688575524852891828) (lf 1099000915631702052) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 31337759301653) (lf 89620801339422) (lf 1044938478649671716) (lf 31337759301653)) (node (lf 35737953558569) (lf 9150449835259330035736) (lf 35737953558569) (lf 35737953558569)) (node (lf 1810587) (lf 927840485727911988) (lf 1810587) (lf 1810587)) (node (lf 794689) (lf 134155384815672) (lf 794689) (lf 794689)))) (node (node (node (lf 13221666949) (lf 3391797) (lf 720657313635139596) (lf 13221666949)) (node (lf 8412526040113556504708) (lf 136352529055802) (lf 1044942878306795588) (lf 8412526040113556504708)) (node (lf 8412670172895966150788) (lf 139646433230876) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 16577798375) (lf 9150512912042392404040) (lf 16577798375) (lf 16577798375))) (node (node (lf 15944059559941) (lf 3375457) (lf 882783597659455502) (lf 15944059559941)) (node (lf 59926672416805) (lf 79171279880208) (lf 59926672416805) (lf 59926672416805)) (node (lf 1062970472097464516) (lf 7084324435803647606824) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 1648386740300103782) (lf 122605076348942) (lf 1648386740300103782) (lf 1648386740300103782))) (node (node (lf 3422724115) (lf 107212048171024) (lf 127554087092272) (lf 3422724115)) (node (lf 64324987412501) (lf 711652307900809240) (lf 64324987412501) (lf 64324987412501)) (node (lf 103367511432038938879508502) (lf 954857684640153644) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 17114783927) (lf 116009885696042) (lf 17114783927) (lf 17114783927))) (node (node (lf 972861642219094152) (lf 878296496611885096) (lf 91264834273318) (lf 972861642219094152)) (node (lf 94300641405253634983526424) (lf 1143997876692320280) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 761941) (lf 9150449851752004452406) (lf 761941) (lf 761941)) (node (lf 3211529) (lf 1099000917779185732) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1122313) (lf 3277119) (lf 738667308461096972) (lf 1122313)) (node (lf 26940786663461) (lf 1116999922857476160) (lf 26940786663461) (lf 26940786663461)) (node (lf 57729259970569) (lf 7379472335485979164702) (lf 57729259970569) (lf 57729259970569)) (node (lf 13282196222757367775272) (lf 954876377143345230) (lf 13282196222757367775272) (lf 13282196222757367775272))) (node (node (lf 918813498284261508) (lf 3178861) (lf 846770198366470164) (lf 918813498284261508)) (node (lf 1062952877763674252) (lf 6641602564839673528336) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 131405532684431) (lf 9371756729744811786280) (lf 131405532684431) (lf 131405532684431)) (node (lf 15973843176) (lf 122606553661476) (lf 15973843176) (lf 15973843176))) (node (node (lf 46732801187861) (lf 89620801110044) (lf 107762877595716) (lf 46732801187861)) (node (lf 134702322458773) (lf 6641602569237720039448) (lf 134702322458773) (lf 134702322458773)) (node (lf 1777753) (lf 9371864818334892130348) (lf 1777753) (lf 1777753)) (node (lf 136905708339416) (lf 122607492284464) (lf 136905708339416) (lf 136905708339416))) (node (node (lf 10478164980977407000588) (lf 1144006675268616232) (lf 1062942977796014122) (lf 10478164980977407000588)) (node (lf 69823350956087) (lf 1144006672784883740) (lf 69823350956087) (lf 69823350956087)) (node (lf 843877) (lf 9372062982216054931510) (lf 843877) (lf 843877)) (node (lf 3178773) (lf 666607515399782408) (lf 3178773) (lf 3178773))))) (node (node (node (node (lf 1204359) (lf 3490079) (lf 74770549178376) (lf 1204359)) (node (lf 88521290481808) (lf 878307492533633076) (lf 127555966140464) (lf 88521290481808)) (node (lf 4362592305) (lf 1116992771199516700) (lf 4362592305) (lf 4362592305)) (node (lf 1597603) (lf 1144030862041055290) (lf 1597603) (lf 1597603))) (node (node (lf 110511187370117) (lf 3375437) (lf 1062926485121597452) (lf 110511187370117)) (node (lf 92919941079177) (lf 113262784675918) (lf 92919941079177) (lf 92919941079177)) (node (lf 99740291179273090748661770) (lf 927828389891883038) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 7315742763) (lf 1004407179635572744) (lf 7315742763) (lf 7315742763))) (node (node (lf 13892837519) (lf 3449251) (lf 747687708834709540) (lf 13892837519)) (node (lf 35737416572945) (lf 9150449830861283524624) (lf 35737416572945) (lf 35737416572945)) (node (lf 942163) (lf 900812290893873192) (lf 942163) (lf 942163)) (node (lf 7852433461) (lf 1004396186398179364) (lf 7852433461) (lf 7852433461))) (node (node (lf 3691241495) (lf 13087014940) (lf 801730897383931940) (lf 3691241495)) (node (lf 105015642742935) (lf 819738701508034584) (lf 105015642742935) (lf 105015642742935)) (node (lf 761883) (lf 7822284277342989189172) (lf 761883) (lf 761883)) (node (lf 1148555360443678942) (lf 1062972119552196658) (lf 1148555360443678942) (lf 1148555360443678942)))) (node (node (node (lf 4630618117) (lf 3244331) (lf 1044938476770623496) (lf 4630618117)) (node (lf 88255274414891845003001860) (lf 1144014371850010678) (lf 104466221613112) (lf 88255274414891845003001860)) (node (lf 46734412161093) (lf 1144024264971190300) (lf 46734412161093) (lf 46734412161093)) (node (lf 15638241445) (lf 9150512907644345892928) (lf 15638241445) (lf 15638241445))) (node (node (lf 5033517067) (lf 3539285) (lf 7010510423617259749390) (lf 5033517067)) (node (lf 11611234443) (lf 139646433230883) (lf 11611234443) (lf 11611234443)) (node (lf 59928820162573) (lf 9371864810638310735902) (lf 59928820162573) (lf 59928820162573)) (node (lf 7315497005) (lf 122608164110348) (lf 7315497005) (lf 7315497005))) (node (node (lf 10035389090457605750792) (lf 107212047613968) (lf 103365502828586) (lf 10035389090457605750792)) (node (lf 133602945163411) (lf 774702701744455704) (lf 133602945163411) (lf 133602945163411)) (node (lf 8117540287063797563540) (lf 7084360466799689891884) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 8523817079) (lf 103365233762342) (lf 8523817079) (lf 8523817079))) (node (node (lf 10330573028832560988180) (lf 900809546275553310) (lf 8707718976887310499876) (lf 10330573028832560988180)) (node (lf 66524279136281) (lf 9150485864056349065240) (lf 66524279136281) (lf 66524279136281)) (node (lf 1728715) (lf 9150539922645040398388) (lf 1728715) (lf 1728715)) (node (lf 3195139) (lf 14966816848) (lf 3195139) (lf 3195139)))) (node (node (node (lf 1006706695) (lf 3359031) (lf 765699906978791436) (lf 1006706695)) (node (lf 10846928731713944436742) (lf 900827140743299136) (lf 130854501072976) (lf 10846928731713944436742)) (node (lf 4899528711) (lf 6715371534432717832222) (lf 4899528711) (lf 4899528711)) (node (lf 16040911047) (lf 9371900862525073948744) (lf 16040911047) (lf 16040911047))) (node (node (lf 42334217805837) (lf 3490145) (lf 87970862989332) (lf 42334217805837)) (node (lf 95119232770189) (lf 711647909854298128) (lf 95119232770189) (lf 95119232770189)) (node (lf 8707854107422429315212) (lf 7822194198753371848744) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 16040943823) (lf 1062972117136277518) (lf 16040943823) (lf 16040943823))) (node (node (lf 12013707411) (lf 774708756306296856) (lf 97867272749106) (lf 12013707411)) (node (lf 64324987297813) (lf 9150296712871999160344) (lf 64324987297813) (lf 64324987297813)) (node (lf 2023641) (lf 7379562415175108132908) (lf 2023641) (lf 2023641)) (node (lf 66528440295481) (lf 950363986388828202) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 2080612379) (lf 819747502097350696) (lf 1044938478783889446) (lf 2080612379)) (node (lf 11585104751532957843482) (lf 819741997224149020) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 761885) (lf 9371846809433940754486) (lf 761885) (lf 761885)) (node (lf 3178765) (lf 1071986468652433516) (lf 3178765) (lf 3178765)))) (node (node (node (lf 40133852274697) (lf 3408193) (lf 846767998806310924) (lf 40133852274697)) (node (lf 31339370061863) (lf 1144021520621748288) (lf 31339370061863) (lf 31339370061863)) (node (lf 99135754527523827993837576) (lf 9371720695450234617886) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 15638257833) (lf 1144027563506270286) (lf 15638257833) (lf 15638257833))) (node (node (lf 918828891648401540) (lf 3342701) (lf 1062930883168043028) (lf 918828891648401540)) (node (lf 16040419495) (lf 774698307187736592) (lf 16040419495) (lf 16040419495)) (node (lf 1071978770998018190) (lf 819747497601056808) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 1933544) (lf 10738098224) (lf 1933544) (lf 1933544))) (node (node (lf 117108257235091) (lf 107213926793244) (lf 846768000416923684) (lf 117108257235091)) (node (lf 1098977826827436180) (lf 7379472332187444281368) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 5973385241) (lf 954857685445673004) (lf 5973385241) (lf 5973385241)) (node (lf 1007675) (lf 14966816816) (lf 1007675) (lf 1007675))) (node (node (lf 10551960982613777399830) (lf 94568939208748) (lf 1062952877561839658) (lf 10551960982613777399830)) (node (lf 69823216705567) (lf 864785690750451740) (lf 69823216705567) (lf 69823216705567)) (node (lf 942183) (lf 954868679756480570) (lf 942183) (lf 942183)) (node (lf 3375385) (lf 8781316786604770230280) (lf 3375385) (lf 3375385)))))) (node (node (node (node (node (lf 286725) (lf 3522841) (lf 1062937482117349384) (lf 286725)) (node (lf 105014166282391) (lf 954870334929666092) (lf 97860293378096) (lf 105014166282391)) (node (lf 140200686117047) (lf 1116987273641295900) (lf 140200686117047) (lf 140200686117047)) (node (lf 1925349) (lf 109957605818426) (lf 1925349) (lf 1925349))) (node (node (lf 79791760605864921497911300) (lf 3260741) (lf 7010528436916257636364) (lf 79791760605864921497911300)) (node (lf 57727112241161) (lf 1117002669690388552) (lf 57727112241161) (lf 57727112241161)) (node (lf 128107668906121) (lf 9150395795362336374814) (lf 128107668906121) (lf 128107668906121)) (node (lf 15638241449) (lf 1144050653250650208) (lf 15638241449) (lf 15638241449))) (node (node (lf 43432789794823) (lf 3342703) (lf 1044916484390191124) (lf 43432789794823)) (node (lf 16040583335) (lf 9150395787665754980368) (lf 16040583335) (lf 16040583335)) (node (lf 53331750412361) (lf 92365419659304) (lf 53331750412361) (lf 53331750412361)) (node (lf 16443662515) (lf 14161510560) (lf 16443662515) (lf 16443662515))) (node (node (lf 117110136283269) (lf 107214597963804) (lf 846770199440212004) (lf 117110136283269)) (node (lf 65424767508531) (lf 9371720692151699734552) (lf 65424767508531) (lf 65424767508531)) (node (lf 5973286937) (lf 9372062976718496792620) (lf 5973286937) (lf 5973286937)) (node (lf 1007725) (lf 122608700391472) (lf 1007725) (lf 1007725)))) (node (node (node (lf 1597579) (lf 3260709) (lf 1062924286098276360) (lf 1597579)) (node (lf 319523) (lf 1116999922052169780) (lf 1099008059235991600) (lf 319523)) (node (lf 12953567420) (lf 136347495383068) (lf 12953567420) (lf 12953567420)) (node (lf 7047258181) (lf 7600959383852160712768) (lf 7047258181) (lf 7047258181))) (node (node (lf 6198790635083801870468) (lf 3359055) (lf 1044938477039058956) (lf 6198790635083801870468)) (node (lf 127554691580068) (lf 116561319559252) (lf 127554691580068) (lf 127554691580068)) (node (lf 13893197963) (lf 7527136360068471586846) (lf 13893197963) (lf 13893197963)) (node (lf 15906726091) (lf 87970326142988) (lf 15906726091) (lf 15906726091))) (node (node (lf 44531361898509) (lf 3416479) (lf 90170691551268) (lf 44531361898509)) (node (lf 1369129474381381648) (lf 918813495263854608) (lf 1369129474381381648) (lf 1369129474381381648)) (node (lf 1728659) (lf 9371864816135868874792) (lf 1728659) (lf 1728659)) (node (lf 136905641205973) (lf 122608164306980) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 10671546515) (lf 756694358199435294) (lf 90165322645540) (lf 10671546515)) (node (lf 1107986125593821334) (lf 954846689523875864) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 614427) (lf 9150485879449511854132) (lf 614427) (lf 614427)) (node (lf 1040505) (lf 14965932088) (lf 1040505) (lf 1040505)))) (node (node (node (lf 10000343173) (lf 3244337) (lf 1044909887320621064) (lf 10000343173)) (node (lf 125906229469349) (lf 112163272884282) (lf 134153036005432) (lf 125906229469349)) (node (lf 117111747322053) (lf 113256140750876) (lf 117111747322053) (lf 117111747322053)) (node (lf 16443547813) (lf 1116998268757999680) (lf 16443547813) (lf 16443547813))) (node (node (lf 10403045515) (lf 3539287) (lf 855761998687174670) (lf 10403045515)) (node (lf 26941055131685) (lf 1144050657881211000) (lf 26941055131685) (lf 26941055131685)) (node (lf 100344827939109294114947084) (lf 9371900839435329765406) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 15906676941) (lf 1044957718492545036) (lf 15906676941) (lf 15906676941))) (node (node (lf 88520417976457) (lf 819744752043212816) (lf 1071950180540858410) (lf 88520417976457)) (node (lf 1089971177395601554) (lf 83569326391320) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 729159) (lf 819749694074175532) (lf 729159) (lf 729159)) (node (lf 16712130803) (lf 1004410480183771174) (lf 16712130803) (lf 16712130803))) (node (node (lf 88520954929289) (lf 89620801650718) (lf 855775192826642470) (lf 88520954929289)) (node (lf 66524279119897) (lf 927825092565123096) (lf 66524279119897) (lf 66524279119897)) (node (lf 2056347) (lf 864791188308705334) (lf 2056347) (lf 2056347)) (node (lf 3285391) (lf 134155385405556) (lf 3285391) (lf 3285391)))) (node (node (node (lf 10134560903) (lf 3211577) (lf 882793497290637324) (lf 10134560903)) (node (lf 11342766215) (lf 954868685058244672) (lf 11342766215) (lf 11342766215)) (node (lf 15503843527) (lf 756691605259616286) (lf 15503843527) (lf 15503843527)) (node (lf 1908841) (lf 9150512914241415659596) (lf 1908841) (lf 1908841))) (node (node (lf 112709673787531) (lf 3309923) (lf 6567779561946705330196) (lf 112709673787531)) (node (lf 103915460010125) (lf 7084306408210998558736) (lf 103915460010125) (lf 103915460010125)) (node (lf 61028331806735) (lf 810740295796162600) (lf 61028331806735) (lf 61028331806735)) (node (lf 2089199) (lf 1004396185324437524) (lf 2089199) (lf 2089199))) (node (node (lf 46731190509587) (lf 864780748853870616) (lf 127554087092280) (lf 46731190509587)) (node (lf 134702859460787) (lf 756688304174596120) (lf 134702859460787) (lf 134702859460787)) (node (lf 1827015) (lf 9150449846254446313516) (lf 1827015) (lf 1827015)) (node (lf 113643491687329514818043960) (lf 1044951123436044330) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 10671579275) (lf 878307491728326696) (lf 103365501911082) (lf 10671579275)) (node (lf 12886450348) (lf 1144001175226662940) (lf 12886450348) (lf 12886450348)) (node (lf 778319) (lf 9150512902146787754038) (lf 778319) (lf 778319)) (node (lf 3162383) (lf 846753704886501384) (lf 3162383) (lf 3162383))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3473693) (lf 747672308155727880) (lf 77978150488493595035746308)) (node (lf 8191210140627843104910) (lf 107213927219244) (lf 5369167920) (lf 8191210140627843104910)) (node (lf 12819292319) (lf 954862082686615580) (lf 12819292319) (lf 12819292319)) (node (lf 1925351) (lf 1117004865827602490) (lf 1925351) (lf 1925351))) (node (node (lf 84122371432583) (lf 3408201) (lf 855760899175481356) (lf 84122371432583)) (node (lf 31338833158153) (lf 954875284275494988) (lf 31338833158153) (lf 31338833158153)) (node (lf 8560262138234951729288) (lf 7822239229252087496734) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 16712016041) (lf 1004380791356112904) (lf 16712016041) (lf 16712016041))) (node (node (lf 9731956875) (lf 3228021) (lf 103364025778196) (lf 9731956875)) (node (lf 130854635782310) (lf 9150404794865009737744) (lf 130854635782310) (lf 130854635782310)) (node (lf 44535388905489) (lf 7822284270745919422504) (lf 44535388905489) (lf 44535388905489)) (node (lf 9224480056519836713138) (lf 122608701145156) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 954862087049461892) (lf 107215269134364) (lf 90163711967268) (lf 954862087049461892)) (node (lf 65424633258023) (lf 7600869289869380583448) (lf 65424633258023) (lf 65424633258023)) (node (lf 14564368537) (lf 9371765743541136310324) (lf 14564368537) (lf 14564368537)) (node (lf 8523833455) (lf 130856849883184) (lf 8523833455) (lf 8523833455)))) (node (node (node (lf 1089541) (lf 3211559) (lf 103363220275208) (lf 1089541)) (node (lf 1368227) (lf 864791194952532022) (lf 1098976173398360114) (lf 1368227)) (node (lf 1597507) (lf 954868679756480540) (lf 1597507) (lf 1597507)) (node (lf 7315693605) (lf 9371846814931498893376) (lf 7315693605) (lf 7315693605))) (node (node (lf 7379454317793767399558) (lf 3539279) (lf 765699907113009166) (lf 7379454317793767399558)) (node (lf 1400875) (lf 1144030864524427348) (lf 1400875) (lf 1400875)) (node (lf 59928820162635) (lf 9150449838557864919070) (lf 59928820162635) (lf 59928820162635)) (node (lf 16040943787) (lf 950352989259120652) (lf 16040943787) (lf 16040943787))) (node (node (lf 26939175837705) (lf 3539325) (lf 91270202916902) (lf 26939175837705)) (node (lf 32439284424723) (lf 9150512881256066826256) (lf 32439284424723) (lf 32439284424723)) (node (lf 102762089264516544363790356) (lf 954855486422417448) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 1117027414004498644) (lf 1044957720103157796) (lf 1117027414004498644) (lf 1117027414004498644))) (node (node (lf 12282159239) (lf 810737553727979550) (lf 855787294299766820) (lf 12282159239)) (node (lf 31339772813353) (lf 7379562404179991855128) (lf 31339772813353) (lf 31339772813353)) (node (lf 1810643) (lf 9150503893848021368884) (lf 1810643) (lf 1810643)) (node (lf 8523620417) (lf 129757338239032) (lf 8523620417) (lf 8523620417)))) (node (node (node (lf 11074117765) (lf 3195187) (lf 639588116658765836) (lf 11074117765)) (node (lf 8412526040113757855906) (lf 10939531322) (lf 104466221760574) (lf 8412526040113757855906)) (node (lf 7822338331541218279556) (lf 1117009263874179100) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 7449927751) (lf 9150503904843137646664) (lf 7449927751) (lf 7449927751))) (node (node (lf 7453250302387237781643) (lf 3490139) (lf 1062952875682791438) (lf 7453250302387237781643)) (node (lf 59926403964965) (lf 9371630615761105649680) (lf 59926403964965) (lf 59926403964965)) (node (lf 121509793800333) (lf 6641602578033813061672) (lf 121509793800333) (lf 121509793800333)) (node (lf 1957999) (lf 122606285078542) (lf 1957999) (lf 1957999))) (node (node (lf 87970662170760) (lf 878307490117713936) (lf 12617777200) (lf 87970662170760)) (node (lf 64325255864371) (lf 6346391613663047041048) (lf 64325255864371) (lf 64325255864371)) (node (lf 679959) (lf 9150404810258172526636) (lf 679959) (lf 679959)) (node (lf 17114783987) (lf 116009885630506) (lf 17114783987) (lf 17114783987))) (node (node (lf 720660063086346376) (lf 1144003926154002462) (lf 846774597621006374) (lf 720660063086346376)) (node (lf 66524279021593) (lf 9150539907251877609496) (lf 66524279021593) (lf 66524279021593)) (node (lf 794717) (lf 7379562420672666271798) (lf 794717) (lf 794717)) (node (lf 3350935) (lf 1099000917376532542) (lf 3350935) (lf 3350935)))) (node (node (node (lf 13355835527) (lf 3391803) (lf 1098966279404814348) (lf 13355835527)) (node (lf 15503646887) (lf 105559559266368) (lf 15503646887) (lf 15503646887)) (node (lf 40136939708425) (lf 6715389548831227346974) (lf 40136939708425) (lf 40136939708425)) (node (lf 13282196222757368004648) (lf 1117004865827766348) (lf 13282196222757368004648) (lf 13282196222757368004648))) (node (node (lf 112711552868493) (lf 3260777) (lf 9002749779680795328532) (lf 112711552868493)) (node (lf 846771849111306380) (lf 756683908678221840) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 100948774286038799349235726) (lf 7822230227550390878248) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 17114718415) (lf 1004407180440879124) (lf 17114718415) (lf 17114718415))) (node (node (lf 46730922074117) (lf 1116999920173121560) (lf 12617777232) (lf 46730922074117)) (node (lf 103915996881045) (lf 7822176175558769311768) (lf 103915996881045) (lf 103915996881045)) (node (lf 1630359) (lf 9371846803936382615596) (lf 1630359) (lf 1630359)) (node (lf 136905708437736) (lf 1098994318964588586) (lf 136905708437736) (lf 136905708437736))) (node (node (lf 10478164980977407000588) (lf 107213658783784) (lf 846774597889441834) (lf 10478164980977407000588)) (node (lf 35738356244511) (lf 864783491727163420) (lf 35738356244511) (lf 35738356244511)) (node (lf 2089183) (lf 9371900852629469298742) (lf 2089183) (lf 2089183)) (node (lf 3457297) (lf 639585919246123016) (lf 3457297) (lf 3457297))))) (node (node (node (node (lf 1335429) (lf 3408159) (lf 8560036922513145774088) (lf 1335429)) (node (lf 106113677910169) (lf 1144021519279570988) (lf 104466221613104) (lf 106113677910169)) (node (lf 1144019871287656606) (lf 864791188308672540) (lf 1144019871287656606) (lf 1144019871287656606)) (node (lf 1925315) (lf 1144027563506122810) (lf 1925315) (lf 1925315))) (node (node (lf 84122371432581) (lf 3244363) (lf 103363488710668) (lf 84122371432581)) (node (lf 57728186064937) (lf 1117004870861127756) (lf 57728186064937) (lf 57728186064937)) (node (lf 5302231115) (lf 864777994169171998) (lf 5302231115) (lf 5302231115)) (node (lf 1925227) (lf 122604673695752) (lf 1925227) (lf 1925227))) (node (node (lf 13892722831) (lf 3375481) (lf 1098981673104474132) (lf 13892722831)) (node (lf 35737416605737) (lf 1143993478645497872) (lf 35737416605737) (lf 35737416605737)) (node (lf 12396644407632368042000) (lf 7527172394363048755240) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 8121131061) (lf 130856850292846) (lf 8121131061) (lf 8121131061))) (node (node (lf 3691192343) (lf 116561319460892) (lf 1044925280483147812) (lf 3691192343)) (node (lf 93696104730989123407757334) (lf 9371756720948718764056) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1117012018828214424) (lf 1144013269854797876) (lf 1117012018828214424) (lf 1117012018828214424)) (node (lf 140204578889919) (lf 855781791305809970) (lf 140204578889919) (lf 140204578889919)))) (node (node (node (lf 4630585349) (lf 3326247) (lf 1098953083654176776) (lf 4630585349)) (node (lf 88253503491431971867082756) (lf 107214598307894) (lf 1062952878098710578) (lf 88253503491431971867082756)) (node (lf 1630403) (lf 954873077803057180) (lf 1630403) (lf 1630403)) (node (lf 15906709733) (lf 9150503900445091135552) (lf 15906709733) (lf 15906709733))) (node (node (lf 2885787659) (lf 3424597) (lf 1098966279539032078) (lf 2885787659)) (node (lf 10994520700901422022666) (lf 136350381572192) (lf 10994520700901422022666) (lf 10994520700901422022666)) (node (lf 59928820162629) (lf 9371846796239801221150) (lf 59928820162629) (lf 59928820162629)) (node (lf 1941613) (lf 1004400582834143244) (lf 1941613) (lf 1941613))) (node (node (lf 10035244958226898321416) (lf 3441023) (lf 93469226172458) (lf 10035244958226898321416)) (node (lf 92487031319405306755432466) (lf 1116971880478933008) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 134704738771093) (lf 1144006672785342504) (lf 134704738771093) (lf 134704738771093)) (node (lf 1103514964915290292) (lf 950352991003951142) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 31337759285257) (lf 107212987383838) (lf 1062952877159186468) (lf 31337759285257)) (node (lf 35737953558553) (lf 9371810764144247308312) (lf 35737953558553) (lf 35737953558553)) (node (lf 1827019) (lf 9150512901047276126260) (lf 1827019) (lf 1827019)) (node (lf 8120967233) (lf 104466221785150) (lf 8120967233) (lf 8120967233)))) (node (node (node (lf 13221798021) (lf 3424565) (lf 846758103201513484) (lf 13221798021)) (node (lf 1368103) (lf 139648916504634) (lf 1062957276816310340) (lf 1368103)) (node (lf 1630279) (lf 1144050653250650140) (lf 1630279) (lf 1630279)) (node (lf 15638257863) (lf 9371873840927309676616) (lf 15638257863) (lf 15638257863))) (node (node (lf 24740957921293) (lf 3408225) (lf 765699907515662356) (lf 24740957921293)) (node (lf 59926672416781) (lf 1116971880478375952) (lf 59926672416781) (lf 59926672416781)) (node (lf 990904631520952460) (lf 7379472340983537303592) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 1648386740300103758) (lf 122605076414478) (lf 1648386740300103758) (lf 1648386740300103758))) (node (node (lf 82814444134824463330082835) (lf 1116982327450206224) (lf 129753110380592) (lf 82814444134824463330082835)) (node (lf 31339638464533) (lf 7084261376612771282968) (lf 31339638464533) (lf 31339638464533)) (node (lf 1777875) (lf 94564442914860) (lf 1777875) (lf 1777875)) (node (lf 16577781943) (lf 122606955462698) (lf 16577781943) (lf 16577781943))) (node (node (lf 972865490711134344) (lf 810740302842593320) (lf 1044926379994841126) (lf 972865490711134344)) (node (lf 94300641436780481642561560) (lf 9372062965723380514840) (lf 94300641436780481642561560) (lf 94300641436780481642561560)) (node (lf 6241820701) (lf 9371810780636921724982) (lf 6241820701) (lf 6241820701)) (node (lf 3227913) (lf 127558314950736) (lf 3227913) (lf 3227913)))) (node (node (node (lf 22541129293831) (lf 3326271) (lf 846766899294666764) (lf 22541129293831)) (node (lf 31338833174565) (lf 1144019866924613667) (lf 31338833174565) (lf 31338833174565)) (node (lf 57729796874249) (lf 7822194193255813709854) (lf 57729796874249) (lf 57729796874249)) (node (lf 13282196222757233557544) (lf 9150539936938691559502) (lf 13282196222757233557544) (lf 13282196222757233557544))) (node (node (lf 7527046280383705464964) (lf 3195245) (lf 8707628896098669903892) (lf 7527046280383705464964)) (node (lf 1062952877763625100) (lf 6715389541134645952528) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 1071978770998051014) (lf 819747495050919976) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 15973843176) (lf 122606687879206) (lf 15973843176) (lf 15973843176))) (node (node (lf 83418980840614172431630340) (lf 107212987154460) (lf 127554087092304) (lf 83418980840614172431630340)) (node (lf 846776247694688404) (lf 6715389545532692463640) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 6510288981) (lf 927836087681400876) (lf 6510288981) (lf 6510288981)) (node (lf 136905574121688) (lf 5570494512) (lf 136905574121688) (lf 136905574121688))) (node (node (lf 1279072873654419468) (lf 1144021519011135528) (lf 882808892466692138) (lf 1279072873654419468)) (node (lf 69823350956063) (lf 810742494416699420) (lf 69823350956063) (lf 69823350956063)) (node (lf 876645) (lf 900825483422728250) (lf 876645) (lf 876645)) (node (lf 3195157) (lf 846758102933078024) (lf 3195157) (lf 3195157))))) (node (node (node (node (lf 1335431) (lf 3522847) (lf 103363220209672) (lf 1335431)) (node (lf 105563922088088) (lf 954862087988478004) (lf 129754989428784) (lf 105563922088088)) (node (lf 4362543153) (lf 1144014369366392860) (lf 4362543153) (lf 4362543153)) (node (lf 8929278100447367282850) (lf 136347495694394) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 92919001391241) (lf 3391821) (lf 1071933684510556172) (lf 92919001391241)) (node (lf 128104447402149) (lf 1117005968225271886) (lf 128104447402149) (lf 128104447402149)) (node (lf 13893214411) (lf 954849988058759198) (lf 13893214411) (lf 13893214411)) (node (lf 7449960491) (lf 116007604191240) (lf 7449960491) (lf 7449960491))) (node (node (lf 7600770206283894702214) (lf 3187075) (lf 765702107344224292) (lf 7600770206283894702214)) (node (lf 11215908654132547092496) (lf 9371810759746200797200) (lf 11215908654132547092496) (lf 11215908654132547092496)) (node (lf 679955) (lf 9150485872852442087464) (lf 679955) (lf 679955)) (node (lf 112434528969722038816768052) (lf 122606552743972) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 10268893331) (lf 136350381572124) (lf 846774597486788644) (lf 10268893331)) (node (lf 135802505322663) (lf 9150404799263056248856) (lf 135802505322663) (lf 135802505322663)) (node (lf 778267) (lf 864790090944610356) (lf 778267) (lf 778267)) (node (lf 1148555360443547838) (lf 14161510456) (lf 1148555360443547838) (lf 1148555360443547838)))) (node (node (node (lf 2483200005) (lf 3309867) (lf 1062952875280138248) (lf 2483200005)) (node (lf 88255274414894044026257412) (lf 1144021519950659638) (lf 107764756545592) (lf 88255274414894044026257412)) (node (lf 55531042054213) (lf 112156629106716) (lf 55531042054213) (lf 55531042054213)) (node (lf 16443613413) (lf 9371873836529263165504) (lf 16443613413) (lf 16443613413))) (node (node (lf 9597722763) (lf 3359063) (lf 846770197963816974) (lf 9597722763)) (node (lf 15772000427) (lf 139648916504672) (lf 15772000427) (lf 15772000427)) (node (lf 51132458639373) (lf 927828391100006430) (lf 51132458639373) (lf 51132458639373)) (node (lf 13429720636300764741676) (lf 950363984375562252) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 10035389090457605734408) (lf 734173610343907344) (lf 882798996190953514) (lf 10035389090457605734408)) (node (lf 819754100241744018) (lf 819738698689249304) (lf 819754100241744018) (lf 819754100241744018)) (node (lf 9003002018649834406036) (lf 7527082324569524437036) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 8121147447) (lf 116011094556710) (lf 8121147447) (lf 8121147447))) (node (node (lf 84628054252196339615170568) (lf 900827138461597726) (lf 9003074047650059616292) (lf 84628054252196339615170568)) (node (lf 35737953542185) (lf 9371846792941266337816) (lf 35737953542185) (lf 35737953542185)) (node (lf 2056403) (lf 9371900851529957670964) (lf 2056403) (lf 2056403)) (node (lf 3219847) (lf 127558315638888) (lf 3219847) (lf 3219847)))) (node (node (node (lf 2617319431) (lf 3408183) (lf 87970325856268) (lf 2617319431)) (node (lf 10847144912192706764834) (lf 918839888039215168) (lf 1071984267280367720) (lf 10847144912192706764834)) (node (lf 6912860231) (lf 756691602709479454) (lf 6912860231) (lf 6912860231)) (node (lf 16040911015) (lf 1117002666804510792) (lf 16040911015) (lf 16040911015))) (node (node (lf 80999653353768227677749252) (lf 3514795) (lf 1062937482922655764) (lf 80999653353768227677749252)) (node (lf 130303739125925) (lf 711647912404434960) (lf 130303739125925) (lf 130303739125925)) (node (lf 1062970472097415308) (lf 774711501327269928) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 1958123) (lf 122606285127700) (lf 1958123) (lf 1958123))) (node (node (lf 7748434236364146507923) (lf 878296495538143256) (lf 103366039699506) (lf 7748434236364146507923)) (node (lf 11363716797751741530132) (lf 9371657641756916432920) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 1777815) (lf 7527136367765052981292) (lf 1777815) (lf 1777815)) (node (lf 8121131113) (lf 1004407181917274154) (lf 8121131113) (lf 8121131113))) (node (node (lf 1946378251) (lf 878301994170105896) (lf 1062952877293404198) (lf 1946378251)) (node (lf 11585104749883086422042) (lf 864777994168942620) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 14832804045) (lf 918834385984782390) (lf 14832804045) (lf 14832804045)) (node (lf 3195149) (lf 1099008066416705644) (lf 3195149) (lf 3195149)))) (node (node (node (lf 40134926016521) (lf 3547567) (lf 7010510422517748121612) (lf 40134926016521)) (node (lf 26940786663433) (lf 954873083104755784) (lf 26940786663433) (lf 26940786663433)) (node (lf 99135754527527676485877768) (lf 6715425577628246376478) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 136904835915977) (lf 9372062995410194464846) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 1171471) (lf 3162479) (lf 801722101290909716) (lf 1171471)) (node (lf 12819193999) (lf 9150359758868735950864) (lf 12819193999) (lf 12819193999)) (node (lf 8781650092016033906830) (lf 9150404808059149271080) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 1990771) (lf 14966587440) (lf 1990771) (lf 1990771))) (node (node (lf 117110136283283) (lf 98966985670684) (lf 747687703466000420) (lf 117110136283283)) (node (lf 1098981675319459988) (lf 7600833261072361553944) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 6510288969) (lf 9150539918246993887276) (lf 6510288969) (lf 6510288969)) (node (lf 8523833403) (lf 104459175182384) (lf 8523833403) (lf 8523833403))) (node (node (lf 10551960982613777399822) (lf 107213926907948) (lf 1071960076816597034) (lf 10551960982613777399822)) (node (lf 69823216672799) (lf 900814488306286620) (lf 69823216672799) (lf 69823216672799)) (node (lf 843843) (lf 105559559241786) (lf 843843) (lf 843843)) (node (lf 3408153) (lf 765699906710355976) (lf 3408153) (lf 3408153)))))))
set_option maxRecDepth 524288 in
private def p38649 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x40cc38082c301923fbc0928155200a08ac15b827301c6408c1f3841908460c9c821884307064b363dd884d06694b2e81182c920360b14116801305850ade811822d056e0b149658251009e3fac16492cd20354b2e15b82c5256a411421880e32046188432186472092413416b82cb1fd6406c81d804f255a030c1b783631ff240b481980fb0a56010425587c70889201e48f884c8fa31f444034e9f8b86136a69fc851122a20f215bc2b72075244621a84548f9701cc2b944f5910e241448842b789ea4134811822d1d3e1f2c1b78ff920660adc02782e704a24ad431e9045208e14ac14b876319ba4b2c67042b78f9640cc1b1902d06de3fe427a904d01c63fac01c8d3f256a411421886310a561f1c22284ab056e1304824864325631aa436642b79fd634fc95a904509ea413431887cb06de3fe401c84310a56038c1b1902d20661f1c22281550e02408c80d82b70f761fd4421890b02ee05e438f80d9079e0f3418f42b7816e1f2c1b78ff906c640b40aa84f5209a1c04115903301c6408c41c884d056e0aec19a92d90d3e0e14821904b060e40523e3c1550e0208ac44088870f761f1c42687f912224abe95783349a7f1f2c1b78ff900720d8c816815509ea4134380822b2066038c16d82e90492092c80d90490d3a02dc31582bb107220f43dd87c30fea23d44858851066a34fc25584c1208a10d422a8529255f1c7c1de81769a7f1afc82447cb89ea41340718afb208a18c43e5864320924ab47f584d9098234fc16d87e520354ab6116804f05ce09323f2c69d04524b8a3e5c4f5209a2bec8228631086208b4127825305b60b9c174802f00a6406c7f590491ff208a405b869d098214ac15d84451072247c44044f5845a191c27a903b06e20b6c12744f58c8e08b427a824f06e240ea27ad03b20364c04824869d04520dc41738afb1fd6411405b84c10c5a4aba071c4f50fca0b143e5904d2602038a3e5c34909ea08b497e825300a63fe40278feb005e1f941628afb208a10c4958863120760b6c174901b20921f2c05b84c105764b2495652fd8fca4bac3f282c509ea190c982901b20921f2c310834915f6411495892e3816e1304957c6bf11ea1eec41c82ba8fcb13d41a49023045a093c1268643009e412498187e489eb0d2411692e3206613d481692af209a0d6c97e52a9845a4aa2984d30120914b8e95882c525da406c81d82e71fd602dc17490492066406c34e82bb10721eec42192e291fb1f3c47e5307923e20b2958c22920364bb4115902d069208b495892fd9ff2014c0ae92fca60b4bb43f2530385ae3faa980c2e920754bae7f582e720752bee11680570c92094a3f2c0e3209a0d24116824d00a64bac7fc47cba0920d24811822d0d321a74825901b25da4ad41269045009e3fac26c830309822bea071d049069208b4323824f04a600bc027805700a63fac8228ff901c61a7498040e3a09218b426084310d7e23e447d87c30f9622143f2844502ea038c05b9301a5da406a418c7c310614bfe02782548cbb0b14811822d0026030c12a8feb0c860b5c82444f5869208b41a6834f1ff24134029864704a901be21b806f09ea197423552fd84aa18241a252fb8d3a0ae297cc83925ef1eec97ac84306414b9e16292e720454bce96f9042a5e30c84977c82d123e210a976c2db20754ac6116834925614b360278feb0026408c11682d7259a4122975c35b20654ba611686470e0e095400a8342a5cf0adc15c8feb0d3a0bac82452e5a5a611b433a52e384e6408c970c41f06410ade05b82c9056d4abe11692aea5bf106c19052dd905e4b6e490883aa5b30f6496bd02d06c640ea96ac22d06c64aa2969c43500ae192422852d18a5214ac82292cf886a015c3248452a59b1aa416152cb8b1a1502964c91f10714b1e41792c59242213a961c22b0016016c19a838104e1124e1158285070a124a960d2a5257f20b43dd88e90cdd124e24984df80160cd226cc4df0b62136295ec8d30fc94aee3f092b9922a221295bc70706894ad611680570c920942412c91510494ace317803f047d1ace35980cd05854ac6819834d06b640b482692af8c8e1c1c1a2801504a94ab63ee888101c605d422248e58f86239430152ab8c861bda954c33f068200543048254a54f0a7c1b89047209a1894325866e95f73fac7f7814b024a2bea952c22900c60982951c93310294a862aa8819123a230294fc3bb079e2e6294ec05f0c9a0982449c90911253e162f69284839701340e5858b03153b067c38f850ae53afe75f8ec10ae51c262b985c90e12187c3c18758a53749dc109929983ce00b2249c64d04c51236249855b09191ab635686ab0b914a5e2c981d4a52b164c0eb529391ae19de49388b48ceb19dc2fa8674a523175c297928f83de4a3645b891d10194a2e2e881ef0be64a26405892711ad131624b84c4a50f06140ea528588c213f2941c70d0689403e807901d050a4092940c1c124ff205449987fca4fb16540eb527b903a237c49c52798eae187a0ecc1e107b5073e0ec855f039d145e23984410a2e22c64418921116149de0d381e5042549d62f581dd24d549ce1d683ed24e30cb41ca526f814a123a936c32d06bd49ae1f99266a4d349ac9348dd507623682935cbb5173e0eb45ca526987820edc6c65267833a07f2932c0c1018a1722931c2250475) (ReplayFast.packedGroup 6 0x195430f446588ca00b215bc4310a56110a06fc0b5024a037a15ac58b0ae5054e02a8539031d01ce361861e801b01cc1384007a0760adc00681532066197480d8229000e09cc81182e905ce41247f5869d016e0aec41c87bb10860c84191841b024a410c1828fee801b054c32e901b045a003434e869f2092412c32182b504aa013c1848af4856b054c32e901b001a1a7c82585fb206640ec1b1902d0bfe0e0c15a476f8f9e244a006c2b702a60a7c823800d0c96412c819865d203608a4003827320460c1c18490431fde106c05d92f905750ad6183904281c71dbc2ae8776801b40ec0718363001a40b2071c2b702a640cc15a9043000e038c1328d3b07064aa481645ff8cba406c11480e306de0dc47fc904d02aa1c0496685fe856b054c81d82b5205a0adc14f822d001a0c141838af5009e4aac12a400d856e054c14f90470cba406c114800706de0dc47fc904d0e0218942ff87bb1072238c15d800d0c0517fe15b815320660a7c82387630c4a09cc07188e9121619cc38f846d25a10ad61cd92d484b7245447641538cba405480d8229056e09cc81982ab0c7a054c12d902d070a097c41787bf1076213c81d82b50cba406c114800701c608b496c8ff902aa0cd430087010576413405b837125fe3faa15ac65d20364b1c979425b856e09cc819901504b6410c1c490230836197480d822902a6097c41687bb000e4bd212dc2b7055618f4116825b056a40ec1b182550616013c57a42b5a096408c32e9033056e0ad40038273203640540a9869f25ee08a4416883904c2002415d42b5883e408a12dc1530cba405480d8229000e0adc139825b20961a7c15a825f04c24a941c080091fde0aec41c883b0f761efc4218901109a10648028209082e1e3436a42b58cba406c825869f0452001c41787bf10764b5a12dc65d203608a412d92e70bfe0ad497545ff856e197480d822904b60aac00382bb0d3a1bc482444df92421f7a12dd0452065054e819865d202a406c11485fb0bfe137c3fb8381070a096c81692eb107a1f0c3e0903b05ce4a9c7f5815302ba02dc00780391ff14bae32e901b0452001c96bd2c705751fde26f865d20361fdc963c0b725d51fde15b90150ca2412c2fd90330cba406c114800704e6408c15d883910761eec3df8843105e097403192c689bf4054328904b0bf60adc819865d203608a400382732046137c02782451fd62bd405b830b0576410c41c841b25ed137e2fe82b7055618f432e9015203608a413980e3045a095496b903b06c64b648168ff909be055400487f6a5af40cc11682b7055618f412a92d72029137e32e9015203608a400382b704e6038c2fd85fd057620ec41e87bf0f8640cc4178851070a137c12e52f38cba406c114800705761a7498452ed907a20c495252c79fde0c2c97952a7856e0904116833ea08b20e43dd88432046107c426c007056e09cc19090228fef0cd4963825c8f731ee4007465d856e09cc071902320664bb495382470cba106c81d904325b20dc41b18ff9209a40b40aa870104561fdc80a8385066a213c3df882f109a097a3fbd0332046197420d82f92085197632e9043208a1fda96bc38525ad4116113865d208640cc00382b704e6408c17f8fef25e2411232ed3030f7620b481982b704e6197480a829f25f94c0e00382b704e64bd48115301824a0c7a953d2ed045a4c0431e8255009e2bd417f92a720852bd67f5800701c6408c7f7814b024a2bd2953c2b726020a7c80a9033000e09cc811841b254d4c0615b82ab25fb0bf437d52a786424bbc32e50458cba018c821884d04c11ef63de800e800f408c003864320920b2c80d8607058a08b416b8feb01860b0a003c00720752136328830120951976113838904be0974328806320960c0c7f74007858a408c11692d91ff219740028007005e00e402082551fd6411495390490596213480d52a789a203f40909300909b0dc48268363205a1c0481982b704e6038c81180c301e60484971832710861eec426833507060e1482187f785f2405232ec2c525b23fe4811822d0cba412416b82cb1fd6406c02780c304aa03cc0908363205a05541b8904d0e0208ac81980c3056e09cc0719023045a1fdc16186af20964b8c1938843108e1eec3e1884d11da0cd41c28715254e40523fbd0490c560adc13980e320461fdc19392e388320f9a957c91511f11fde0aa87010456210c42287bb0f7e21343fb890d255d197616292d91ff2038c116865d1fd6013c12a837106c64134816903325fa4b8c98084ab09a2411431887c725954c0696c8ff9009e08b412a8371209a4bf407d80c3017e406c7f78371209a0d8c816870120660adc13980e30d9a1a948259301208e0aac31287630e3e4a9c486892111d54c0681182b704e60a7c80a8651083e4a94972d2ef064d4b8e11682c50cba3fac027825520660d8c8168371209a4b647fc812125c612ac07e52e3809e4bf40aa870104560adc07192e325ca1eec823884d053e0cd41c29014a5fb14a4295904508ab10d42688454a5cb1d8c3128701056e09cc07187c70e3e4b2c48690450f7e134447592e4a5c72204965904509a203f2965c4310c6214ac222465d858a4b647fc9023045a0b2480d86a9259641341b8865d05854b66116805306de0952965c2c520460b2480d822d0d524b2c12a8363205a)) (q (ReplayFast.packedGroup 6 0x1e742b6811709f940ce2f8841320654e86453888c827704ec14a8138a50b17c4942539f81da00b2942c11d25094e7628c852ea73703640f953998bae05b4982539780fe04fa9cad2d110f94e4e22c847e99a3175c66853918b2a1dc29c7c7750cae15ca9c6c17519a14e2e3a48770a71305d40f847c9801e234c3e453878c6e187a9c2c19503794e0e050814ea70301ec0e052678bd60ffc933537f9abe03e406c851120d14cf628585111ac24cf46af537d8142073a99bc461266d4dee2c980a102a2053c05f80fb00a20134245856f03a11fb696887eca6f3224c40148bb91be22ea3f8c87f0fe1229e49988a68387011407941b98386152c0dc53738bde4dca2d4c5a90b3607c29bbc5190af605d438c85d70a6114ee290853aa087148482153758cd6161403f84590a1211fa9b9c6e70f414dc62af85710ee14dbe3a586790ed94db62b9876d0d1a11aa8e3d021238e09e48c9536b8226088a99fc57d267d4da68ef84bd20f904360d085f1042a082c0eb81d3021a4da2807d1cb0536403a9b4c17b26a14d9e0b681f08a7f148429f53658bba05ac9899363a5ae06f29abc51902da4d5a9b0c18702fe00b29afc1e12625337e2b7856d07490e8e0ba85d70e3233421d0c3a10ae20e8a405c80b19bd4d760d2935b8b1e074a9acc51926af1c5429853558bba162438a92fca6a7028494a5351812e023c016534f83c64d361ca83db10bf217c9a5c92710dd4d2628c843d0a592176499885ca68f0cb491546eb8dd64d0a9a2c459117f24cc45f8554a6871d3c3a9861e915b2424456534180fa070299fc16d03794cf63728461093e13da938c73f076649c2670c7152609202e40587b119c14cee19681d88a7f061429f532fa4ca00b298fc74d0ee14c4e0b581f0a2eb15440dd4ce3887a45d266ec63d049d202e405931319c5336e2bf85130be533663678312903f21fc40f4cd7881e0e92669d16122e60d648924861923a21825f4c1bd16c32364400c91d1001243e3a587470c3d207648a890e90172fa440e87490ee2337c2f2859516c24c7c66c855b0b22335c66d858d19ba172c669904511ae249c40581e1265e07c266dc5ef0a0e336c99cc49f266f1b9427b53318bde103410685c70f3d4c7e9988be8902b4c7c40a53318e922074998890b19ad4cd63c187810c3d4cc63a4881d0ee24cbc2ed85750b1a337428c843d0a5e19dc99853338a4a1e0438753318bb61d2440e88d70ee215d42c88cdf19ae179428685f2a65f1d2440e87710b2a16345b0816d19b94cb629085df0a7d4cae290853e8a77111c29d531181a207ca97fc5210a75237646f88dca5eb07840f852eb83e24b5e96887fe99ab07740ca92a703f9333e93f81bc98b3065498540b18bde105437387a2815f02bc00880b093ab1a0c975481d903a337a4e9c7230e52187a40ed2d72626338c3a485ef13a61e8c206881d18b1274e9898ce319a633543a485ef0e22274c4ea881d18b2103410b8be919be1e7c5b085dd03c21c142c192fd19ba1c9c993481d97d2334c0f192ff199e3374395881c999f4c4c6718cd30bba078c3888cdf0aee33440ba816d199e2d84391872925e94bfe2ee87110aea16542c68b6119ba4bf60b68cd18a324bf240ed31319c6334c3be87490bde4bfc4e989d5199e20743cf85b30e0a4cac66893110eea18e439b532b87020fe4995481d83c617ac1f5840719a2499c196881d03b2237c4394cd599aa337a995c34906824ca6196923099ab1ed466a92ff08594c9e36d93258dc2187a991c59503a54c861d88394a63f24cc46a531d8be210140d6820ca5cf165497341e783ce043410553058afa1464982531b8e9a4c662c8868d0ee924c64998930a62f1a3437e53158d1a1bea97fd2ff19ba1cac1f453138f52337a988c74d0e42163420387750f3e1e8c32985c70d594c3e0f1877d0bd6067419683f907b621bc493881703f94c362308490924b249c492530b8bd60fbc0f181fc916b0dcc1f4488f916a249c44752f38b2a4bca45bc91d116d4bfe66f92ff0f52338a984c92712694c1629881bd260722d449387fea5ff2fa466981e10bae146438883e90e461ca497a8b610afa05b497ec53125ef22dc48e880d03e14bd63a489d313aa16549758774a5e7085c0d081d2a5d71d242f786790c3e1e0c36d879ca5cf06940e946ad8a421c9c356861ea5af1ed466a52d591be2072968c92710154b3640a893310f54b1e0d292ab8eaa0e92954c1dd24ea4a9e0f8904d902a24cc404504b8e92412639590478b1a1dc2822c5830be508ee021823aa087177c223853c8cc7198c3308572a0671d543cf400d845e198c00647df84621f7a816c6370d99408e02680faa0370afc30f480591be201280ac0c301e53fe620e8320907720ec490884506493fbe32285390e7134ee4118921108a0c8a57ac23101860b841614913844a0f6416792fa921716443b847df8d52030c17282c281fb0e2432887de81f303e400980fc920316540ea48ed8e161dc2426c233109922263228730909f1a7c41c482d80c6089441682610bea17ec11c87c3107120b6112882d105e247c4908821107608e42fb8838909b05741b692b6907302ec15d47f78e9a164434987728fbf089413b825e8f9f10c426084448f874b2441047bf91a622223ddd30710411dde26584d30b9119763c986d48bff) (q (ReplayFast.packedGroup 6 0x144c9bf850b1aba111c6b0868d140711842444a019e261326111846390162dec2318d5d01022ff42ee92af278e16346b284c90a0e14346b08d5f0bbe127c50084d719aa14f406887ff02c24b440fb4a0197fa4abc6b284631aba13242838d610a1a357c2f68a01140611243d48d6926724e8c233933489931324789cbfd255e35944058b7b08c6357404085dd0a424f1c2c68f13200a41146a4874d252202b4023804b253e4372822c3b9208913262318d5d0992359410f85070a1a35846af8115093e4a6e27d86e527d513265bd84631aba161c405808117fa177495793c7253605146b2940311b2224440084c90cce11fc240845708b210ec6b08cd50b6213e2264cd5d0b0e020437e86fb0d4a132466a85df0d9a18fc0714cd58b1a4bfc66a853c8993357421d804b0c8211ec228845708b2132427c8d60a53f05ac2a0929d8e5634f294dc08107ce40ea948c1af00d701ac2b9528b88924bfa66dcd6517fa4abc9f393c699ab058439593ad0371118e5fe92af278e16345008a030d1a1bec37e86a512661b34223853b09121c84231861e926718fc320876d0ada1222493c1a900591ab639086ac9243179c9f9491f8b1e4f7a28bc4310a2d24762ca93ce923717ac66a49158bae4bf23e3c34f0f8d243611792c2921317c494d49078a324a42482c5e5251523fe2ee93128cbb192c32e47e585a21f9247bc3ad24d923ce2f28cda847718d411d4839844e20e23e7c62d0f9d0f2e1e5929e91cf0a1c94e48e384524bea46fc225256521fe2c7928683ff17ac0ff425d844e097219ac22b06690cce1158332866f08ac19b4261844e098212fc22704bd0aee11482ba857308a415c444188621102221c4310885111621884448473089411c423f844a08fa277c5e709dd14c628c85308a5b146429642038bd6080a0fdc5eb03f508062f582008f2b17a43ca44f38bce13ca276c5e709d913c62f384f0847b089411e4237844a08da42dc87f10b5231646f88c4912f237c44b481191be20423e0c9150f811f5e48a87d690d3245443447bd92421ef2469c9211219220e49088829047248441148d1924223da451c90911451fbe48487ee9133247444c4157923a055a461c91d1235215e48e88569183249c460489f924e227a42ac92710a921e649988c290db24cc43647cd90f21f32467c879120d233643c88f2911721e444547e991a61fa23ecc8d30fb121d6482887490d7241443547f9920a1fe2301c91f0c05225648f88948f73247c3dc48cb923e23fa3f3c91f0fcd180e47186029193239c30145ab91a216aa463c8cd0b55231646785aa918723242d548c1919616aa2aac8c30aa9226e4638554913323042aa4897918a155224ec8990939225644a849c8fe7225c24e47cd913612720abc7f302ad003e3e6800e8f8b1f1400747c18f82003aa03c64d04c7089c1315405833a07f62f581fca807160c2f9c5e50be514ee2c585df0a7550060d0820ca4d717ac93553ff8b2a4eaa965c0412595213e114884ea56f08cc95b52e986d64ba2941c23325050956116825484a708b4129444d886a1132229c43508a51c3e292870e82bf149c0af424f845a093a128c22d04a10936116824c84e308bc13845438a42150a29ec5210a7915062908540889f10d42274451886a114227cc5ed09f111ae21b846a858708c416144fb8bda13ea27bc5ed09ed13f62f684fc89ff17b427f47a58bde1e923cec5ef0f391e862f787a0868b08cc1a2434784660d1a1a1c23306850cfe119833e868308cc1a0527d834a49f2108c5f10421082e2f8820a841b17c4106420f8be2083a3cfc5ef0f3d1e8e2f787a2a6671d3c99946b384621aca93bc5f124ed4ff60cf81d0a7f7199c07153f98f061e0437093f793aa274c07142138be2084a9fac1e307d64f0299ec5ef26791bce35b86f2a7e707ec2d384eea08b065c5b0c5830bca07045b09044a67314342838d5f267235829f8c49f09b54fbe02280a6a7db065c1cb53eb8f5235a29f4c35b06ba468a9f3c58d1402280c3d48d690e921dc43ba93e58e4227529f1d34b102d4f863a480b0a7bf074c0eb817d26a1079e2f881e6a7bb10ec24553d9890615ca9e5c1ad07494e363a48774a55f4f1c6b1938d27963592442d2af11094f2e2c885771402280c3d48d690e924f3c9e58d3d27a24f229c6cd63278e202c6ae938d0aae15742ca8b7b27b235929edc5dd25e94f66040816d0af217745008a030f5235a46a981e1278a4bf41e183b90e22038c69e8d490cf21a0c4ea933506761c3a9c6d38d1ac54f5e38e93c8a7ab1c44071538d9aca35749c693c6a7a706940ea538d8bba280450187a91ad21d249e593cf1a7a15e49c693d183c2354a9e7c749279b1dc43ba872313a94f2e3888770a6af16242ee9356a79317749c653c79ace1ec46b253c5a5d606e29e1c18526b94f062f5819503f94efe2eb816d25e94ef6283939299bb08b466e53bb8b0e02049404891923a2242297c51902da4bd4946852ea76b02041e493b4a77305841be53b7a72a1082409c87f10254ed62eb816d276706e496b92f4a50b1ba494253b1882a4dca9d7c37303a5214648a8850a75b0f0c69e5309901a20040dc486fa61221ba9d5c74d0ee94ea63bf83fb26754dfe9bf8af8a74f036483453a5842a06842f88113029e082c047809703ca4a629d1c5ef0dca) (ReplayFast.packedGroup 6 0x3ca472c3bd1b051fce47287f2a92f0ee44055495823a13faa49c81329234f6c6ab548f832e05b42eb81e127b624544068711100222dc99f81bb273a0ee403a807d0876202c66a8d6aa91b4f6c6ad548b87f2246aa3fd29b09e5516e1d89304a703100c2134c01876206f25ffc3cf27012fee37484fa97f34c9c3ce4bdb8096244259ec4390b9125eea2e81b5167a30145ed8bf912f625f63d88c0692f7101c3aa87a30dca30044be897b0f3e1e049938c0328fe27545ff80e30a0e1ca4a2d947c97b730146018b3d28ba1ec46038bdb17f31ea46044bdb97f21d245fd80b117b52fee5fd877d0e9217942e5851912fa25ec0f193e7102e4a8c33b88c111aa4fac24a947d17ee4c649e78bff0ab6141ca3d8c00a91352146c294878f4e360aa42c7b10f52361a5c2c7b1170935fe3d88d7ea9071ea45c354818f523602a3fc749263151f62e585f2a8f71b9427b54798d16038aa3bd3e716f151d621e9252a8e74a8c9f354718e9a4e2c20387750f3e1e8c394946f8ca64cd2a36d3350f3951ae0278254a8d309941535467848e0a9aa32c63f0d4a187a464c8c90f7e1102961c103258613c2a31c6930ee9518608181faa8bf101c99a879e95f3078c57c4af7832e065457b821918dd5176a2e8b810b0635f2a2ec57d0aee2e0aa2dc8d717ee19dc9f5545980f64112a2bc88b1055515603d85cf2089514e3208450a4cf0774933545183ba07f2a27c46b0ae51fde2e984c50fee14b2a26c77d10f1512e40492a3114e504ea0981faa8931c143985447834602aa85ac1032169511605f80f2a887118427b544183ce247aa1fc1dd03e150f6372879c9ad3125c43c4d678ae2074a6b2c5c509b5336e08181fe836b35940da87b10f52359c6b487492872336aa1dc459256550e62ca94378d1e1dd2a1ac4530c82136aa19c2132863046408d802ca85f20542f9542d813e073aa15c7490f3950a604f81d6a84f156c2b781d48f9b1f3400754258d16187aa11c691091a0ab402a94218c922442a0fc0a5252d50762b881d691b722b446d541b8342075aa0bd4170a6150669ce94178cee505646b85f2a827154427753e787f2078ca0252c38b4e07ea6b1d33507d61e7a5fec069054d06d66b281b525852dee2b684fe836b35940da93e71ac5118e209820c836b2ff45bd816d1aca17442c181b52522235c33b84630a612be61fe93c09403014422841b5836a280457c48ab900222aaa08c5710419118e23187110e2a359ca07c68f01c5503622c8103281a22aa9bfd37f0a615036448847ea7f705c49bf93eaa2eb224423d4481890211fc2959174a7d717540b8871d0a614f1e2e184dca67b034426e530d898e228c40752fd80ca02a2957c01d03114a6e456881aa4ff012c02284d8a2ef01340795165a60606e289ac40f2625449e3a8833b0e1d15562aa889308fd401630f8f13894a3c4636e84f69ac31bbc27d4d5f8902223e447852c9a7b06a469e48ab903222ac4904d5da6861e726a4c43b09b131ce23084f89403144c6ae933d27d524de0cb83bd0381249e31f8772835f06bc49348b9832a07740fd41b5a78e118c0da8d6516f6173c78888b900ea028c6ae85070a1a35846af849f1a922ff42c1929b01fe0454639819503ba06ec93f81fa9173118c0da868f16f605440a780d101fe22e46b08937022a3574639850d032a357c5fe8a0103ba07bc82681fa9e23359445c8d61036a118c34789371aba14346af849f043e045494d4d4997fa28060b68d630bbe352249bc0a30b224c3245cc1b508c6141c6ae80a30b221a4c95747f7914622e23aec5c509fd132644c89370f2906d66b28b7b036a2ff494888d725a228020dacb7b1aca160c2f291650fee118c0db81b5200a028c6ae84c9077a0f1c5fe929102d223543ae8847024209cc19491528ebb3c441398825106208dc89382a3053a45dc89a875d280e117445f4d3d8672057a264c4630fee2dec8b281b702c240140518d5d013213246b18d650b0609cc6b3858d0b9e17cc46c889117fa35240b585df1a7a1cac2a0843b25a6114423d8481224e188422d82391056233433744c99aca2dec2c193fb099245942e585f311ae19dc97e44c99aca359c2648f12a8171c44a04c6b70f153c4e9fd85cb16f6160c3fb8463200a17cc05188d711b2357433b8891100214c40dd87110aa23c4a264cd6727f635942e58b7b0b061fdc23180750be6235c33b939d087613246ae84750d1e45da39cc49f09ed1cce39c86090e654fee5bd816d17f94fce2d384eea2cb1fdc8b253dfa64e1bea9e8c7c911914eb63aa879ea6ff4c0c0dd533984ca0c52989c26507511fde6b287f725854bf63b08530a5f7015c3248254a5871ec46b352b3892e13b294ec66705594a462e894028fef1fdc6b24d53a53a4bfa3fbc4630d1e2ff43fb8b7b2522500c46b92d10b1a354c69e872b0ee61d249f552af89224a7e2b68774a53b015422852918ba235926a9d35f1aa535262c6816102d64a7499547f78fee3592482c26507411fde4828bfd16f6358c0b685d70afa118ca0188d711b219dc44888010a6206ec3888551032e35243fb8d5d1e274fec23f4cd58b221a4c247856d0ee528069ed8d52920b35945fe8b7b1ac605b42be8a0101a24f444824a0180ea087c089814a89931a4c246446397fa4f1c957858d08c62be42648a011aca)))) (q (q (ReplayFast.packedGroup 6 0x1c6442d54fd984e035c58a5177a4ca45daa7dc57b2791505696881eca37f4a240f9519ba5a2505242dd37702ea22f442d8360a31b46348df82cb233552f66098c27065a30729b1cc87297a324a8d0cdc11c3e0cb46f850ff832e160c9b150e7a1fe53ec8d0835b21cd53ee1ac8357220543fe91790ff06ba46721d1c57b074553e6321824ea9ef176c06e81f483ef355c06b8b1283db07b42ce81f6a9eb13c42ccc5990be553ce3d087a30ea64cd2a78c05129df02fc07a54ed80a6015c29e54eb8c1a005c30d81890e624caa2d0c81b115a20642f5810308b222642d084eea9d316240de54e78c7e1cc2a6ed2ff29ba4caaa72c16129b1538e1a0870d0e161e7aa70c7310c8a14f2a6fd32b25fe0574a6ec0550311536e3d38dc2a9b31b9c3d187a10aba1d4c2d9853d2656191499a54d781b2143c09c44a7894e00b2a6ac4fd09f615bc2e28212a087162c821529990860ca2107c637055106ae0d38211041e06ac94c54d3a6861e8a04cc10f022200b2048c099012200b29e6c04f2799534637e86fb0d924c9a6e2c7a91b891bae3cf86eb0f4151de2899476a99f1b9437d54cd8ce2532e466882aa9931a4437d54c78b861352a62c55f0ade123aa61c2d5231153068af90db06a24492a5fd3e307b5069e0f281a704192f5e3d48bd6a97b0cb465154bba8ae1102938c7a718a9218e1fc819d24e2078c43192d50405527e9bb8175293d4d8e0b585d126c64d7aa52d271294a4f9aa5cc5c30f4148ce0cb923297bb065c0ca8bdca96f1024a5ac113042152ce2ae855f266152c62da85b3081a5044a57c40d0f3d52b62048210a68b179c9a254ab8dce1bd22aac5e708b21552a54c1dd2781529e2c4807d126d49c60ce927092bf05c44af54a5a5aa218aa3fd47f0405528e3d88c90a4e30fe493854a1918a24b2788c5311e220d7a3f0c8250fc1527e788926ca93b1c5c38a8dbaa92f1e9c3d88e20a91b5234a4e949723cd527616382d32109525e166908ca91b4644a469186a9270b1c16a91fca91f0b3c90f548d859241daa45c1590361521e3238254a8b71604a2d4ccf832a333c9e0548580aa2442a40c117029d51de03e8b6089931164264545b8af616245e646558cae19542b953f98b9614c29fbc5770afa15e45dd53df979e160c74053cd8c860bac12a52db887a4e7239ec73d0e7e37ca919c1951925257e2ea895e8fef10f43fb4f11917621626bfc805037935e6880852b246535560cb885f865a0fec3a193a910be0e526a5d2db108928160f0897b8bba07ca4aec1b512f625745024bdb8d1a4c64071856d0e5212445ed848897030ec49b24a05940a31dc6be8d7f1afa4f84a404a05970235f46aa8d4b1afe28145039481080e2bdc6b6c3e9084d35566aa8d7e980305ac6004d5583ba17445028a070f5236043a48d550efa4f9c1fc881712364d2c0b0816b07b635041958af7279a108c1bd87290e461dac9ef47398dca1ce26b1c81725a207ca6a3c6cf0de9335697581ba970f07749aa4b8583e22dfe408887296fb2054a3e4b7980f606e20c8c3c7221106360c88015031927e603a82ac92bb25ec0da895d13f21ea45c149fb8b221a3424449f9a8ba27e44fd8cd5290d27e63bd816d0bd251742eb851913f21d3498c87a9141e282c6b58d5703c24f6c9eb8915101220346a18711254621e4448880101c61dc457c84950cce1a3c33c86830ab6157c63c880b043210140408afd074a120419d85090c3e3c446bb49f982da175c3d48d4d1aae0feca47891b15fa086463c495f832e1c74a2d495da8ba25ec0da89f917062e1c5c2895f12ba175c28c874916f207843be93d716ea4f3c98c855b16fa2bdc2068b4f16fe101ca3b8b7696ff179440b92a31182235424a85f30a0e51ec5bf4af78e921e7c9fc87a293f351744bd81b513f22bdc0b68cd51b064d5c670d493117933560b687b1290a284450985e50bae14643aa84070f3e1e8c2d987790b861e043728d591af24c9c0f093db1012203443c88b7092e4e746b9843b0d8e135257bd45d0e9a05b457b8a0f14163614203879f19aa355a57bc74d263205b42eb8af71ade523440692d1100222dc46b939d0be623cc2398b01037608640ca8c7c95ef1d3420389ff8dce1e8a4fec36707d127e64bd945d036a27e44fdc16d0bae27ec6a68d83032e0ef467049fb82da175c3d894851a9e065c4fd89fd18f608642068aff0f4615742b68d5927b620349688801116e235c0dd939d11e601d421d848b1ad927f60b685d7291527ee373948493f306d44bd945d02da175c4fc8a0f141635346c28d5713fa078463c8d6319a127e60da897b28ba2bdc10e816d13fe27e44fd8d510e9210346a3879f19ab07843c08cd113aa4f524ffc16d0bae065c4fe8b01291a356c40692d103c2200445b88d719a24cfc0dd939d11e61c441dc8075087635bc66a880a93fb1d2420687a30f3e1b8436d8781084e065c0b683e913fa07849ed8cd1101a1c4440080e3267e1a3ca4b49fd93fe27f49fb4c7593aa038a57bc16d0bae048410c8af7293a31f43a48c7127b620349688801116e235c0dd939d0be64c642398c74a93b05b42eb949f13f227ec6a88d632939527e0b685d7293a1c44071943f0d1e2034405880107724cfaa4ec1dd1229358e3a4871101c6246c33c86831ac5522ea458d58a93751cc4045499809e) (ReplayFast.packedGroup 6 0x208c4228821260e3a341f18eab1e06521419185ed0be2048409482211d9e02fc1858305023e3c5c77b805b1a2d52162f883231e1b04841108f0c9e070d2401a8237104621144109307290a17b42f881210252088476780bf023e016c0368ef704ba0e247815485883a0c7a755c2c5064617c409082211d554c4e02f82629d8f17b42f880bf1d8d3f6e7e283011f713b167a182f91f713a3616282b91efa3af41a48e8d1d8a3f6a424c62f10913ef676c812d1f793f6e16282b91efa3af41a48e8d064210642f882211e153f4e20d8fa09e5f1a7c15d4ec98bda1444282850f1ca53b1e0a095469d8b04841914ec38c52192ca6682389d1b0894162884710862094964823b046e08e40018035007e18842fb86290c6618bc42482e505763d8c7738f7109a214e4a42484990923f6a257c237047218cc76686291d8e18d47618035007e3a342578ea49d13018c68b4d2d9a5a3e3c183830b1e7220b476a4d2d8d3e213c15d8ed500120c1467bcd171e7127ae12f825d0ca2018c7c783031da9238e2f785f118be27ac68548499d423bcc7ef8fd3095f14e4a8e42b9895e3ab4696884919ee3ccc78f8f1d0de23cc434e82c50bde17c417883e318c20c84423884310624b2415c82bb001202ec768830b06123ca44718f1919620fe412e4cf799ee0f8c7934cf79d121b3c2f685f106260c3c05f806d19ee047a744cf1d1e3e3b141828ed101760b142f88e892a653b161628f1f0bde17c478c8651082e0e0412f930710860c8c744c1211d89345e3288260909321242578d171d59212625785f11d123b140d98f2f058a0d2420c8f1f10923c8a744c4af1d5a34b40d98f1d058a3c7c76481210d3a0c8c42388430fae4b2415d8003001202ec0418e891da13eee04f82ac9a2f3bd42f88d17043a34660a382ac90931d9442483d69a2f3cbc2f685670be2156477a821d01de051c79684911d2611dc68e8d190a06345a764c4af1d5a3b247984f95882e3ca2764c2ed1e4d3b161108ef490930c84435884898c3107c79148e39e52238c20d8f2291c715a42b585f10642210c96488e307fa0fec6309313191934b62578d2d1d593a260a08e929a5b0b847934cf782863bd2465c5ed0be2232a481c1470549232e32886d51206232c418884304c20c8c02d80630242047c76844af895e0b6c16e8ebc93d70ffc67b44af895e27ac75e4d299a721ea469a49eb9a5212bcaa182410496092411685bb0b6e15ac2f885ad0ab20f8c174836306e20dbc10f82211d92057c99580a1011e051422980cf1d8a136c761802d096e27aa694d5430ad617c42ac8d2907c60dbc4bd4d29895e3af24bdc1d5043d12be17384af1ef912ee46a947c895f550c694897b095e09043d485ed0bde34b457980ef0286349c2818eda895f25ec69482e705d6550c12085e30bde17c469b8c6715de03bc0a18d2317e23b747448edb095e12ec0ee8f9519fa0ffca0288170ef623027cac5ef2aa634da4bdcd292a8a0b9c1208fbb2a5e078c7ca83fd03fe205c96887a912f54a1e9438774aaa71eac9c08d1092f725ec5f852878ee219e44e94f9583c617b42f7856b0ab234dc696850b250e3404aa988d511c24a8c3f881ff03f604e41ec819500ea3e545b9836903a9554e2f78d3728fa34ccaa985810b0634e45b989278e56249a943c5ef1a6e17b4696850b0ad615649f3881b25461fbc46a813900ea51f469995550b064a1c5b955558bde34dc2f68d2d0a16554e2e785f2a8fb15dca3e552f848217bc68582410f52341a7ddc2412aa534a6aa2954304823eec0a3952f1a52554e2f88c670bde55463d48c6a9a5317b42f781031a5234b2aa7cc6b0f52319a694c7a91a5154be17382eb0bde2bcc577952f0f5e2b9a7ddd5432a8a3eec20c80bb05ce0bac162952f02523a8434e92f9a5f20aeaa97c41901760b14a97869d1f85553657987a915dd3eee2f8822105ce0bac120824b0be203bc10f85670ad615640ea8185290a122c7e18e9b1f7a3eec23984b71a2d552e3389549919a20daaa3c065023d55161738f5aaa5f54bc18f55439d560b9c78555418d3e0d2416285ed0ad617c42ac9537016e0484092812f057608847678e91107a0194412811f002654fc77a836f0482074c053553f807608da7d5c5f10242088478b439387263eac7bc828d1e4554f62ca87749f170d5c8dd439387263e2c1488f1e87270a2414b8f2e87230e4c2a98390aa7716442ca80acaa73192ca9a5537816e54caa9ac629299a498e01d9262aa671a7ca98c3232a5f352c15d52ef80c6193419192ef04c154b62fa85fb0d7d54ae043952991161f6a6aac3b11aa9549e3be83f90bba0774a02881725a24d2c49281f307ba0b443c54a8f88b2141c2774a8d951e2a3401654ef808a0504a7755258bbe127c363844909a95476242863b0096114a493c595030a4cb4a8e854082b718dc49340c782b6031c01648158a8e15442f9881503f9548e0d6840504320842a90c73f0cd61d9aa8fd08d23220b6490f551d8e9a06943b9951b83aa5466025863b090a1142a8bc2dd009e03eaa8ac14709ad544e1e283b3078e2d92a88c017004a03caa87d1fb236a0b1c90e550d86fe05741a3550b802200740c5550984f60a048c855078392029aa82c64304a1505e2bb9416aa07085c1064b7d8aee2df2a80c0d9027d53fe323824e90b7)) (q (ReplayFast.packedGroup 6 0x7ac97c86a10d4652843c54d3b82123f1c00180d10f760bbc12085690bde15643b88fa10ec234a2630c5ef10972fd43d48bf08f771eec08484af08320b1421382ff1efa0c8442388311fb63b647448ec48fab16b42ac836906d64caa3ddc4af07d6042421344af821212bc34c87d50212000c06882c506920bbc425830105fe3f147938ed91d8a54fc3dd8e888d333f4c7be44af895e1a643ea81090006034416283490be20bbc15e8c610fce087c119856b0ab2027c0ea82a502ba06041328267068e18640164c618bda17c477a8eff2a7e208c422831f024204bc74b95471a751a6634c84af0d321f54084800301a217bc17b82ef0d5208c46308e491d1e1e9c7234e8f94e20de44e9868104d20a9a630c6990bde17b43d48e3f0212000c06887d518c21f9c177823105ee1aa42e78e8f0f62392a747ca7d06ee0de40b087110e56274c7228681282e0ab428380a31c5d34b63d48cac98c3042478549eb8f5237fa416cc350f5230c234cc109105a1a647dc88cb8be2232c471c3f707ea0fc464548cb8bde17c44658dcd07de3252465c5ef0be20fb41f98ca4909704247dc482d8faa042400180d10ad215ac1d283a705f20bba3f3c5f104411a662f785f1082d0ae67d0841f1ef908e60a29351057a033a084c003058a15a42f7856b0be20f8c084823904820b6c1748363095e0b8c1d282b911c60fbc1f88c6a85730b8c7c182e31ebe3f3415c80b70d3a54c2171c5690bde15ac2f88417060a0e9a11cc10904720f8c0018f1f05c63ca418582ff1e66550478e42e384723c7c63083e30472042478f800301a212bc1718f1d05e6550479986f1066f0c2415342e3858a17c417182bd05f60c0c7988f191e661a6432883211196211c418825f06670ffc1fd8c968213000c11c882d1da202d41f182c5069217bc2f88f1f06663a5c000800500723b84630837306ca0c7c79a8f21108e210c38088510fce0cd419b810907020fe47ca482d87c61f5612084af0faa17bc3d58d368fab1ed4257c5ef070734543d48d1086670ccc11c83e300060b142f88ed11e3e3a4c05a8e9718c20c7c42284df1dea087c11080a1013e3cb46868d110a1a0382199c23900060b1403a8383016a048c19987d50fb2137c42580e1095e3c7c630831e895f12ac1f180030ad617c42d685590492092c174837106de0754995821f12223c542608f0e870708e41f1856b0be21564768836f03aa087c767433380ea08e41f1800301a217bc2f8805d0246020c0d9821f02923bd41208ae715de1ebc5794239905a0e0c1a482c5000654fc4118845046a0f8c06882f3066608e4257433380ea0d24a9f8821100e4b24983856b0be215647a88d2d066625ec77f482d87060d2416280032a7e20a43ec88210fce4c1c01d83e3105a27ac7c78d171e723a3c17d8ed49d1f17c402e8123010606cc10f8efe9a2f017c68b49eb93d60c047c149eb8bde0c0c17e8ed51e7202d402e8123021227ac1ff83f319ef0fe4701482d87060d2416280032a7e04bc416438386920b14001953f104621141f185ed0be233dc748838301663a3c1914e91905a34ee2f8812104423a421c1c00301a208d41c186b707c60b141798cf7057a34ea74bc5f11d2d3a662f880e11d2f048409282211d9d34ee1a4953f10524af401d85ed0be234ec0708e8f8242049411095471d9d34ee11883492a7e208c42285ad0ab212ac25e84c11fa210d4a8c804b1fae34ec236844f08a219149959361064601940928eda9a7754e4a9a8fd90c9a0bf47a44cf780060f8c01d8349058a54fc41492bd07063a3c41093071ea233dc69d84bd1f1134ee2f88d3b01c133de00480b51daa0c0c17d8cf71f1d3a3e35b82351d1b0344424c2af05e50e0e4248f8d0006212448980b706920b14a9f8829257a00ec1f185670ad215ac2f885591d2e3a3407084ab1dfe087c110809701423e2425c94531d810cce1a4837306ca3de47c88f7507b20e0c38083329d1b17c469dc12104423bfa489cf8d05c63d42424c349058a000ca9f8823108a0f8c2f88239095e20b409082211e2920b64118845058a0c8a257c2c505c634ea11cc349058a000ca9f8823108a0f8c11c8ff9058a54fc411884529090ae62f88f0c8473000c05b8349058a54fc411884510424b2498383e30bde17c420b83812a820aec2fd825f064604847d58221060e3bda001c2c506920ae474683e3122612bc17682e10472208498392c9109234b40018ea11ed63f347638edd105a213c7a583071fb934b67a88d2d1f05000e16282ed0472208c422882b11fa208496482e11a761a7415d80bb016618bc19186bf024212ac07a8011008a000c7474d3b8be23a62424c3490472208c42285f11a76212474cc3230242088477d4849869208e4411884510424b244248ec725be3a62424ceab25be3b5a11cc225047608dc11c803f0c5218cc4244eab86923b242fb869d0472208c42292df1f5d34ee74b8f8d1ea23b1c317869d1daa08e43e18ec8895f0b1475a84af1046211475540038bda17c40598003023e08dc0908d3a9d9302ec15d49139e063ad4781834905720b1401a823710424b249838e8d05da0b847c68f511a5a3e0c34e862f069200d411b882b11fa20a43ec882125920aec00486bf12263dd41b28ee91ef206dc044808308da3b247c44f0386920ae41628035046e) (q (ReplayFast.packedGroup 6 0x27c10f48fd8c7a23f22acc56b0be215644bd48fd8546237e024825091970a8476447e7859254da3eace9b05163c9a3e1c65f04e10e6e3d48bac8473314c3d48c56800b0be421340038006001411c839a8b77146440b8819118222642708814873709cc7be8fa1052e0a5413e8fbf1d363b247a14239800a4e0411c80051e150e4e3d48e46857b1f0c7c1423998c2001415c8003000a0e4c3f382730bde17c44658239082e3e8c13e82951db108e600185690ad60e6c119833904723e8c1d48289052a09b47948e9d0faa0dac1b482bd2a3a29a47e78eef0a563f221cdc5690bde15ac2ac83a7045e09b42dd81d502f60e6a2ddc56b0ad20e9c136822f0b7617bc0e48d3d07371bfc15e4239800615ac2ac823307360ce469f87d506d60da474781d51d22547411c8fa504fa3d1a465c0051ef908e62958a6904711f9e7be8fa1052e3efa3e1cfa3052e3f2a11cc2390fcd1bfe53e86998f5229c22fcc65904e1159e03480650621106e3d987b50f563a1a1c9c0050d32159c16d83eb0be20e4c69683eb05b6159c1c983fd13d50af62dd85b70ad617c42ac821f044208e40ea8181005a0af408780e5019d08e62dd85b704710e4e00280030b7616dc2b485ef0ad617c453c8f0b1efa087c1108fa1074a0a5419c8e9b0473051c11c4005800615a42f7856b0b5a15641f1800507d60b6c20d8393074a0d9c1b2932b03a61f0c37f8c351c8a17e45db484183c24d523e1c5f117be32ac2fc8b568dff0ff46108dfd174617e60b68ede8acf17bc2f88a4314fa0ff44dd439385b60fac2db85690bde15ac2f885ad0ab2087c11083a506c60d9c1b2839326560754a8e81472a2a159c2fc8df9194e0ff471c45f98bf21bfc1448f8909723ad237fceb909723e9a2fccea51d59159e2b385690ad615647958ec105123e9220dc2db07d617b42db85690ad617c42d685590dfe087c1d2836306ce0d941c9932b03aa547420d8221014254541fb83f11942327464f8c991936141c21e8fd0883715642b585f1043e07542d6932b0b6e17bc2fc81472a2a210420d8eb91f6a3bac7d287c31f4d21062d68559265617bc7c88ee91f0e3e2475a87c38a5612e473646ff883a3bfa2fcc5ef0be2088477f831d15c60fbc58b42e382063b3a16dc5ef0be2232c16d833305c333dc65842db919617bc2f88c8d1bae08fe1fe8dc6800b17c42f783e31d42105c00182c506920b6c3e1823f1e3e3ad417682e11f1a3d4431782e31d460e04182830707363b547c780051ee90b8e3e18eb505c23d441768f8d05b63c7c2f885ef07c6105c00182c506920b8c7c88305060e0dcc76a8f8f1dd21bfc427423f9d421f0c2f885ef07c6105c00182c5069217e4144823f05c60c1417c83071eae3ed475c8ed71f660dcc176884f1dd63ebc37fc83d104a237a11fc00305120b6c2f885ef07c6105c16283491a7e18cc1c0830505f20c1c1cd8f571f263b5c7d980058e02213c41e882510a208fc00283348bf33a843e182db1d5a0bb479887891d420b6c1f187c31d5a0bb479882e11e3a1a742f885ef082e0e0400182c5069216e42db82e31e6a08bc1828307073609bc1b98ed10d6a3ccc79083931e463b844278639052a055441e884125923a4c42888fd119e210c02283350dfe17e42fe861f0d7e1b5401384ab0f5603d409083248f870b6c2f885ef07c6105c1c08003058a2a343e182e3060a0be4183839b0726244c74b8f231e6a3b4478e8f33052a0dcc05d884f1d263b8441f8039257a3a6425595191e563a9625c8f2c9d2f000c162834900760a247c98fb51dae3ecc7ab8373109e3a5c7754913858a0d2478f8f751f22244c76a8f8f00760dcc4278ee91d2f20f40aa882510a208fc2fc83348f870b6c2f885ef07c6105c001834904e60b14751830505f20c1c1cd826f0f863a5c7528ed11e663c8478e80bb0e02213c41e883f10a21fa4486810b09ce3cb2752c03b0c660a2411f8f571dae3ecc41092c9109d1f0e78f8f511daa3e3c01d8633109e1f0c11f4ea39a7e3de478f82771e7134fe69f8f1905123cea69fc27d04ea3c8a546c0d105b617c42f783e3082e000c35b82f305f21e24171c5690ad60e9c1b38e8f1f210b6e2f885ef07c6105c1c082c5069216ec2db85690ad616b42ac822d04920b6c174836306e20dbc17383a705c6057c995830704da033c016843509ba34fc7c68ee91f223ad45468f869a7f16b42ac932b1a7e3b347b88fdf1faa1f9631687e49a7f16b42db84dd0b76033c2b5815f1a7e3b9c7b58eb11ec62a3629584c1151934fe76e8edb1d6e3a947658d3f1d453b767ce8fdd1de63b7469fc70102aa213c69f83349db702dc34e82bb107a20fc42892bd1db600f42608e989db73e6c77887011d7f055419a4ea18006159c2b4856b0b5a15647508f2905b60ba41b8836f05ce3e0c7af8fcd1f463f3c9958ebf052e0a543158fcb1d3a1f94a8e8fc89d43000c7508fa29db33d1474e8ec98cb23b1603482709d571a7415d4ea185123e0a748ceeb04fa3b8a747cfb504fa3d32745c145085934ee58f87a9163531862f8821e8f773c9c7be82751e851a867e387891f85178e02e8086895f0a8437d41eb8f6234e2084d27b0f29000e084800301a21eec177824118c20424257800301a21eec1778f5b016e3a2c1628f7d05ea1adc20c85e31a761c441ba85dd1dda) (ReplayFast.packedGroup 6 0x1e72a97c07502a15486203842aaa2f027c0a84e318dca38c2a86c44709ad4f8e9f183dcaa0f0194016550583c60674951885d10da080c1cb950387ba03fc12b82af06214e569ca81f2a86b50d426b54cf813606040e754cd8bb603740f954c5811e3dd40a654b78e5a5286224854299b7078c66d548f81ae07caa1dc5012875522e132875508220ea27e8c5d51fa15216a528c1aa89b111c246544b81de0542a24d51d09b145d68ba88d8a84b1ccc2e185b328921124a12543f8b8616cc29d84472892509631f84d4a66f1b9c99b48898a7a22249955423832a07eaa0fc103092e512c0f9406f80de15caa0cc0d9261a3c9a11fc3ff047d505e35b86f8a7fb190422653fb834a507a9efd2d327be1142262c50509894be608184970bb217ac0f183ef0efa07fc97c88170a9e23029fad253098242929f5c5630f39119621b8464a7bf1904178413d8fd604f29d6d2a327e94e6e3aa841113fd4d6613282a4a5f317ac97c53378eaa1e7297cc497020614147c581fb0a9a230440b46f78d221bda977c4971e914b7e1fb83f31be53bc61bf863f1de135fe15782ee90b335fc42c52b3892e229c43c854d25654b6e04081c0a537013c7d1527ba34648a41a89104a4df182c30c8730a44f198c13852058c2618643ac8f78a3eb0eec6c551ed881627fa8c6c3a907421d441a250ef81420542564cb6f00fe2b227fcc0572841113e227844d25a6012c31d82ac9fbf226446343e180a6094a115c0a3055508a6114822b07c13f76a8683789fb7181c30487849fb305741a24fd78d520b0a7eacfd507fa0fe46f94fd59c420ffc6e44fd384820bda7e8c57b26b13f3e32182529f9b15742af83a49f971c143c24fc98c0e18543984df9820613ba585cdf907fa0ffc5854fc780ca029a7e2c407275906a61d083a903520d127dfc64500a224427dcc19528c13ed63aa87a29f6709941864f458bd63d127d7c57b0b0a39627d5d4a51a0d3e9e05194229f4b190c12a4fa38c8e094a6aec6e51ab93e76374811709f50ad62f6846105690c5606483149f37190431d86f49abb3bfca6785c3094a1a146ae4bfd97fa0ab27c9c2651f253e5607f8f329d2f3a5c1208bfd97fa02a27c9c6e906293e4635e80db098d3e3e03480aa9f1b191c39848e387e60fbc6e643f191c60fc46524f8b892e040c0fd929b09dd3e2663e8d7b02062c027c3c67d0d0e4cd27c2c7170e2a36727bcc4370a4615ca7bac0e501d600b27b8c58f02fa4ff27b5c5010a1a311a7b1d18d1ec60b5416392049ec7489c16791ec82bf067c0af4d678aba359a7afc233045e0e9a7abc5630a4a0d141d34ee1834a3b840eb4f51a432488c29590fa9e9b486490d84b7243d3b7e0508edf1da90fc61f783f09e97019402280aa9e9314642e988c09e8f26544cb802c930f261c4c2802c911f223c23c408d830a50b2045c08b000202327a2c1e328993cee0d294289e730dfc1bb8707068d3cd64d889b300593cce3748f849e6306b420782109e5b174c96d43f187da0fc464a4ec3851a3b0a795c3bb2a413ca614092ee9e4f176c9cd4eef8afa4fea600c19718012ffe2c48bfe926718dc49943f58b123bba199c3f506653c8e02395069e430f8c2134f1f8b96505a78ec35b1f153c66163948e9e2f516c9ef49378b1224da78ac5d1287d055e28f8156912b10cc44a449d88661272775c5ef1dd532663228c989e1f0684a814f0d8186545a785c219296d118e0d684629e0715f49f54eff8bde4cda11dc22504751f3e01e87ce9df715dc2e59418894f13f427d8469094d3bde3a9874f266a4c9c3d042b58a420ad277ac50708b213b2779d2a30bd61df498581e30a9e21e2778c37f06ee1c1c3974eef8e7e0ef43b341e7842a06840eb81e726a12a3e24b8a8e9ddb1ed43d88a749dd7148c21b85950e9215ca774d245212e130491f4ee78b0615f45534ee3a48a0d3c9304ee18aba0e9a76fc6130c163adc34a4edd87c610b276dc7492a793b6621a86190c16163c29e92ff030a1cc276bd0e722120d2c8774ed5886a10dc2c9848e9da3531494a4ecd8d1e0aaa765cec923ea0b548f24ec9858e0b3c9094ec182e2442275ec593086a10dc348926e9d7317bc29184371d3b1d5474e4cdb87fa336a75bc435086e02842c9848a9d6b1404a3a4eb1887210dca3d49fb886a10dc4fd4ead8b9646fca3e4ea583c2244a751c58d0a793a862ca8523086e1d3474ec1a50ae53a6e948928926bd2df65be81fc9d3306b41d44e9784820ab2749c1b10ae53a460ba85d725513a3e2ca938a99ef0b549054c998a72114a0acd48b02b200440c449158d025092489c57d12291aae32986ab0c3d1f567be8cf71eb51a863ea8f7c88ab0144320845485b73df416d8f2700060ae40da82db151a0b1c64c87df1eb5156637186df0c3d0b6e3508f0b05b6244c2ac42db8d420da416d456984ca0e9a16dc5690bde15ac2f882db1d1e0e9c20b4e8f8bde17c416d8265082d0b6e2b4856b074a0b6c7dc46a180061a8412880530092156478546a18c86191c3504df9962e0fe45884d3f860e0aaa473c6b50c3d089e11388e69a7b01a40534d2d84620b0c30b802c99ef0b1c7934ca7802e03ea64ccfc31efa0b547934c61809e54125efc63d009e0942546cebd1e4e0b4c7be49eb86e61dc215cc2b90832000c1f3497b83c64f02489c5f10442))))) (q (q (q (ReplayFast.packedGroup 6 0x45d42f956278e524dae31b80e2919306b4106936b042510c621888c8a5db0c8442388311d11361e976883897731d243d14b219422284ca798d8695db436c8b9835b22c12b265648aed010201ec5904ac995922ee2229c63b08a5589625b8473088113d629582b709ea1c7ab11c6cb09b158867768a710f662aeab0fc4852bf9587600d80130155586e16f88fc86bb453c13a913286ab0d7487591bb06aa467a1aec35d22020d4c88b435d86ba0d4491c561999921e9c665561797aa1e9c5e956158f622f5ab09c7b10f4e2ce2b08c01b0026029ab07d219236209d48ec560d8e020cd2319c63306ba00fc11e560b8176213c08587e9107d5826314823ca6270e14989560784ee08f2b02c26100120aeaa78d4f129de122ab01c5c70425580620a86ef023a5352affc21b10c64deaafec63b0d294d062c3934088cb164c232802d012a122aae4c5cd0a22500aac9c6e90df145960b891651e05511e0e99447039d3e9e1738bde9dbf05dcac984449bcf086c21548639bce086c050944b10c63e9c0e74de79bce086c76f95c9033e068c7ba90eeab93086c9a95383833a217a770c7a91999379e431821b0142512c3068017122202842c992950ade122a431c21b0142379c119822f21de4e0c06880ff10c6572477087b11472272c4cf81dd033a17446b181fa90c7086c9c180ff0142379c55b822f0466073cae48ee1030a271c51a8a2110c6293aafdc22d045e0a926f3ceb71bcd4df65288a371576288ca5289c89bcf086c0508f7126fa3dd40d193529b6f379c70a930f1b6d4df610d90eea2cf086c9be5129a2ce44a2989d307100e4c4c2fe8334aa53189c23a808b2a521102afccfcf05ea0932afbc21703421d2499840c7a662157406355f58b2a031e0eb81d300ca011c06355f3809257c631e8252abdf149c290818eabdb359c1d255eb8e0e0d02af4c4050855579e0f1819d07f2080aaf2c6e90625578e2ec80d9233628121f0c37507c1578631382270882220c417551f917a204c0f64d1baa3e346a2a8c54b0aa211faaefc7150ecd0c5618a82c28a7f163c29f46b18d620b0aaeed23923760d2c92351cd865a0ebc8e655c58baa5712a70c58f0bbe538499655db8e6e3a8c39855d9816a0382aebc06304c15756034829d0159574e8c791a9050245ea894d12122460a5c89450e9a1d20d548d6551faba6547c16990a8aba70b6416a908c9a3746dc68d951ea2cf574c146828922cd574e8aa829122995746331944eab9f1d0c1cb55cd8ab21bd2ae5c16b123557260d082172529504e45392a328254f2629085250e6d13a62a684e91181082e2b7820a8403235410041e788ea11020f2c1e12791043608681e503cd571e3a494389e77086c79d5283a5061e7aae2c16d123556965178689834a1d347af467f8d1219fc99a4dfb9bf60ff41f78e3e9bf737ec1fb8e16ab0b1ed43d48e448b3b1ea43da8e2e840308040ff854b0b3953d645392a32b094b0e1b387368a8f206ca7a88ad0a8e13ca369c1032546229c36983eb0f461b3c961528b8f6a5692471c7270b1a4a2a1f8c8e307e13cae2c28f2a92671644499537388164dca9fcc57727f156462bb95909f5f16047d74f2d8af23cb27a5c1411e954db69b7936c8903161c24054eb805253aa5edc59117b5168628485a09703065c5c04d5f8af2357aa2fc75528bd4dfe2be937e8a2f00dc28b51ed8e9247b2ae1c40b26e61b9c4ff87830df21b1c9a14b7b96f61e8aae0c6cf0f2916662bf851302061662adfc6df13a556f625086b4ab770dac94fc7070e6d22be2ad929e8977142cadb84ba89e3040c45784f08b3311642cc55b98d061dcaadbc50b0da556d60b88f1eab671b1c37e49218a16040c2bf88f308b223542cc88a7124156c6373942a9a370b5c83b4aed95da01f468d55af80a60952a50d48729420952ad6c439086a1372ad5c68f055956a629385250685569e03a959eab4b1ea472554558a1651529f9c07b27e5568e2c6932cab431a34246559f8132052aacec08120894fce1dc81c08da7229c9518103040207fc2a893f2820b041436993d0ab371a1433d861eab331af42634b3d8a462cf2930c1c90555480693092010596488a2b4c1a50ad1565e15186fcab2b045c24f55938ff2221aac8c5cb0a59127e24f84faab1f112c29e558d81fe2feaac5c49f17f556267c386c70de9561e44188eaab0b040c961d2c30aa213caac1c07f08fd560624f94428b33206c95188ad11aa1664277557f8cd611faabdc50b0b9a17cc46a92a3114e55ea2cec59d0be555f63aa84070f4555ee24b94138206504aa7ac81b254622b446a94f4aaf3127c77f446188c25512abbc09902914cbe2b281a3265d55d63678310aae70774a025571a6664c9aa0ec55d283907460cf817b03a155be0b68530aadb03440a8556b802e00a40c45569a656150c2c592d2aacf03fc99c5565806a18bc11e556385fe05041774c9980aa3262ab0c2d922ad557e15582a50d0e0952aaec64908a5556e2838c431896556624f8f9c906f233c41b555782c2359aaaac50716f9554e07f814e875708cc11783aa91c70fdc471554784fe345a985d2a32615551608b86e909f9550e0b093daaa831b2c17b447b88b2140423d553980da09c2a9bc6410c7e4bfa9bcc1bf26f24e4aa9ac04d031522be457881f03f554ce2d995318dce) (ReplayFast.packedGroup 6 0x1dbc896871f053e41723edc03304e60b14833911f0d6e5a04b3f804f227a521c8a4862b0a5642bc44587db227606dc3e39061227211d41b191430c7a51aa857c2c520ce447c35b96812cfe013c89e948722921af49655069a0ce447c35b82c5009223f48a186232d0259fc89e9487229241a4139829d225a44ec32687630cde23a498395d7215e45060a09444a0d30b140249487229223f48a192b5049a44fc1a4836306de44e486b913b0e0201043b184f508e24502833c2d5059e44da832c01b01e54186044808b00ba0484a2290ae9fc70b14323946b2d0259fa307c60f20c93f2632692be8f9f14ac01e87c70f9d2cb602594529607552433948d39fc6035c06d8c40910f1d8c89d460fa2e20b4489e4245858a5a14b43817911a64154321888725b200bc02b8049165a0b2486b913f1ffe04bc7e491490a562c642a0858b0b1a1b343078fe31606091434a913b20bb1d8c8a14b03a0ba037438b8b02a0bb1c5c5684fe39652037456b4fc98c860dc4a7f86cd04e618547e487370eb61a3c294968b22852cb6b43817920aa234c443804900ae00bcb428643058a419c7f18b2d20de0dc4a7f86cd04e618547e487370eb61a3c294968b20d52cb6b43817920aa234c4438057058a5a143888b2d07d1415682a905d058e416a82ac2d30592447a469d065059244f2443c2c52d0a190c12882731f4a0d24b43948706c6234c831906f20c21c0459692d3284211b4294869120d618943b188870ce92cb6837836320c2190c16292d920aa418c83380410a5618c43e392cb056e1b34837906720aa14ac35286a7228e15042ad84f720d2143c280850d1659451e58c850f20d1234eb4282c51f4a190c96c948704a205e4164914921ae4564352914711a614a42959682a2b30b1432186cc91a705e4164913b06c644e4b428643058a4b6486b914906921c0401c88d325a644fc31887c7259612e48a048d384e611b434891430c4a192c3b188870ce105e6b439685058a44dc82f82cd229e448432192d921b200e436686a522b25a348ad817925a64ad402b942108da1a441398fa50a5245541a483630c4a192c8a5914d0ce21c043b1888791d6234c38f4179858a453c16691210c864b6486c80390d9a5a348ad860f22a214acb478b1901ae036c96588870ff205e46d5835b229905e61a4836302f205548a5568fa2b6454431882cd2242453c162864325b2436429580390a82162c2c6968f1f4a0d8c8a5914d0f8e4b2c06d80dd0ec22b5ab47c6310c864b6486c852b009240041f48363048a452c8a686950f8e455423a82b6ad1b18541b894ff290e3f2439b827300ae01243ad868f0a52454480091552d17189c23a84432d13561c33a5687858a03e2b42c2c52d0203e4b3f548786e2521ab41d421227d5a06b4082d705a244dab40d1450592455ab3fd05f20da0b2c82e567da8622422b3dd2b50a81518e2c8874d28c5515e31a844328ae08eab3cd12f224209e48005667acce3cb2b3bc4630b8e40ca798c1131e6159d62eb816d07de246ab39c07d2ce3142409c4149813e0522b37c40b085513ce22c850909e559b624b8f909b471ea43da8da2acd71ea4514566982da4e72b33c8b3114e50eab32c5d72add598e395932aa61305ac98481eca9731bbc5bdd4b916f5598639595a2884b0f8c21241ef8bae05b40f7565f8d26594ab2ed2a328a1596e2ca810c8fef161438a87f6a72f0c649cb565981360752b2bc1a1042e52b2a0fc1dd01b21414a0f46ed881616543765655813e0752966c421259a3162b29c591092159468d291d304ea48321f0c64707c1593e119822f0741079e31381e6ac0b194434f9604ac9b4c1c96492a50bf620e295fd2bf04c14a7e2ef844709a915be20a811d0f4a170c2e384ff0ade084a6b6c50d28f92cee59d87a9166d31de3d48ad898e31d342ca93ff0ee218e494f4c6f833e05ec9914c6da91a0bbc0da49ad9dd629f24d5cc6d135a26ac3d487b118fa31ec3a48c71279e2bdc0f0858d07d631dc0b6891327b61c4440480e310da58b44ea81d90f320cac3874c6d98da1ed40da4c6d98da35b42c187a918fa101c6388c6f03c22e02b25c74d208d592609181baac8f0fcc1f78dca84071cfc0ce83f90b0a040c0f185a10405591619694beac871c5c38e8cc4810b222c3ed80849d3b17bc74e406b834601aab20d6412241460e1689182ac8344dc166905e9f0b3e14721871d1b414cbe0cf932eac7f1d34a1c54938e9a41228dbc41d22d53c668db94931e32479a8dbd191236e0b2c8c35523822a548a9f4d10527d2491a8cfd63f069e0d648cf563fa3460d4c9145283880e1d5494192c6ac7b143c21e8d5eac771b74a21547f88b21424081947eac7354f431c8e8eac6f06940ea83a9011e0284ae8563583ba4f5c9c4930b8a964c2c40453898bae4e22b19c0330c4a11d429584432b0e19cab18c74d074958be973927d008e063a6bfc1e1140a0f740688d7eabeb102c213529585ea502c1bd4b35940a0f7406882af05e9031e206821703423c3c0638210966757d410846ed8f464e2c3cf87750dda18e499a4b318bba572a58ccb1916661ec45984b19a52a2c648f68b350f522cc20ecc77d03b1236e46d85f2ac5b27543c0942aa52b1ed459840958346025494a41bd832e0ef40de562b8f9220fab14c6c70c3d45d62bf84590a0e)) (q (ReplayFast.packedGroup 6 0x55bc0b68ce0910f30142ee811b1b0a2e0c6a1816b110e31e448d83fd1aad221e6a1811b0c5606d444383e922931014213514790ba49ca8a1c3b121fd450610c842aa27f2c042898d6e969f0ff4ae549ab93562d3a89dc21b085944e638c83b3293d44de4ae842aa25f0edc0cb912da77e4b5c99f5069843650a27cdc09f04413bde2038fb50dc2517a6acc6852b65353e29e872b0311333e010802b03623de263dc58d0ee919fe3a485910cfe1dd2590d1d7051a470a57fc5790a6128460fd88d50a9617ca4bec21b2a4119ce3a48bb928de1e7a08dc6730f6a06d48f686730f6a06d43d8811b20d228449cd80c71a9e3564b378c7b043625f49f38aff102e4b4450280d92b8635ca339c11b1416283c373939b1a9a355c3be88e50ce606d420580c713fe31e4b37855d0ae23bdc0f183f9033a086c602945115fa205c968934b27b628141ee816101b20abc0ea8d71061e1b1c46586f491cb1d24b16953c8ddb1d24376411ba7361e3408d87b50f6206d420586e723da4dcc4ff8b212cde109c2d9855d12ba0fa43968f9b25fd046e5c18d4d023631e489688e5199d046e3738a0f141610540588bb90f4215c433985c7042608340da811b02322574a6c842726c20fa2667cd57170635345078a0b03c60fe48968d830ce616240da840b2cde2574a728ccea25b355c3be86e7141e282c3a491ed2c5a1dd40da80e30b1a1c446be912d0baa205c49286f30f1544b662c93e716ed2fde9408af896070ffc3a181970efe23aa2f1cb030bc62fda88fc583180143662c190d7832e4fca858c40d26e602c42e39410a15f4b549f34a1194161ec45085069941e1ec4509506790c20e42830c027005607a459e502383ba4f5a800d3a903c221cc40893889fff065c2aa497d92fa30126a7cd4f0f6235327f1c51128b13b7e2e9963c9da301ec9e24b0382d62c0a75ac5d102d64eca6a0c1dd26c9300e98181be96d7176ca0f4b0382da3502478d4e311df0fb499448eb865a4d3a474c1dd032a4d92443cd85170635346028d551aad220e0b0926c8fb7077466746738f6a1ecc6c1466d8a924d32315c7b50f563612307c721264d178e0b8816b1805124e2e685f2856f11b49fe8eb483cf3f2c3c2870d06f9015e83381e70596015c890424f8eca19d20bcc63b1401022632682852581015e0bc81e70596454424981e705960b143248057256a4b6412a948704e60d241b1914d22b643648a5815522a6093c8aa82a3053e400489781b70066417402f87d30fea02240bb846d0a525572127c1550e0218ac1398763049e400414e912f0c9a0e143378335258a23aa127c76308ee06dc33a88ef10d64b8c1eb417983ce0b2c83381792241021602e80370c5a11ccb12812b010905e60bc81e705964554127849303ce0b4416586b72cfe0b1431e92d9006e18b4027946b290e0d241b1914d21b2456c8a581b70a56055435e8ede849f05e40f382cb049e400416288fd22a9093e83381e7059644820bcc17908e2079c165915282f3124c0f382d10596419c16281792242417c02792ad290e0d241b7915b21b245343b182b682f3124c0f3906702f200bc01b82730c5a0b4416582c522424004a43829d0cda456c897914d0ec6193458192a482f3124c0f382d10596419c16281790c9a448482f912f009e0a74a43914d2002093c8ad417984e6124c31681e705a20b2c83382c502f2448482f866d009e4004a43914d22b61d8cb19867321b223ac1b78b6a82f309cc3ed862d03ce4a9430788eb11e2220c3ec8441095609cc0f382cb20ce44848978179053a04842f190008c1f09cc30747db8c5a552a336c2c52242417c85880492281183e31686708927079c165914e856f010431682b709ea1efc2fe88f10cd9093e3b1862d006e0a6cb4486bd0881079e89d8493227e18b43ed846d20ce447c35b82c503ce183c8a4913d110e09341278053009218f486b8fff1da2450c1ad829b036e2d8a307c2c51fc6191c4438251009e183a0f3d13d20ce447c249913f0c5a1f6c236888704e61adc16296812cfe013ca43914928d618f48a187630cea23ac44182b721ae079c7ff80a3014a5a1429d818c856f010415b4887910e0dbc02090d689271f6c2369067223e0b143248057256a095413983492276408c7ff88fd053a450c89686230c9a19c489e88e9290e0d8c9838807229244e43808492a04744ec833911f00ae0b148119149290e44f2811d067223e015c1628649256a09cc3ed846d0d6e408c896829f2d02450cb3f8763227a19d496c88f121ae1f6401981b720c1408e833911f00ae0b14324825506924ad413987db08da017c81190d7006606dc04487d320ba44e41b1913ca0bb05549895023a0ce447c162864925b244f25b5c88303cd221e1b7837121ae452415b8371229214ac1b191390f8e44ea3edd0691ffe419c88f86b7058a5a0489b967f009e44f43ed8fa7256a09348a1913f06de11d414c90d72276073c0db8b6a8fb70b14833911f0d6e5a04b3f804f227a521c8a4862b20d23ffc13987db25b20dbc31e8649228644fc23a81e70f7e23c4443867483cf00dc23a844303ce14a4255818f0046408a3edc273058a419c88f86b72d0259fc027913d290e452431590691ffe435c01987db227e4b4caae84cf0a5252841a48363227244ec0aa8701036e05dc3fa87fb2626) (q (ReplayFast.packedGroup 6 0x1be26bdd00d04fe45f26bbc68f0df935d608e958a9adf09dc9084d6b832e0cb49904d458d6e4cf26a1c1850a8131e60c29660970b227426348ab80fa16140ca940d0eca22aa3c7c1ad0e9a44d2278c5db03ba17a424b85051f165184278854d102e1e3c4604b018e9a50da57ec4131f6922ae081850908b206544559340941b03643fb486f8bb221ba505c22f045a0a9a504c5d726cd226e28c889a916b176c06c81dd1ac649aa447c3eb2b89221e2b6874720091f2e3e595d090df15e421e850108b2223a42fc1dd12251b761d7862b865a47342ccd19d04ea481a22bc1e1170a4ea21ccc1dd1e2a41340fe43958e861dfc9d4886f0f29046e3bf83fb0e864cec9a589350f2a21cc96a887110c20cb40ce95e710be0e641d78e8880ef221c08d94890c5606d422b859900ee35340d2874d08060ea203bc39508ae046c31581b51b0a166458086dd110e301410b8c790e860ffc933881725a222d46a1877b103e24ec3ca86cf2696077410d8afd1016282450694891aae4f6c50283dd03b20cbc0b080d301aa0abc34f82bb06560e14187883d08461f041bd837700ee1ca4128804920250e5622b811b0c5606d46c28b010dba221c602821718f21d0c1ff9267102e4b4440c88610ef6207c49d8795269606740ee821b15fa202c5048a0d2b9e0e5412c8d57140a0f7419780d301aa1a7cb1582ba916b4c3c6ab46dd9602202c22b811b1b0a1dec44394890b2a22d49c8931f0e76353436e8d43075e282c63c83ff1aae31f60ce88ea9417046c3158b8303691b7608d84570c5606d436e8b8318f11b7622b811b2912361463e868d1ad6221c45a93911ace06146be85790a3230142ee8c6f283a011c2ca8c090d06282c50787470c3e4c7c6a6873b0ada2c042cc877b0bd206740ee8d7515fa02ac9338065102e16844608d77092a1b7427f48b58236522422b8c7d0d1a1a0c3338b010b32221c2ca8c09141e282c38888b52646073c0cf8d450e561c8c4e98d7d2a3a35bc57e80971aeb4d442ac80991ae30b041884d6f9ad6073c03a81211dbe511c6b880451aa31b0426c4d458236115c6c29489110e22d49738d4d2646068463c83ff0e86064c580880b0ef6350c1d788eb1aad22d608d862b116a06d263ec8870236522431581b52a7a359c45a80e28b331664580c4570236283c5058b0093fb100c2154599823618ac0da8887291216544fe931f0e9a06942cc49fd98fa046ca4488870b2a115c6c28c090c5606d46a682711196068c03689fc98fb046ca4488870b2a115c6c28c090c5606d4a9e93ff0ae23534138806d00d227f6b2b81d518f230140b09267102e4b44a48459988060e944fe84268403040c2cc95b7040130263a586790ee9285e1b894fe942b285490791d504ea469a50aca15232a09f48bf4a1584ee0a248e448b5916a10b222bc11b0f52285c50a845716035224a07868f110e27e6a1c85518e961d1c37e94650df5115e08d87a913f231f42e7862b036a221ca4485951016351498d93ff263e199c3888457227e086c21688b525cd115e98d8d6f0afe1d340d285950be6235446c92a31122354410d8c091602077403f8551272611fc0fd8d7b08ae03fc2f685730b7a13e26a8c57f0e9a06942ca92e724fa058403a8f1f272611fc6c08d7b08ae14842f685729a8b046c3d48d512016302408d87a913f231f431581b503ba35140b08d751e66205c9688f149e67046c63e819d110e07f40fd83eb01fe10ac10d913f1e663e226bac16102361ea44fc8c7d03ba1c440ce85cf0c5606d4a4488871e3e360429c8f1510124b4495188d703fa17cc1f5857f085635bc0e495a09a8b046c3d489f90b9e52246a290ff226e35ec37486fb0d1a35bc89f850d2ab235d289bc11b0c5606d4a4488870a16141c5808d6f0436359c98c50ff942a285ca3e85f31b0215fc39087271ade156498a4d458236351463e500b82361ea44439489272215b43a380e30d06285450b859526de187c3468d6f21fe15fc6a889f918fa173c2f98d4591aa4a8c9f38d5a93f3046c31581b5110e26ae10b8b82910f046c443862b2912402c3d494831a8a173c4fc874d263635bc8a5880b010241246c08c090b9e160c0da816d22a21c4489b89ab032a3c548a9d2d7037545466b78f1f26fe44fc28381951af6548c63e514b8e9a503c8248711181236047528d5a93f306d46a881971812452c1dc880b281e1a3c388872b12ba3604216816d06e227e49bf514b981235440cb914b1016503c388872b273236028a5cc091aa2065c0da914b12ba360499f8b830ffa10ac6ad93ad1355452e50a8a170b1a1cac071904726de1a0c346856d0e8e35bc30f959d21ff141c7898d7aa017046c44394832912402c405914b21fe0f0c98d8d6f0102302475a8d5aa1ff0f0c6a88c0921fe356a8a5c7a9110d402e34787a92906160c604900b03c2356a805d3d7170236046a8858d27552c0e1d88b0299c34074808827520152e0e204842a910f2e0c08d94891b0a221c071868d1ad6161ca07880b010230146708c7922961ff49518af91aad452e0ca81bb038205b41dc8d7d2c963532670c11b2912361444380e30d1a503c9b8862b036a44dc6708d56a26f06d43a68405208e44da670cb831ad6202c0408d4d07720fec2048f0b015e40c2443c711180a177408d8b832912221c395945d1afa) (ReplayFast.packedGroup 6 0x166476790b3005618641c083470c060f8c3a0832d07b648ac91d887306b6204496a81f127ce25da3a0ca2b0f52288a301c02701c604f4010838f023e0e0430b861305861a3c138830c8b330fe41fd89d08933165400c80210d1e1a3405581d6840314bc532813d071e253c10089bb03421a644d6420194e2142c1fc820105c727ec52e413d871e16542978a65004e008409e894f14623a8484789bb023e0884171413d827a0e3c53280190056009c010963f146e252428595c71d7a26ac51f8a331e6a0ff4100413d871e165400c86190056008424c89ab027a06943a6931b263e0e94055834506da075209ec6130042277c1388949146e299400c802b004e008408f8f35027a0ff48f68a3e827b040c28590c7217a56dc141827d027912661c78a65003200ac013802107d6100c51b89490a1612642b881a126323cd41008a3289330e3c2018949146e0fac5328019004212644fd80aa8933142c2ca80190056009c01081d7042e3cd41008a330d1a3b521c7c52f14ca31648598897071e379c1f5821b003200ac01380211d6e27f451989870afe141c24c819303423cd42aad42f28a11266775843f8f5228fa1c7ca650a5e316410d842b14ca14bc62c821b086a0064015802700420e3c21f906909323b748b88a0715663d1c74795f70e22549c4e244998032182c1298499081628aa24cc3810c260084138802b0c320d1c196840b13ee16648e6443f8f52225a1c7c89714ca14bc62c838f03c23b3cafb842f8f5226921c7c8970f520fac44b8a650a5e316410d8595071e506c0eb81cf0326058421789a507322742217c529003200ac10d81cf031e3a3c1b9842c871f29942978c59112e42cc050838f23da2a2a1c7c529085e199c1f5838f03260674775840913a110be10d8019005654f4071842d1ace0dcc0c7438f8a0e0e043098021013e09c403a85770a32086c090842f0032421c2aa888d0e764e44388842d1abe3e2c21f877d10da1d143a085e710f208a41ee83db0932180c1c3838f1086470c8bd82c70649225e532852f18b242cc10d86190056184c010899d03c23adc542842d08560fac83489fd068e28dc13891a70efa231c3958373154e4c8c6b381cf0a3215e40c9953d00ea199c44b91ed1585225e3a18896918f29942978c590436184c215906913fa00ac30c8347146e008413891a70efa0fac75b8a85133a07848598595086a3a3c07193710ee2350c561866703ae1cec55380750a3215e444b819d0812272244bc4590bce155444b88991272231c2718794a34f27bc00c860b1446094c36e50698b2a50e42b89068a167173c2ee899c9d9f078c0f0897698b329c475b8a5d0afe141c4c78ecf1376173c62c942f0b9e17cc9f388d714624b44aa192e698b3173c10a85f31376235495193e71462069462c4ecf834231663d489ac89871404261452fa39231643da852f14ca10d4291843712da165476784970f562b0c3a48e9d146e4be42ec89551d6e2a14a9885010b66130c5538ea3133a058495444c38bb2146421e85791e8a227445984c30f1214b2767c7b51526472462c87b5133a14bc4b681e307de106453280270042469c110811f12aa040c0ff90b31d9e4a8c750887b146e105cae389ef076a0c7421051a78b2a148c21b8eb723aa28dc74e91a6a3ab177400c843927ce4aa4987881702c2288c9689661140a1eac0688ac3286a1d24a9951c98f6a14bc4b689e9234f1eac56151958242179c25584970bb63c9c06c80f510123a9c43c4c598f6a27224f4c1a11dd514be62c852f032e1ed451b874d0f5602c4561452fa34e14bc30c8a6518b206cc20c801900561ed455387ab0b1a2b0c8478347146e27a4395818907ca288c0b5832d220127a63a4858d0bba1df40f085e7086a4bfc2a0876d0b66177c0b0868d28562a4c9ed8a850d9e140495988088a5f31642be9195211e16448d381e112264efc0b685d7225a1c4440692d10a5e0f2440088d701c606ec34789ef13d211cca3e5195a32a469e3da899ca32b0784489912d0e220edc1e4940f13bd31663da89c90f6a29943d58ac318b2205c0f1877d0366469c54991c9232a2a9a8e4c1b31a9f10d400c802b0b1a177c6a792fea34f1d242f785e7092e3d24553858d2736333a8cad6751339124e2818492a2ff077497593849ef316343a68f78954316348474a9d8b1a1cac2a04a65953a2a843da8a64a2e31cac6a14fd387c63f4a6a1c58f1a85456e196922e9daf439c76b834d06a246b28acc2a32be5455646b92d127b5454610c95e8a11f1d348474aa195422a72847c5f1035a3de2551c57927ad2a863d487b1154647b455045b98b7e16e42b950878afe4ef26b1c1dd0ba210ac1f58d6327811b6636c82d3059a47a236cd08f058e421a36bc3e300ed17ee36b85fb0db1452e04093c4a27f174474d5135a26a4a2c74351378b120f1c47451358f661ec47244f91a9da57c206dc0db0bb251f475688d70b4e227c7c840738d9201ca87fc7ed2a01422e029836f0499420e32395baa0eb1c1caf592b7035200ac93c47f385fe109a22dc45908b61fca5c2c5e7092e21e45c24c038af2300c796500ba11641d41639082a013116421e849708f64e84277500783c2161c21e80d902da241a7c5c3711f453e26803878920113cce0c2935a9dbf038ca0586f48b330ebc2cc4d818d96)))) (q (q (ReplayFast.packedGroup 6 0x4acc43c88010d9e153c37a8bff0d2227ba2d2c95512da006401080a9150a01f47f544ef8f6226740f0813b12da0b8c53285e70efa17749aa8aa709de272489b87a714462b0c2d2897b102e4b4450280d10fd62a4c24b94cd1182283c20583e31f6d1fae21a84390f2113be24c84ee8f23177c26b4581881a3c8209dc7b105c604ec10d87a72cde2b0a25fc4031bcd076e0d08f0a8277076c3d8813b15262554171813d14ca009c010811f1392040c25f84ef8f4e2b0a25fc9c90c32182c2d286d9154e1cbc38a90d1216e108c86941db93560b8a09dca65004e008425f85931d7a076c0fc81e3023e04ec2c087ad2af6124c4ad88d51d72253a09dc1e30032009c25580f5092e26744aa89ef01b2141408194130fd604ec82741db913613bc25f85930032009c25580f505c604f430c860b03b626744e480d90be21e442da8ed90e5e2a9c38a906e83b713bc25f85930032009c532849705c604f42f3802b0042160424988d725a2206c4bb85f10efa1e442da81db1e923b647a347918f2222a62068f0e9037078479344ef94ca1414171821712ee27242c095e2897f0b8c5328027004213bc10b8ecf023e231c00c8027095603d424b843510361414081941320a6435446a84bf01b22644479899c9037125c4aa89510b021eb4249895b11aa4a8c45393e71dea252434cc6cf2af913be5328435004e008434c84ef03f2047c49c895512a2140c67144ef85c61a6453288ad0956226c2828529092e179c30b86190bc2206c3be87850be2068459e81db1e9222a4a568a6501fe13bc22c87b1150922b6532889b0a0a42c440d489b8f62255234cca65115a226c5328027004207e408f8939127a25542e885810a061eb42f9895b11aa1a644a7d2a327ce252249cc5052169226e53282e3027a226a456c019004e12ac07a8aa7132e2c6428193a69137226c76c858f115a231e4a089bf139214142c295e312ed22b62da85ad29621e4244dcfaf154e265c58c85032bc51e4698e8790903725dc4a08a0d137d16961fc939b146d0b8e2d287b305c5205610a81a11029169609e85a4902b1054a5a47e5842a52d23c8c1a124091d1624b85010bb6533406e930c8e8303bcb1146d98bbe3b6234cc523086e163c74e45a59dda2aea2d0c6cb253d14be0688a0485c729c409e8eec83d3104c81981ad2c0504f6297813d03d20b8c2d085a50b9e1a644b48a650a16500c46a92a30db228c49f393e113751b66a45878f032626ec0f194608d3325a4532850b13ce01ec822939b146116968f682e28b430b8c29791ed14e1166620587a289d307842e8929101ae46fa171ca6503d213a409e87a905c513a609e896d0b3229940f482e30efe048400c8027216626740f085a1043a13a48ca85871dce2a4c542872b0a751686297813d03d216642d285a1211e28da2d2c96d133a29c409080190056009c010858d0b222a9c0c580a9150a05b403e8ff71fe20f8c4ae80f301ae3f822d0c99d027a25b40f485990a5e29c453282e30242006430b86190056009c1c083fb068e102421383e3058603cc50780d7213242541dc83850c0627bc83f8371053e038a274c13d12da07a453289c903c60ff40ca8cdb09d228dc98d8a8528fe1e442d0459994ca04f40f482e30f5225b4511899d03c2355447f8a371012203495188b719b63c0c4e48aa1154d0b8e4b98ac30a1626942e885a483d304f453281e921660b8c4b98ac3134a16642d2d2911d36235c51592d127b610d40b0816d153a2aca2ccc50713f62a2a1c7c01900560e3c8258188893310348a042e3a3da0b8a1c7c7490bde10d42c6853d0b661e7ca578407199d0d4e76b90e7069e0d4c87442e3827a14bc4b48a7114ca263c85982e3086a141c1c792911d36163446b8a1d25a21cac24c41e98a5e07a434c44f191aa124a1c7ca6902da455494841e98f5207a44aa89c9040308645c141e9840229941c781e90f5242cc274c743032a0ff40f1877f0bce2be49878817103e288c968893b0f2a13a42788ee711362a9a278c4350b1a1cac4ce8499aa8615021c7c9fd0402100c0fc813d043a42cc57c88191122205c492934b25a21d341fe81e30efe0f6c19583a50742157c9b887750e220e3ca0486f8871f199c13290b314ca00640108309263602b40a580d103e626744bc89910102421a100c13d0f5225b20f4c7a9146d04f610089ab027a12641c781e90042009c08f8a6509e225543d4895a89e313c4217c42f133913c685985990e8a040c9f3881b115a205c9a5819d1d9e10d436c84f10a162df440a8df90b4a4cec3d48ab322e228aa278c10327ce205c9a592d1033a10d4561877f09e22a4c3658a05219e0f743f290c88db3006401380f300ee035c828449983d257d410041e983d247b410041e989323b3c8598201027a0e041c78a650b321df436c81e91dba1d149f396450e8107a630c86170f0a009c01581e90042047c21a8019058603cc1f4917106e64c8c6b381cf0ad654f44658b3d0622178437884d8912f1a34055474593921ea44e846d98c32185c3c2877d0b32009c01581e91d9e0e041a385e70c16108c36c83e30e6e1d041968f9907b63e5c59e8873118a177c96a849727ce270236cc0190c2e009c16180f3290e01dc301c6d9232646241649078893308049b880e3071e180c21184988c070804747877d027a) (q (ReplayFast.packedGroup 6 0x2c12e40fd8c9a3d9c7ae80fd1eda0e242b1856504ae0ea413b85250a4e08cc1a1836506ce3b947b786f10c663da441487bf04ba1484031805f1da63a54a8e8ed71ec23abc26092ca9daf01142918527017e541a458c5210a4e1fa60e4818a8a2b11044588514821720d43f4810a9dab487c84682d123cd3b3e76782d305ae0b248c54ecf9d9e41ec16390889d9f0b2c16a90709d7b18fc9e44eb78eb61e9c89a4e4b8af24d226fcc7b519910e4e6fc83931c953ac6287850d166d3a763da8e5e9d3715b43cd84f69bf31eac89a4d6f9cde35163d98e349a374fa478e90eb06b2445a671c71d189d33868cf95dc99b338dc3d88e34999f13044ae4c598d3e3162630c69f016e316668b92dd057517fe3a885fe967b402c59e918f0592461259ec2d3059a4792590d0552c812b1e36895c2956700dcaf04aa1806e54a254ec57b2bbd2a3e28895e292bb010c4ae41bd8b1206f249cc5d912710e561fd83948b9b17347f14a8b8086515a0a4c21b02912a262be966894cb18b4b124a5d8e9258e2507c527141d02ee16580ba948f15f4b3244a5894a58ea522c0492ba928ce1758c6091c7177c47146d19d6204ea082c6d1020928b61fc9504943304ec9b64a178b0e4de2509c5e7256528462ec9598941f15947ab4a0d81de55021fbc5df2a1908fe1fb823e940f413479349c58806232a4e0c74b0cb254f2308c6050c221d2c34089ad98f61cda2aac5d10aa926460ee948e930f09bc1d4497d808a51124bcc0ff055e33624b7cb9702da305217bcd1b05ee01da4b2ca172cf5257631a94bb047502ee05d8eaa92b746a43af91ac92a30b5416b905a929b59e44a8894d2239254613f827d19c1253e2ef958e929b0a248984949929225348078297052a405a4a6c9492022470c14c91d6929325244a6827f050240d24a6c949203a0a1c908494984fa0a141419024927b252449e95d304fa0a148cb494992922c841448291239525268bd9179052e460249ec27504f635ba49cc5052cd9231e67887e58f5233d23edcc110f5230523aec1ad23191bbe6618715199115be377856e8da71bbc0d08415023a15bc109856d0eb919b62b696528b37165410b941a85c70cb41fc81e3033a0ec4ae587db0b3619b209dc2e302761ec4528453d8e7e065c45f4375a5fe0dd429e4537a4de06242a143778a6e0dda30bc1a10fc9184e47e837c871f07740ff410987fe1d0c084926685c70b8c09d8a5085c70e3c17187a9027629643da8499148516a6050929685c704ec4db8a6502760b8c2d4838f0da6184c4fd8a450afe291c24988d511ae4a8c45392d1151e03fc46389651316065430b8027115a514450c83eb084e0c4c1f182c2918f379c20183eb145a55cc4c546d393f604ec53286cf0da522b60b58f148da7291c52284f18afe50ec45384f0871f16a4171813b14ca22b41c787a9136e173c2858a4714b21d2436988d52b9223cc4b28a450d1a54f21c7c2e30b520e3c09d8612871f173c53288ad0a1604ec523898b127a085c4b2940311ae4b444638a4d071e24e249ec13b216224e63d48a58918f03640b681ec915b04ec4a645a98b520b8a3c8c68f1dbd16b634793d48b5316b409d8a6513f629144c5894d0b52184e3da8a428b53174447988d91122235c49292d10afe116428584350872184c4b287910e2222b40b08f1f149a177c2d481ed1a8a1e2a456c5d111e6236444888d5254615fc28588ad2726199c9ff8edb2a7a28b452c8d6724ce085c4db48ad8b2a01d403f81d513c6226e2b894388f23038ca0786672b06278a309c5d111e62364448857f0a1606cc03e8d4f27262934333816d27aa3c7a2d6c13b14ca006401585ad12ca184c4fd8a451316353c28392910316293446b816d25a2437478a8219136d184e09d85ad12ca299400c802b1316353c0c58a4d02da10d44fd8741148a0f9c283910e8b5b04ec5328eb7148a15fc283898b2166184c52185f311aa235c95192d10b5a28b493a89b713d214ba2d6c595211e16b44db81611e29184e25f8a6502763adc5228507086a0064309860b00421d04834825104e228544f145ad9d4216b40d28595086a10e4973951503a9169646b816d2829151e2ef8ea28a5f1ed43d48a7c891345741a8912285c704ec52a413d8ba2077428581030a8e53d4508413b827a04ec4d085dd03c20b8c53284890b4a25bc297895915761ea45638499139a226c54b87eb01a207cc3c888089137160c24988d50f234a8c9cd93e7147514be55d85dd086a10e42c1850b09d2500caf18a1311ae2a5c36592d10bbe14bc26e45a5891204f409d82e31db22aec2d987a926e62b1a244c13d027626842ee81e10efa0b8c5328aab157615dc3d48ac709121e442d289cd1037085c85847918a16141c4ac8eb7151116962f988d525464f9c51d897d0eaa1b4c4ac44898f522b1c5558519134217742f38019005625bc0c5816d09de244c40492d10f124a8c43c88d72522142c28384e509c62564544848928462732244c435086e0864a5990df21c21bc424444ef8ba24d9a09dc13b0f62267400c802709de1694549879101e61b2c4b681e1086a10e49aa8aa70bbe13523c8c1e112da10d421c93550f222a9a2d2c7b109de25544ce813b12da299400c80270956036428280f50b4a141406c85db092e07842f3877d140a5064404880d0d6e) (ReplayFast.packedGroup 6 0x15940ea82950ac23d842478aa108ea13045c58f6906b63af47b740fd80663d9c74a80011e363d640748ee5036e155c2b281d50a4215842b183711ede1dcc3b18bcf0a563d84059c491259d00ce74a80011e363d640748ee5036e155c2b281d51e9e0a5411685bd0a4a148c29085af0c7a00cc75780b3053e19645b7861f01fa0dc47b7852b1ec23fe495a86c509b503f67578f5900023c6c2de85af19ba2bec1748f6109ba3da42608b6c81d31484293805306de063a059cf3700be00c47a7812f052a06dc04187d30166033c7a9834d20b9033e2928527068902ce7a782951eb2000478d834906c641747a9403380023c6c31e8e951e9e0a547ac85630aca155c02782e71f4e095496c829f06920d8c77281d51e6e0e9c7a98033036e417402f83850fa621945bb808306360f4202ac5610aae1242026c64d2bad00fe314827b0c9a19c2017ceb70725002e23a8ab280033d547ac8ef91e9e0a240a980011e6e1484005802f00d203f402281471dca00fc02682c505aa03e47b484ab08aa3d947b08635047a20a43df844108da11c405582a11ecd013607e8ee5007e000479b828902a6148411b882b119a013402a8f67054254744058f6105da25747b484b71ec90156144824e809b03f4772803f02a60a2411b882710d6000479b8069008a051c23680ab01520a840d98632805f002c7a7828902a63a54026802f1ece0154045c4771ec9015601a8153051208dc41487d900023cdc76180471eda0c24769404d806a148416282d51ed211547b08f650c6a11cc11e88290f7e1f64220804709563b4c0a180f8805f3a5401a828902a6000479b822f0a46149c11b88290fb200bc0238ed300da02fc016804d1dca06dc1ac404780ba04a4043402f9d2a148423680471dca0134229802e808f3a5401a8153051208dc41487d9036e0db4017c3d51ec1002e7a78289005e054c0008f370a423abc01d82d3046e20844148823100e4af43ec8845008e02cc74a812f001611b41ea8f610c76114c226805509563b9407081b70012020a005c12f0116021c0db800b1dca0dcc1b28f6f1ea658341db831e816719647a78eaf05a608bc11a85250a460a84405807305e5011e757803b02a63d3c14482d3046e209c4358f67089e3d9c7a78289005e08d429085270ac2158c2ab81b3008e3a5415681b71dca0dcc0c58f6f0ee601543b18f61091e11d468f40479d5e000479b822f0b8216f429185210a4e01a405980e91ec2012c01680cf028a011c58c40e99d5e0a241698a8b01bf11c47b240b381fa3b94314803b02a60a2416982371046211441588cd10524af40008f3702da037c76983091eda192c33783cd0641011e0998f64805f054c0008f370a42158c2ab80471dca00bc74a83431e9e0a243f48f6701663dbc3b987631b7a05b460940b3808e3b9401f83431df23d3c1448153046a000479b802f1d2a1fa47b3960910521efc4108629066a06cc034822f044a16f429185210a4e3af47b482d5105e011476b8147005a2ff476985e3016611b407481011f7e110c7b0410182da05945688c73181a04044c087b8905f3af412f47e98a420a84677816d17d50d0e0178e95008e3b9401f815300023cdc29285211e9e0a243f482a12a3a232c6778f61070218d4295823d1ede209c31c886b06861cd23f4c0471e9e0a24772803f02a63d9cb04882710d63d3c319cf67089f1d9420f83d6866b011c772803f1e9e0a240a98f672c1220840008f37005e3a54034822f046a08942de85230a42149c4ec8cef089e3af47b482d510160bcc7ba80451dae2b9401680ab1da62fac0598c7302ce0cd4676444f9ece158c2ab8f6f0ee61d8c679433582021ee2017c0471dca054c0008f37045e149429185210aca155c03a828f036e07545b18b91005e3dbc319852b10523d843ec83350cb218ec7a7836d0c3e1fa4757812f05a6022c5ba846d0d8a113a3f4cf4f046a3da416a82f316e90db6290805108a611b41accf65026a022a19acf6f0ac6155c7b387730ec62e52017c153008e3b940db828f007e000479b8ebd1ed2559441487bf0fb20cd475783591da60174017808286b33da411785230a4e01b405f802d00a23d845328f64866b3af47b4823501a20b6412fc2f300ed011e0a98521031a06cc293818f008e3a5414780551ec218d43178eaf007608f441487d91e9e04bc1ea808a82a70d241ab835906963b947b78f5304be3d9c148862f1d5e149c0a9836d1ec20cd474a462f809a57ba19acebd1ed2097c7b3847505b2333a12fc6392791000612b80010692283c19a400180020e147a985250702149c1a3402f82523d3a000c02f10424c1c000827704bd0f562398f6484bf097c12e865100c63db41858ed286db1484293804706da063a1a1c75b07a9098e96584b91ec903f62908527008e1fa2017c02f04ee1484131400184ee095c29085630aca0ea419a8001105e208c07e82638c6a18bc7b08f6908aa3abca9f82d31e9d03f6000882f1046158c2b2825707520cd4017d607005e00d401f8e951dca22c477c40018ac6159412b83a9066a3d741c482770a4203f440388210002501c1318f670bea581c02180351ec2547474a400184ee1484000805f2c0e582474a86351ece54747b0433586920d2cad48f5281fb3d741c4827704be3d647ae838904ee17f407e8f53066a))) (q (ReplayFast.packedGroup 6 0x3a8a1c9c3c729d10d6e2b687a286ab0054055431f843606949a941598ba223ca067c0cf02b21ecc3da8a231442370437388e482b3033c3c08355063e1ed43d98c111726288c5108dc113aa0edc0cb8749225a05621aac0cf27361ed46c5431f8f6a364a143c7b51b81056663d8dba82a7018c7e440cf88320f9418f815307aa033c3c0815906820a1c209821e850f0a1c91e415988320f9418f815307aa033c3a48159043e104c9e542078f0227520acc41907ca0c7c0a983d5019e1e042d98159040e182c00c84352bb60d54a078252840f10641f2831f02a60f5406781590f6a1d243c0835b040e08b41aa855713590d6e1ad80e30c8e49ec1d683c117390d6e31e8556868b18e43ba420788320f9418f815307aa033c1a2821f0f021e0c30f87490b7e17bc5dc8207271e163439b8c7482b31d243c087830b7e16cc2f7818d2ad616340c490470e4e187c3ba86550ce6081c0ac40cf8e921e042df85ef0b2a0d6c3cc856506820e4c0e293912a7a3bac32a8639266a1ed451a80cf149d0e4e3c087990aca0d043a487830b663a3ca9e86392bb610d42ab822d0725155e93d83ad077e275434789dc86b7155c885856324a20d6c91e45638f021e0c2df85ef0ac5178e32393348ac7165491e8357069a46bc918822d0c8e0d0483a8ea1034a198c30f45578f023f64918923d069e0d2c92891af2b8e0f821eac31f08320f943c0855707aa3f64918923d069e0d2c9288f8d235d0f563d987b507aa314c2ab831f08320f943c085b30686442c0ba8e8087ab155c3da87b3063e10641f283d52216314c0b58bd287ab155c20c83e5063e1ecc2b18153043e06b43aa878107a9158e934923c8ac34c94a6945578f6a1ecc0a9831f0832155c10f8e1f18a62f4c209816b2342148a2abc41502a61ecc3da8c530aae1e2438885610f2e0c7c20c83e50f0216fc2d985ef1576387c6648ab71d024c3c2c783431be205847ec81c5074e148c8cf86631dc6190c99a45578f02155c39886390c7e1e6437a455788320f942ab456188320f94294871d0e66155e923841f2445148e9ed847596fe07620a9c41907ca054c23a85c708c61ecc29184152801148e20c926922c111d63d9841907ca0c7c0a98df90f6a1ecc8b58e1f261e10446f8444f8f6a113a0a9c31f08320f9423a81530aae45ac3da8be3261e104460d415388320f940a9831f08320f94291447588320f942b081f908ea054a2b0c41907ca0c7c3da878122d61e642b184752c6a2cc498785610aca25ac4b68bcd13aa16349c645658bde1a2475088e48ac345ac3cc85608ac71ed43a48781149e32845288b3113aa54f45d441538b8e118c3da81531b9111d618f841907ca11d4291c5230f02171c231834122d6457c3cc832d0f6a158651a8b9d146e239223ac31f08320f943c0856108ea1ed47ec915f065a4e6c6484561a2d61e643da8b5b138e272447245578f6a3092291c3c122c113d65ae87b116b512463d88be288eb05ac86d431f863e1b9c1f58fb488ab1ecc740444f8f66314a226c1a507ab3f641d243438b1e222218fc31f08320f943c0834107d60d0c47787b50f6637c21e6c7170e3a37b21acd02f248e3fbc3988f8d0c7218fc91f91a32486491423a829319ee2a2a18fc41907ca1e041a083eb068623bc18f93e106b10e4e48a8afa831300ac00c843503123a8a1b6c7b514690d663da8c90868b1e049934343863e0d0c3da8ca086871ed49f087b31c3d0cd63d88ca0863f0fcc1f787b51b910b9e57d86472bb50a1e20f921684f716544ea938c84c70c247da425585de093ea468076841f190c107423d85e23c6403b42378c8618fc68d4225877e0c74905418f835a4aaa0b2cc010a9235aa0a9c3ad22c10406857887281fb05c488540e9a03e0a1c90e40df8b2a4c7a067c3ad065a48a2059c25100263f5a045c2310a4a148c354938680ab0a0402640338b7e4faa000c52100023c6c7ac803300aa23f48ac951d05ce0ba41b8836f06c63d847578f691ede3d547728f530c621f3a02ac0011e363d640598f6f00aa3d840458eaf007a3d9c3138f5501be033c1b783631dca3d4c29587c704c5037e0008f1b1eb202cc7b78f671eaa1d8c7a782970aae158c3b9808b1d5e01547b085bd0b5e190c7b484dd05ae130469282431ae5033e0008f1b1eb200cc0598f6f1ece3d543b185570ac61dcc0458eaf00aa3d8402485bd0b5e09541748f6909ba033c2608f53069e36ba059c5250a42158c2ab864706e21dd439a408b8116000478d803300923d6417394871ede01547b08f670a42158c2ab862f1dca3d543b9852b06b61d8c6de408b80023c6c01980491eb20b9ca438f6f1ece01547b0862706920dbc1b18f551dca3d4c3b180410e02037c27a40559ece000478d803300923d647a7822d0a42158c2b28557259e19247b2808b05ce3b5ca358251290e3b4c1b1829d01463dbc3b9812d00a9022e29080011e364b3c0198f650c923fe47b380491eb23d3c2de85630aca16bc2ab8eaf09b604cc17492fb04a2521c1b1829d01463dbc3b980559eaa3d4c1d38f370ec60e1458740339eaa3a547ac80011e3615942ab80e91dca07540db80331ece03f40598eaf009e0b9c02a808b290e2e2c1ad8f6e816700cc0008f1b0aae14842b080b31e9e3a5409780fd00663d9c0008f1b1eb203a477281b70aae) (q (ReplayFast.packedGroup 6 0x4f5c53443d9846608c4517956b21ea436c88083d9043e104c8854463831e118c196878107020d040e2874907ca457c058821e88c71e040e28749040e063c0f085dd019e1e0c2d98b89143a286c0cb8d9f08c636741eac58d07aa302430f44638b06286c50e816d09de20349688801116e235c0dd939d28fa11cc33f8d98889b05d40b58bb0838b081c06781c5089a14f40b58bb30f622ed2226c0cf040e063c22684b30b16156c0e285c30a7a118c7238bb51c5a44fc283947b1c7912ce0e280cf040e063c22681e10bba1e042d9888902c207c440688010a7a118c7238bb5223e4e6c6ea4463840e17740c781e103e22034400885707ca033c2e387170f622ecc1c99137078e06f40c98cad06c2374c231841315fa084c11a82230606050c63641c5819e081c0c7844d0f0216cc1a1858f1fb20712226cf850a7a0e9c0f285770af6391a1d3ce4106b31ec472141c5819e081c0c783e506b229cc2d987810a7a1de42e381c5074e1cc42d9878106861d5422687990c5d0d662ee81e10b661e041a1816103e214f4409892f101214a43bc85c7038a1c5c3d8878b14da0e9c3988f8d0a721594259876306b248d2259c1e10ef23c14784916d10f212cca128d4486b30d0c29481c90ec60d641a591b4874f3ae40d287550f0216fc2d985ef25fe0e9c3318ce10c924cd20e2c34109da3b640e244ed9f0a1ccc91c84ed0f62367c1968dd289db36841968dd4838b0d040f085dd0a520d0c0b0817d030607c4404886d0a7a167c196933b22be0fac0e281c90aae29cca1984ec8b3f374c3d88dd48aaf1c5c3d883590766374a29ecda10f62367a276ccaf261e37521d3c1a506863f641d3418f819e063c2768e010f6237fa276c0cf031e290c3c08a4113aa1d241038d9107ca19fca9e877501c637dc5d1858d0e221cdc0b58dfd031a37fc3229111221a11c4ada418fa3da063a0dcc58d07a9063e0c782070aae18cc70f8589226e328424c81b917024e6c6e441b98c66387c89b816b194210342e18b1303721b94a218b7b15fa1e8c70380ff1b9215b403e81bd0e72200c70687ef29ad06e6319816b1c3e0f1c58985c31c2606e4703939b1b9206f44af87ff1c324b440f681f701b2168470641b98b4e168c2cf858900fa142422c81b90ffa229c29e84ed0d323722319ce1f17521c5c2ee85c7115232840ee863329f63862319c5c7115216cc65087810b1e0d0c0b0817d250618cc6e446318f0616cc20586308c6707745288a4f0f0616cc0f887191011063e103863323da063c3d887810f0616cc3e78a5314aa2eac0ee858f068605840be8f15250620246e58719a54650141f586318dce18c20c7d1ed0c66155c10387b114a629540c78f870e31063e3c0818f27360d0238cd1ed0f621c648f68557040e1ec452a8a530b0605ac3c0911f032e0ec43ff8d4125a2328c0f6840d228253f4a688076831f160c3d885dd1a120f0c4748ca3081a063c6e5911f032e45044008b1511b25724a3b8e0f287e38223e7c5c7175622a465146338aae081c3d8863323da386c4af8719a736372a319c7790f6217742e185b30c661c740ba85770a623c7c9eb88bd116e0774409892903da1e2c06886b7097a136c64d8e0f2bee2e92319c7811c362934525827b174d155e8f68d950f62364a1eac5650e4e1db2103c20707aa2d04612898b13121e043d8827b184d0f562ab85c70e320f543e788a923da1f4c31987b10fd34c3c5f247d398a652145f147358f622d221eac557080e0f54215471998221cd438c43d58f021f3c1ea897f130609ec1ea871918210f563e987cf261e0f549cd8633983a1ec460d43d58f0216cc7478edb0c721cdc1ea87e90c661a244c247e98b66155c74787811db618e439b83d5080e1e644c288e48fa7171c2ab87cf11521e045f1897512ee1ec413d8be48f9f081c5a387b1169247b42abc0cf0aae1e5e61987b118611d8e0e4876506b1155e06782071686263c4c6878104f508de3a487810bde0d04638855711c908362e3821f08262322103c0cf0f2e08343b183e51862263c4c6874903661e042e185b30cfe30ac103877501c61634388818d185e1cdcada82370c8a143426a8c2c840f033c3cb820d131e263410347c78a0e56723cbd1ed04191d8e1068735819e47b4605420d841a3044106878118a6309438b83c70e6a4e6c1a0915b18351cd63c087310c7e18e437e46c582e230ba106c0cf041a1ec4619420d841a1c620c7c407031d08363d887811342267c10683b1078630745f98755080e06a413584271f0e1c041f4420d841a192e373957c841b309c32585830b9e1e042e385b3183a065c9878be5081a1b143888763041a157c39a4763a61e2f940cb85830b9e086456b94771876162c39ac88902c2216493646c58b0606cc2d986c504322b5ca3b8c3b0b1614ec4448c4102c22fa4ae446c58b8e16cc10681a70abe5372325c1b30f02063439986c506821c643258c1d297a338c1d8922e8c971c5c1e3864b245e30641968c228d8b1b1438cc7b118251c0603986fc8d8b101c3aa8733036606343c081a904ca1ec45f983c3189e338c760464b878e05c438c9108868b0d1498f46338f022ee476d8a5d0d5518c6a69862faa6e1bd42b2c63b0c724bfa2b1c6c90de904061fc81012675155e2e385b30b1a411c3ba86530d590f5621a8eeb038a) (ReplayFast.packedGroup 6 0x274cac886c11a91209e071937106f60df4341890107c6237a410d1710e56598407193712a3224023ffc3f90efa07742ee819d1d1e1c4441093e70202549c40b880b25a24d2c4928a0507ba1e2c06882af0d6e1ffc1f182f48fff1d244ed802b0ffe4c64a1e8cef19d6555467648219042208e9878cf0904327b44f7891c8f9f47b43e747ff8b1a1d249c5904b0eea1c844eb89d48f9f0fe43be819d0f9e4f9c08083990f52205c463816116e64d2cae281d91a660cac2c6872b0fa70dec1be83e312c91f3e1fc85dd16e225ec59895c51236205c6788d2f02c24d2c2c6872b2cc215040ec80e306561a34969837c8f5f1cdc5f887a923da2fd23b1c7a917e91cde39b8cfd0f6a33e239bc7370ec61e665f887b517dd1d8e2ee876313da27bc6838d11255205843d58d370e9254c448e85b316e259d43cc8d2e8ec71d8c3d4819d07f20e640b087b513ce279468a87492a6224742d98b692b8a343c3ccc58d2cc51cde39b8cf119d21ebc3988cf48e6f1cdc9878d070ec71ed46814737869233f467c87af1a021cc601595b08e333b6c9f28e8e8d331d6c336869919e119b63d8866c8d3333f47d58c668cdb31a46798d09261e33fa324c3412bd61c2c9c84645a6321a34336463381ae4e5a318d62d1dbd168e767919923d60b34848459fa72a10822ccd3b7291d1596b238c9307da328a2b1d40f0aa21dd22b0d28d1e59155e1b58fa28a7b18b401e84408a7316342b94537859604a405d8d4b064513d678b945b0aee15f45e94353878623a2015c0cf00561034373842707d20d4c259c22f04620c3a1a9c6e72c0204ec05887530f0208de03986f8840f1e043c18560831f4fdc9eb41899012152cb2e402b819e57d49cd80cf038a063c10385b307d20d4c259802b031213d40b58237226e0b8c5988a3907d627fc2ae8630846f08dca518c92846f05ac0f087830ef20cb48a18197076233244e387170e7e0d7c9a6885507d624641fa86e70cce08da27ac4f5261e2e7c3d88b9c831316cc0e28353096600ac0c483d4805700ac00c84350a6d06262598353019e0fa4103818f0bba1e042d985390aba162c0c4853d0e62158c48d855702c21b2c2a18451002e4c9c2cc455783c21e043bc85b3123625ec0b088170a864b449a581f307ba034415782f3045a2bec9938f870df514f62ee86c90a7a1b242ab856387d627fa2abc1e10ef216cc48d897b02c2205c2a192d1269619240f98e8d07b914f631c94aa8a7307142598353019e16cca758630896747b40674353819e4e6c0e28207031e06348f6873306a612cc63f8c8316a2321c1de871502da4422259c3d5096636346de83cd87f257121a9c78106821ccc29c8353046a14f41e685570e2e52944b18b9b02ea216ca8987651f0e446a1e6c1e102d644dc1718ded079a244a2abcb9f179e0cb40ba871d220514f639996430a7a2d745ac913916a514f60b5910322120f1c9b14539845a0d4c4b08a25135e2e1c50f44ed80224aba259c1e126aa1ec46dd43d597260e263d88b9484f705ac1e18ed0838b4e6c0e242378ac6534a0e2c2070bba063c06785c7115208dc1ea8389038a1ec43c0834123da09ec4e589cd0f06102c37394ab29a61b24321863f07d2338213dc9cb139a0cb43c087830b66566c7c38cb518d215fc1d7840b0dce27fca69855d0c5e3314b2181751e2107161c485c711521e044d889b304f607121c4c1e10ef204043d883d90da247b451c83891bd90f56103818f019e171c454823723da4e6c1ea87b1190d0f568f683d50bca07842ee87810ef216cc23183f927ce06743d8881707324b440b08a05068636f428c8b7d118212c45638dae88c71ec46c643d58f62289211bc781046e2884511827b0b66033c11b8a230b8e22a46428a21031e1e043c187791b82102c9cd86e713fe362ca69855d0e760fe43178733293a49441f486c90dea566c7c38da519e20eec7958a2d122d08de06785c71152063c1038781046e27244e3827b0b66171c45481e10f0233241ea8c910eaa101c0d283a51fb20d0c1d18cc287ab171c45489c7139244e41c48cc2846f063c987939b019e08dc2e388a9040e063c9be8a351be20f541c48dea87ab07841d143898b1e18c211bc7811db61b444ea820d8d1228d20e2c7b1192506e63d88b068313321c3d88c84819f08340e281890e92081c0c781e1019e1e043c185b30712569411b8dd314620f646e881b90c3e16546044389841a07140c483e5031e0f5420a81a10f020e041a0832d0b8e2ee491882130612473c1c4922887ab063c1068189038a033c98787810e9226e44dd83d485cf0f8417342378bde3a8411b420d819e0714106818887ab2754a9e4237846e23943cc92c6841b1e0450d8a1d04f506260678463031236245c483e5040e0f540c68d9d02da08321eac189019e286c50e81c50e921e043c185b307a906260e28207031e078406787810f0606244b4896717660f642598bb109da187a259c0cf03122ecc0e28749040e063c0f085b307b206e45d843d98aee4f5a0c4c463038a1d241f28207031e078406785b302d623fc0c4880d116e3c0c0dc818d1ba2083610690da84d709ac1d44189840e063c0f088ff101a22dc78180cf07ca118c0b583d90f021e0c2d981c50312187c25984ed8b1a3022259c18d1ba2436c9938afd043d062653881890b06)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1a3498c8b878aa2038a5bfc7a918a12df636586f496931ea45a44b778f522f425bac0e7273d2dbe08e831296a72d345a94af7881a2bda5b6c3b91a6528363a086cb141a4c5c9674b698f622f3a5b2c90f0ae52d8e487931896b3103439b43598f6a0d625a9c7b51bf92d365a08b3496931ec47424b418f5247b470e4b358f62386a599cbd11bde331c6288dbf15db160c0ee8b8095cb144c2744ad18a1613a2550c0d715412a2e5458e6d0f5239a2550c31921192a2e5458e33154247b47354ab395ee1cda550c7b11cd1158e347856291571424455420b842a082a545c7b51cd10e7e1ce839f0f950dd696983748cc71f2c331875881234f34048814b009257e2048c22d279a02440a54a5d8dd25352526c04f2be11b166058b891b36367c6cc8d9d02da1ffa226c44d0d8a2d0a525c7ab18a9290e0a7804502990e0e1c187ab0f6a34da2e2cbb70f522eca27ed5851c81082e08a84fb09fa171410549a7934e09d413cc279203d28c68dd922305a642b24f9c9f323651e6e3cd87030eb128be10d942c809b4b940264a2d8022006c07d4a1f828e10b250ed01f21f606dc90544f9887213e250dd01923fe283eaa391c0940f3f9c855954720f927de14f86592a7127d64c5830e93e747e4163921a93e3449489e89ef858e453a4f1c437087213dc09d497792ee01da4f0cbcd17822f1c4378bba93b710dc21c89db0275277e7ea8c9119420fec665467b8dc619ec37d49dd8ab61dc24edc6e909ed27666d985031b55275e18084269377323c6419143193d174e2e98e4a9367262c37c49b18462262a4d6d1a323e20b1c90549a98df2194c37e49a7a3820b1c8e244f9886e13e409d498b8dd204ec2ac4989804a329a4c2cc25189a311c5f18c5503c62be43bf8817187e260e2f392ee930314342aa497f82960c0c37c49779daa25dc4bf82c9215125fe8fe897785ae0b2c84249758046005407d48a991524392458c6950df50b8e0b582e28aaf22c42ab496382ea175c947937692c3593c51e482b8aa651420d5d4310355155e2ab918e8ebb09943ae4821904220aa4aecfcd2659254602b895d12a2455a4aec05722892546163912a922b24544a8912b05a641b248ad1212ac2417a167cecf059d23be6c58d8f0f5a3632472c513227d23361fe95c48b47099415288cd028e0b660229014859f168c16782d923050b3e83982cf210120ae4159192919b0a94186814712f922c67659185059646aa454c2d5059643b242dc77f03c60ff4a5f8af890b34b4498848558caa1a52417c023002a03ca249d4cd2512124a415d225059e47a2414c1a52c61208e0f193e327cd208641091bd058e480a410c2cb2985202e9b896308fff10f42868efa867f0d0419f861500460b0a3e7c2cf21f9155e76491e485ab43dc87982d521c50146028845286af109439b434f832a160c2aa434d830a073a1a5c34b069a334c4268356869b155c1a5d16122be0d2c1a7834d22e644941f090da8f5f0f848ac80e286af4584892835721b5155e3d78aed256e00542ab47af80a63f6430482528e6f1d24015879e8d33086c04b81ce8cdb281c933460f842e068459994008377183c6338c5f17b231743d881bb169a31a42ca87a918d607844d489a71db619b49c58c5b07b24f94632466d9352269c48e41bb83c2173c8a1819718b61ec463495510b061d248248c6502da13bc489880d25a21c4440088b711ae1dc40dd939d0be616442398c628c1f183c3368d070f623422336c737033a07e4307877d03c60fe433689ed13de2fc469a87b30d321cfc68887a71a6e1ffc0b087af16e225ecae283bd102e34bc9a692d1269624941958a0507ba034415787cf0e224ccc410880b07c635fc17a824b0d9601cc99395690ea616cc3ce482193da078ca668ac71a451f3e2ee877d0f9d1ebe3d98d110bba0fe40f1877d033a1eba3ffc7b31a2217741fc81e30efa067448d8b710f5f1ebca3989230f9d1f4e35e878a8f5f1cfc3be87110e2a1d84697934d030a0cac2c787d28cdb173c39b83f903c61df40ce860f0bd619b43d785190f622fcc4f893e70f522df440b8d390f6a4b444608d1303e612c45638d248f5f1ec4698466d8b9e0fe43be819d03f219b43d493e7102e4a8c49288d50f622fcc69c87b51a261ebc38887cfa81220a23d7c39902c21ec42e781e30efa17ac3d785550f9e349429d932d1a3e156c28387391a551f3e3d889f113e6124c2868d2b1aba347a3d7c5750a8a15fc995932d1182347c2d88d251dfe125c69547378c1e33f43d88cfe8c1f1cdc5f68cfd13be27740ee87a91a021d243d78ce500560f64a15879f19f60fac598860f16c91ebe3d48d0113ba277c8258af7123a33ec1f595c516c91cde3d787371a0e278c4f087a91a161f3c8258d0515ee24741f595c516cd1f961f195f48f9f07743d48d0b0e9227844f18ce700560f64a15879f1a0a0fac5988b670c1f3a3c52e860e8e6f1ebc39b87cf0ffe2084411877d02021f92410c82107f207742ee882b27ce205c968934b03e207640b0832b104d20ae2ca8c0913de27b438887232a4e20a4039880a90530fe43be81dd27ce549c40b880b25a24d2c1f18b34904316541fc877d03ba17740ce85eb27ce0e643d48817103e05844fb89f525a24d2c33b8a0503b203441958c09104234cc28c8b7d0b5612c469388270e22) (ReplayFast.packedGroup 6 0x1b3c555807708123c82555c1e10efa0f74157893908122dbc73a46338efa07842ed83f910464c3c9f3891b055e36ec40b816125a24d2c4928a05299a0f6c068807706562aaa2d6ce19179a2a9c55286131516176c0c88c2f1d0616b46dd8b4f198610148a08b9b163116b698d8e590efa07842ed8aad198610148a08f21163201dc793850f0d7a203c40987ef125e18cc3c585ad1a5d2ab63be81e10bb62be41fe885b102e246c19592d1269624940b08a05299a0f740688077055e2aae1f19294955300ac7e2424783c253320c8c4f50c262a2c0c88b3515522d245b487b1189e2a3c58c8247252223549518b49166a4e6c24c8668848f2aac28685031cb6357473b41918c262a2c6268bcd1d02091c0c68dbb0e6652740b58190848f3a043d38e831c3207845e68aa7154a13d49cd8deb155a330c206820709322c64793880d100224dca5390d700ea39646978691048e0ab2556c7a71d064e6c6f5877d03c22a9c55283f927ce205c968934b299a01dc1f18d7f0496219e20582068f232e1ca9e46138c262d4c2558867189a2a9c5528791155a330c572c4090c1d2ab64fe8deb1c322e4476e807727ce549c40b871125a24e44aab93da8f2312ac43386131c3231343be85dd16a6078410b821b19862c645a287911d060ff40ff881725a24d2ca478a0503b20f7403b80d106560abc36582f508460f8c6dd930f105237aa3c8c6130956219c10b8cc316a6165470c8aa7154a2ab49e78b911bd5184e25588670f22184c5c18cc28c2712ac4338e19189a1df42ee8b5303c22f343c88ae51d060ff457c885b1662246c40b832b1b760584968934b124a28141ee8edd01a20abc03b805713221e2c58c871102a2184c0714b538956219c5a98e80941b1a3c37d47918956219c70c8aa5154e31345e685dd16fe3a045728e83141a330c10c8b19173636ec3c88b891cb12e6e0f08d5504f637ac3c78d2e8f23161c10c8b19173637ac204874307f617743be8f2100ee058c404880d102624c4400892f0f2a435c36787911a5d2e6e2ee84051e4201dc0b1880f0fde35d43c78e751a5e14243194a0d8956219c62685dd0efa07845e68aa7154a07e41fe8af910b62cc448d821d102e0cac6dd816125a24d2c4928a0d140a0f7403b80d1055e0b241688c650f161b043638711121e503c071837b06fa4c64697842311fa3964040902097234c3c6dd4b7f8956219c5a9c7a715ca3a0a5a2c0ff0206562c73a40518dfa135402884da8dd74e6c6f54207840e1baa572c4ab10ce2a945634ab38656216a558c7ed027d29a6201963090cf2a2c5a980f110cd265e2038c5e932b1adc746486797d22f6443386ed96fe26544cb86ec90cf26544cb88670f5231446178bd890cf30644338bd9132a265c5bf840d1565219e5a285cf132a265c5f087a9261e4f9c3d88c51181e4a8c62793cf11aa156c2c894030e7230dc2838c44838b17c43448ea12cb503c643381c501e10d2e1f2834a838b56141ac87492a6229a40e2486781e22d4c4338a8a95331b2c3a0951d0df9219e4338a991562068410b9331155215b439c813b018d2ac654c886715624e6c5cd81e10ba219a440b92d115ca2c640b187e500ed2b962e8821b1dba379c03b8f1503e605840688a2f0d32053417f968116421b1c1284ab1955e219a334c7b10cd12abe0159372955b16543448eb9174d2a668f6886793562d242e883450efa2b2461d810127ce2fb440b92a325a22354166821b1632058c0ac80771722316a166d3e7102e4d2c96883f903c217442168edd00ee208c78a81f307b6058c16682c902c20cac58c9121145e0dc441347bd90da4cea334cded27ce3312222c0450151058e0f0948e81e32d4c54580f103c21744ac2939b0dce302c1ac8bb927c250ac1f5821f18ba16cc3bc85c327ce208c40b92d103e6034426d86cb07ce01dc164914e81e32a2c5a980f108064e6c54c8b492636109c62d8c6906923c8403b816315ca2c620b1d39b15162d2498d8c5b0eb60e0420c91512ab230ec0b18507155d058e0ca858303c21744948834f11aa235c46c83fd25464b444488ab1155a39e445c81f103e603fc05a810702d2058c06887bd001e052c433888b00ea2d849c9917507a619a42224c6997da0fa489f86cb0a0e564c557c7a91cf12a669cd8b7681e303c48f68aa9158d03c65bb8b491592450c5f680f108123c848a08077163213a4285851318b627ec942867b26324c5c54c8747174903c65a4914317da30ec1fc834f155e2c64078821d00ee035c6b14aafa7ce205c96883f916921df40f085d12ab2283409d807703e6208c06882af18ca1b0436387a9155e39e448785072632316a632cd7709b24ad41674c63843a10b262fcf210e6d31763da8caa98b71ea472e4c3b8f52331a617c4071565308e9998c74981b1c4439487230f16275499386f292ff25fc1794c0b8f6a37425b6c40d084d2b263d48dee81e32ddc36583e3262e03c456480af0f522db481740f18d964c5c3478fd301e23a5a600d14317db1ea46df4aa98f622aa2506c3e314192fae2d6878a97d31ed46174bd98f62313a5e8c71127210d1620181a50b2a1d34b18931f084e0d1438392c2979f00aca154ba7880e1654a388736974b1b04b144b9f814a597a534c7b514ce29a448e44ff89fe04ea5cdc7b119892e4636593169713)) (q (ReplayFast.packedGroup 6 0xc5c69b48c9876e0ed45b948539562058a1afc74d0342103c3c783a506be34da40ac1a10e9a1a2475086848f4b370c6658e911be51e7e0d08685881e0e941d4833904da59f22dfc1a3011e075a2dcc17512dd159620788c889c738845ea8e61276a34da23ad2f71e5901be3a185e924ce0674950402580de00ac99b87b5004a01bc14381750bae37c41d6871d10a611d2037d39b00dd11d63da8e1e840b077493a904d291d01be3da80251be201bc6649275102e387c102877d199207742f585190bae230424a92d10dce36047378f2713062cdc73d81171ac108163da820487570c5c53f420580de00942b28df1199200942eb81dd00ee49d440b92d1291e2cdca668e6f03e617ac70f84190a320f9c3be88c110461b9caac82c9244239ec271921a834f144406c8eac82bf0f7436582af05e60bd490983710f124852037c06f004a205420a87b51be22cdc2b781a702be0c741da920c834f10641f380770636485a0afc4150dce12cc369813b034217bc69a8e1f048216fc12084150dce12cc369813b034215743a78753075616e403981a704ce242410282fb28620bcc0bd815f01a20cac23a8a048b7f1e942df85c71f0e500415382ad039a02943e545b989660a9c1878687203515be6f883ed1c3d104e3da8b3687570604b2c406f804a0eac03780250f6a387cb3a8cc880df009403783ab8f6a2f4a037c02500de104c2b7406f804a17bc20c85290b721d540d68afd206659dc1d596210dc216fc2e393350446084c03781450d0a1bf4320848c8b7300942b7c7b51c3e44bc6f84211a29a10748b1406f8b2e01ba0d5c75508263a620d3c4150422069c09d81aa842310542b7811d0ae208421b6c7a30f4215c4b0142f1a05e491491f9241010a4312012c0250f3d033e1788a4d05e9009601280ce859f00740cf944e84172c648b0405185e24a6c17a402580a20094368891d06da0674105425f8442511a105c4190e924e4402880252a621b4448e8231045a00a43bc81dd0e22175c37387a307d6514440b92d1124a07c40f9816101a23ce41f3940905e501462f786891d422472012c529004a1b44540891c804b165460487492632571c4f4891d003e005c012846b0dca082ca1587a30156170ca0d820909f500964f4891d046208b400b802503421d2498c953d272216542f785730b7216bc2de942b0de2014412f82151669097e07a82cf04bd2cd69d78f069633107c8a7479f8f3e033a278cb8f171613c45c64ac98d9635da067c419019e56c23cfc79f27362c6436887230e522b24388885f03f2106410f8b350f6a2ab65568b9c966b1c8c8b083710f6a25ac5b889d522512c663a485292a621b443c08b189667141c2aa4b19955631d257bc0e30cf21a0c4ea9335224d2b26368868f14164c9c5064aad876a2dc2555c233002e00a4116818b06f91e7e3a493e113fe1ed43cf8b5a95031ed44e34a7f876a10824ddd335285523de157830e86bf0cac1df835e90a70cb447b8f1110a6152c2a49146918b07742eb81f126163342413c32b27711e7e2088ca1225e32423c8c2f328160df2376c6c90dd71a1c37e44558c3e0afc4fa43a7848e143c87f435982920e9c1ac8454874f05241d346699eea55da319c1e103e5184e3d58e828c1f302c6f5419184ea46ca0a4c1490322183c3768c4c8c1f05245ec8c4c868b060434c4149832226ac0a442cd9d42183a0a4c149169a38620a4c6330c262a2c0c8814916320b3406c8a0510124a8c3348b490f520d143cf466999863a0c33687a71bd60d1474042cd82922c643098a8b01b20b343098a8b01b2281440492a3273647b433442cd940a20249518cc327ce1baa0a4c191043629fc16685e90efa048431986131516176c20c87a90f4e330c74083fd227627f46f587430f22209c0a48dbb0c920fa49d4811b18fa0cb416288c48293209c2ed89bb1afa037435e81491421209e24a84971f3a39d20a4c89d114a228c951886d102624acaf381d903ea1e2c07f832b02c21c440a488268f23064489d8aa7154a086c3098a8b0f221a3472c85011cea1ba4a4081170df2025c0a684a705da25d2166c77d198e3a0c5a489fd1bde04041668bec94ff06444ecc21b2cdd26ee10d8edc8293086ca16814902c203440fa48c5875e21cc98388c510860ca47b949978d921a1437e45058a0a284a3cfccc727ce37ba319c1dd03c2327a2d6c1170d660c4a2c0c3c316f106462c08c4d03221ea48f68c508b0306442d68b410b5a06442c091ed16ed16062d681910c6616044cb8b5918022b222c0c5830c262a2c2c0879f2522235c968824700ee26ec76e479f8f3e2a2a2c0c6131516160403b824725a2235c948850d0da22f6c53f8af6937708645478b188c6716b40c886130c66265c4dd87a916661d2439b802b07d62cc41a7943d13b1265e3098a8b15522fb498d913f0a1a316a319c613151618cc8f68ac918760fe41a7879f8a1a2f6c62d46338c262a2c3198c3b2636316c2869291069e235c1f592d11e42091c03b46338e9a184c54585db080e265cb27879f00ee1de412392d11026235c49792910a1a1af43c58711271616445408c2e8b5b38645e681910c262a2c2d68deb0c66330c5558dbb1aaa2d647414aab9bd618cc6618deb154a2a9c57b8e830e860fec3be81e104022c647938809101e21b449888a30f2a) (q (ReplayFast.packedGroup 6 0x1774428877d140a05a441182c9016e3c048b485ab1e5e125441f8f9d257a39ec24b80e089ff033c271cab7157600941ac84150dce4ec4a6c836d005605fe0c3817f286110e621b843909fd0f0612b82af2ae90efe3a487310e561c843a4802b17f10d2e077814a85730bd41b882f282cb355465040cf82ca0094067860f0f6a159420c822107820d2c9cd83170bda138c3d58dc31a6e0efc15c44e38832138a2f6c58d160217740ee87ab1b862f5413d8d3686970f042c6856508320884642841916020d2a2b2c7b529260f069cd8612862f1eac59c424b888e280a108c5950e56061463c9171039e359c3b940cf82ca092c108860f0f5615941e0841909c61ed43a68731034a17b4344858d0832037c9ff8c090e42187c1f28dc31a6e0efc905831700e6033a428c5dd255120f642c88168c1f1eac12582110c1e1ed42b28df31b864c3c71046b58d6a56f42d88d53265517b609d85ed1ef11cc62c687272b71183e0b2860f04950f062b28419043e183c3da87ab03ba370c5ea816b0782177447f93c5101201d495195531171183e3da85650c1d0846125949304211bde395858d2cc228042a042118496089410843b581421a34a1383b4844b1cac11242118f6a059412585650e56503c37b8419043e105c10846f790a22ab2318ca0b13160c1ca33460f8f56332a2b2d04b0e610fb60c1894e844b4dc4112424b804a092c3da87ab0e623a0a125c165004a1ed41258cc3154e386455283ed179a247430943ed87de1df42ee8aa5154e52a440b89250f563a0c6068af684971ed420c860f19862a9c70c8aa50f560fcc93a85dd0efa208c741881725460abc3a4891d25a2249443d9531179a18cc3c083b701a21084164807707da1b84993807304960bca1f6caa7154a38643be8630875b274ca07435f8f5615920e2c1c5256d05963d58164844b1cac37b41658f6a20f49f0858d02ca106459c889b06be37cc49383e51b862c041128d3686bf38843be85dd03c22ce455f8ac30b1a0e041f6835f1b860cb41d6933b0a4621cc9a58161102221f47938163084239c46c2831d11c61b2c9968d370e421a3cae6489b907a4f842ee8e2103c2059459c858d17aa226c6f994931b8609ec5808d36913738841c083ed06be226c6e1435f8bba27bc3958e71281e036469b831d06bd1dcea8c8772907b00949f087b51d051bde63c818522e22404a8c80e28ab31b2c37b447d887611f20b2c7ab02c9103e2868ddc82cb4f8441e8025083215943da85dd15862afc738816503420854a2041659c42106448485591b864d7c404880d10ba20040b2840f1be505961f681648ab32424a49872b12de503c4648197157e2b0c2c68113121a1a3437e86fb0eda24cc3a38558921b34dc730890d0b0e02040b081c12656150440185b10876224c23d8bfb1cf927e6286959c8acb5614741440f835a1d342c68113081e159493b85b529ba4adc1d24851876e0f2467e483d804a12ac9f0883d0f6a27bc5618abf1b8621449d2890890a338843be85dd03c20f040b5935f278a204c03a892f10a224346bb86b717d527beb30872b18f2503ca4981610a7624244b783b70f6a24367108d371cc207842ee914a918b44f489289ef00ed226e196816b0a452146346944c907b03c474144758bae11d240ac5790a0240223e0d42d02f6027ca6795fb2902053c09d80988f4b140450a45e78bce35a22e0c50b1ce635d473f459fa67234d22b4c1dd03c2328a20fc41f2479012e2838e62804b0094025841a89c71d342ca868f0ad21dcc3838fd925ce3e6c9e943b58142594a067c2bf019d0ae618e914c80971eac271804b004a0ae41da8a7f0f6a58d46e143b58f4a1d346528c89199607840ba857717a233421d5c0732b990ae6012804b09c6167c3da82b907563a840d286890e9a16542eb85290832388406f93ff26324a1c38886671cc223140b092e703aa088403a81472a3a35447388e4b087a22cc45e8d5f1de6204c2588a0487571ed41f88419082e07742f583490b2a175c28c8e211be62af4560877d24ea4aa44118817254605840b981672696230443d83db017a1a8c1988c090b8206ec1da83ab057620f442887c1121a09648e9459f804a012c2cf47a58f6a1e923f6c90f250d170644d85952caa088499145af8e961d1c039459f8f6a332a2ccc0812005158606c85608a9315b45cf44dd8a26382a1afcd371be638841f683b5156107163e5811d24ed057e4c58439292a04ea025c4e3004a012c3da87ab0bae370c71081750e3a079497a854b0a922024406885d10ae49cc1af8df280971eac0af84e3004a17c475081c50d121d340d085950bae2054207878f03020e941d48901067609bc0228049013a012c26e87b51c422ce469b8e611ce2166418e87ed150113762f88d750f962e942d785bd09b916660f085f102c63c9c6c28e710d9635d417987cb05f61704109415f8f6a00946f98e21004a138c5618abf2cb62ce40f083ed0efa175c4fc8d37076a0c7421085990b3e21ec6c280d101b221b40af8e7093f30094271868f15862afc4fc940e95fb1eac3da8e70956307842cf4a818a1e01fca80490b82da547c52345618ac207b2271c0250f562a0448487b51be638843a681e112261c44485940f09c52a063d58909225e29fe3da8e2092df1eac3da8df292131ed45ea43179b0a) (ReplayFast.packedGroup 6 0x1b9c5c3884b0dfa1be43cb89d705ea013c1268a4d1dba109c0a3830712fd2e465268b908f2f08f43cb8b58973f08b43f64797847a0bdc17e87969737006c00980ac972345640a54b8f8e42411a5c5c22d0dd204ec36f86e3084e0c0417a88eb01c62e2c3b84b8d8df21b9c5c38b7916ee29fc425831900ee2dcc11680518dd204ec36f86e3084e10b4180840900a20874071939117171a0c4874b878df21b9c4164b7f860208f25bccd7716ef1be43738238800f04d40034b7393ae08f25b7c04505491e5e0a388868f0b113c3cb470d8e1a09d414091b48e1b45f414691dc8c8f08b4323437b8f0a3f2c7ed870d06f651aa126cbdf049a094439480e296d3476c25b91d896cf42ec13a90b896b30c0421446118c22038a5a9cdd31b3e257c7204b4d8f6a2c125a4c7b515952d1659387a916552d0656787a915952cee532843d09f92c6658c9254966b299427e96671c761ea471f4b19a1923ca48ec4afda14604948644af79a761ed418b4af39bf632a2475c22d13a64a6a37fcd3b09fa2994287947480a3274c028452f8a5e2b0c3d586fe8827104c4754af1a14e0a0483e4ab19f860b2c7ad4aad9a7e109a09ac135025e4292553cfc105960002329c6530c7a1a52552c87d207604b47f64a89809234f2540c4bd2435280e57e8a0292df25bc688896f0f62344a53fcc7715a909a6134933488431ec46664411833a1082043c031010d029e2088fb480cf019c05381c7085929962ce8e2a94bb2d1c3d48b4a905b20b4525c7b51495280e71c87a91c6908e611c87b124e11eb65788af30f5a2bba4bbd1e323b214ac87840079fce04cc003412982523f9c0928fec85eb0bd44bb49efac262cea094c129025e414220fc41d083d01ae05580af0b2a01aa4c8d019059640fa14cc29904fe47724bfc97f2026261e13e902e92ff09fc4bec29523a125be3d987b51a69259649987e300fa253e3d48d2092672dc43d48b72921b1c2c1bd4909a03241048098321108e210c41892c92c0923fe5eb8bd291e34bc4aa344138f66104a475cb1d0f622c6a464c8c9207a0a5492148c985320a5c81748b5a03240fc05d8fec915340bc86292450a6e47c244dc27d2345221e6bd828b04ea404a021c147229d00fe31a80430882561c01f48859d12432243ec1350252432a43dc143085921663c4922290a3431497090c0906f2214220482f80821102323c6471315128e03488cb0156029c2418487034a15cc3a889b2821725d42534063806e54ac2514055816a0154031810a8ff702dc79746418c8228023fbd2df1c920ffc6e9436d882a1b9c1b647e380f61f8a3fac0451f8d1f8e03e8d1c8f9f2b2c03f8bba85ab22a416a82c70f9d16f6a6384d909aa16f48bb479f905e54d23cdc4731c591dce16283e88edf0344a8b475d81ce247c0cf81a316e905f61f6817c8eaf4a9c45c47558b5e1bf21a1c16106851d2e077814c8e632c7c03d8d148db705840b686d5ab4605222b0c16d0ac10ad61e1914a840b081415a43438b1e06941a1932b0ea21c1c1d2469f88121d72166c4052c9e17c416646898eae261a32dd20b0ca30b4c8d1426b8eae09aa319d01f243611cc90c45578c7a155a091d01f02464302309c69f0c1f017c3288261106e1b52305c4ff017e526415245f78bbe14fa2f6c43b09c515bea62814e8ad71b2c54c80ef12fd159603e807f16cd129e4f184a68ab3196c3cd4437a11625920afc43702bd14f6260853c89ff05044be44e38bae2a22251c03714c90fb62c783ec820f1b8436d86e50276187a082c1070209036e28880da88b710cc22d442187f223aa15bc4ab056d106e3a5888687e715ac99743c18a021fda15dc5dd13210ae682183730a750a1e4c59338840b15b43a89004804b1ecc012417f882a081a0b4c4150dce53640bf836c82ab01f4284813e819f061c4a7409d823a2972012c0cf083200bc15d80cf0f6a387c3be85dd03c205a40128e810b1e0554143809d1be215bc1e08cc9116a081493588231cde360c40b82af265a1b2c96882b901a218ca1e0c0cf0f6a138a04ec2870bde0aec06787b502d20094740858f0a4205540908abb156e10640d287552786075411081ab0da61e7c04e87ca850f033c3da8e1f1b820f046f8930f050e105466442bb819e106401780cf0f6a387c3be80251d0205a40c28dc10bba058497a880910da0aec1e0c02b266d0aee06787b51c3e37c42b7933a82fb05f494f428788320f94478828682ab033c59b80251d0205a420c815507e600ba0aac0cf1be2033c0b480251d02387c59b83c1199249d440b892526964b441f7858f036617743be8851261e28140ec882302c2055401c80b7066205dc3fa87fb0ff24b243b787e3083639bc12382bb1d5617dc38f878a883712ac99680e10e22549a1f9c58f0a4217bc3aa8411266e170c0158f9d030a58da1e0cab715764e920bec4a32086111c0be846482d305a4067841a876f1d0c3bf885d10da24c41cb83dd07821e520afc60b0c32057a0b4c7b502d10c6e20a86e702260db20b4d39b019e2f4c27f8cc9032a37c41db83f324ea2064951880110f610840b48b37063622d49a0831d1b0639bc72f8d350dce15620b4c0cf17a637c41db84ff199249d4951887b07e6108406784ff1992106410f86e71c3e033c5e98df107e649d4090881725a2207c1db81dd0bd6)))) (q (q (ReplayFast.packedGroup 6 0x34a43d8827e80a3008414086f900a210d42284465836e246a228c6e7070501464bf845108ca12f4341842700a2001c4a1954d1dee136620681ba80a311444bf846500a22f7a25ec68d203e486c26c84bd084d13665778ae92a9a141c3728aea897b486c09584b786164302232c23d13ae1146341868d12fe09340128d1113ce2b9c686851322de0e0c90d903b044219cc104887c8503114437c8281004225bc213830b154a102c3d6428185021146010896f086b109c2168219052f100c0dd428180421be44b784272436407c18590c102561b9c3d6427f8f4e34da13bd1dd052e4742074c28104fa490a033c7690ed6019a05ac2772321019e9ec806a808703a4140827f2079008637e84650042010c25b91590c7a01248ef8121049a009430082f520fa1be48ed86af097a019c346843513ae02d221ac4d9086a16445cf40b59c4a38d422885071c61019e83e91df23b612f44d482f511fa0b1431e84fd2c3e1a543f991d908da42ec01e853d016a019a300c147226512de17b917d028e0d72232c043050b47144be901281771b9c017404385060084126802504ee010c140827d2486468c92288fd01760bd425b828522b223f492284650f12491a232c97f049a0094391872b2a3a2a647748464896f0bd427e8285896e109a05dc2c502420b740a091f1218a20ec05d404384ee46449058285243a010c213842d028e156617a84b786021be2033d2bb01c1010e90f897f049a0094033885922b223f4391872b1532010c8468a8108cb280c53089d480cf010c27e402191360084232901300923d0c79f91c523be474414b91dd00ce1a3403587690c01019e01091df0c02226c0108465202647448e2829723ba12dc2138f3f1e8618f40248067085a18b437c8487090615cc9c085588c5b02bc0e68854896f477c25b90f107c218063c491e2896f23f4162863d23be13f416e91c113521a74b0f869523b22da4236862d105d1196010897d2389008644d802108ca0a0c25b828104fa01242168f9f1f42490c8ac868d015e01ac11281c90ed20524a8e9105248e14ac91f44b79ef63df41418049085a482c142921d22b21a34057806b044a07243b481492a3a3d42232c02111360a0c23284b7050209f492182f50092019c31e88fd22b20b14001824d004a109c2169097248a3e7c3f990c5024a1024192821d108e073495c885508da121429e923e896f42345f4921f0c7a23f48ac82c5069226a490d961f0d2a12f490c846d0c5a14f444087bf100e23ec35f86010f12488c1f0836b21f6482c90483851d7d1196010828311361194140827d248601240338bdf0c7a293416282dd0006109c21692451f3e47c434e8409043a07340e4865510aa4414b0f846d247e490431684b7105f010441b86be88cb2fa490f8bdf05ba479c34e82c50c7a012421689a92436587c34a921908da18b425b86bf11ea23e496492b91072110486080411f8e072487d4021913625fc126802508ca0a0c4178987050209f4921804922b21a3405780ab0b2a00840329097279e43140928d3a930f0bd4141897f17d23dec7be80490c7a23f434680ab00d6008415f890e905f119444d828312fe261c140827d248601245ef863d149a1a3416e8f4b015e02ac2ca8021105e1fb24c3c97f17d23dec7be804917be18f434682dd1e9602ac0358021121e20be36f831088cb0a0c23284fc8ca73e7c5b7916089fb093401289a90dfa587c27e84d919b1119644d828313521be437e961f0ca62f7c23682c505ba119413e924123e2491491f869d0c5a12dc8b086bf0446072447c9105257220ba232c6fd17be0b74162846d149a01244bf921f243648648f3862d096e1a7435f88f511f24b2495c88390882430402080bf1f8e43ec0bd84650da214ba141c28304fe261a141d01f0506482a44dc89b238a45f414491d0913709dc44d919084ef09dc13a920a84f3221c13c9190810f017c0434beda0fa425c1418fe68b2316342c892ce97d716cc74f4bd98b664f1a2dac5b51ac92e9e8e091f1050640624a7c383177225ba23bc94f1a390a4e149847694cb104c53285130a122e9c3d98e3a94cb2f64713850b1c551eae3d58a648bc708b42f14bd98f663a725b2c6830b2a2d92457c84f21711ede5f6904088ef11dc81c46658f6e399a149c47108e640f2148d0512176433431490b8851f0a3c8da900d0536468a147c293051e0a4481e4293a4860a4c81744fd97b2496c5f590a886bf0d7c27e45e38e9250ac07188af0cca178a314c64d0c5219bca6592628f5716743d58e6097db40644278fec8a73148429c4b3b967610f41af46b18d621e825f5c4b924ad11460178a030d061a342288bd9a7ea12f425b90a2970f27bc5c685131ce21e9c7374b73a3b6404c09590ba849b1be43738b87049a1be45ec884b16e62dde90e920b084e0a1418391c496e71be45bb8bd916e62e1c126921f17161dac42c4bd996e62ddc37c8b87049a487c347921d0c462f625b9c6f916e62e1a5ecd21d0eb609cc5ec84270616054e86081532389048e091908c97d34874142920a97c3482c8e2838524112f6e5b986f88113482c2138765060e02248e24bd9853a2ab25ebc12b21812e9e71e87b51cf52e3672687b11c9d2de65a5807d18792dbe0e681c70ae525fe116823104791e5e5b780f4849b2ddc37c8b8d16f2) (ReplayFast.packedGroup 6 0xd743618007009245647e38065000602ac21684832b363c8c2928b6f0e062432003c0070641013e00480f705d6013ca228310817f002407b802f023e278c05f86fb04e61e34321822d05460a6c16d86970d8601dc1b482c9238247fc307901886d342ac83e90850c263f9a05fc0f7045a00bc004864313c60c4408f804f05d602fc37d829b0d8203ea16dc2db23890bd614d86fa823f002407b802f0c8628cc4b79621045a0c4408f82f50d864d0c3ce8785004a00ac12493350d960b1409085ef02220da40a286fb0cf6195c056914f064a194c421827d259247848e087fb20f90da64b7894900121e140128cd9045a588432193430f3a1e044b78a332b364b4c5f6828323b612e48ec42f581ee00244b78a330c8601dc128804905e9047e11680090c865884103896f1466104c1ae86cb0d864d0c3ce85c30f021e140128cd901b24234578959b214a047c532435d9466190c03b825106320124190d01f211a04c490d42f7a11a14f483e42f585062e9c5f682c92389047e27b8e9b08ce51b207bc0f7141a047a107c2f504a9047e07b820f04aa047c481842c85eb03bc46242f18a023792107c11f04aa03dc004802f0622050c0a0820f0df6002446289e30d860a6c3c2802514da1ec453942dd9c56140471d42dba3ce4884309901e85af102c187429ba686195208fc25501ee0024188811f0d96182a08fc0f704aa0c4405f879680033c947bd82c7000103de07b811f061e102414b424f8c7e4daa08fc25504f2047c0a3835d2249047e07b825504f20a04188830f0812159c05f8f4b023e121c241958129e102d605a91c481ef03dc4f186fb070625bcb1689e50f6a27b207bc30f062209e407b95630282093a0c8d21b0322476a140c70d238a542490e40f781ee0bbc13c831100121b2ca77427984f2221c8e240f786220c3c03b948d050202fc0328f4b008a03dcac086fb023e1a3420a802e850309e44d3917c84c348848f390c12436139cb05425d9a3210b2126d53d043908f633095388173232490e920b0536407a004c0090df202e40efc307084d02e605c86fc818b243ca9e40b980121be405c829f05fa08f205cc6f9001202e417e82f481731be437386f900120bf411e8a4d05b62f7c162804f018a002437c83090cbe0934012822f0dbe262c37485250c32077c09080ef005e0e0c501868d11d6243c50087ab1e9a02e403488cb148a54ec0d28a18817302e4040829505e1077e2928a4d05b6013c1268025001208bc69d84a3025f2a9421a901e825318f414f82510022014c9e985f882470bec21c822f05f2081a062c683005d02e680f883b1169019e03380de810b00448324063882658b457b4021840e00ba004c6fd00121a3c010400980c6477c8e2824d004a00841398451010a0bd417b907d05ae00248ee862323a21fcc3b290bb2602211c422825b11a219d4337846d024654b2004d1df238a41f416b82f71e7a3d04126802504e60a8c80991d1025e0ca442388450fae137c004936923b5002601880e10012077c05c85dd0f0e020c2d581b7102607c2042c451018a021437e40c580c6404c22891df238a008413982a5085a109c06281430df242ec29b8301238103162288021084e018c8ef91c504e603148e0853721760c2c37c41238956130496991d881eb04a4091406380c613642ac842680c7008407a95970042018c34782a681eb0084766806380c61bf426c808580420a8c5ed406380420aac07a84d9049a0084140804f085a021409080ef01ce050c37c80630d5e0b0a031d55f00ee1a44343802504e613f402f825d243e018c229897f13161c943c4920084bb01dc27e805f06920c9c4548847106221a412e8381070a1784974836924021d841eb8789036e444a031d21f243648643198062810b0a0404280c581860b74a4c408589b20084140842701ea12ac1398085058a1be4062921f23ce12dc34e964d1b0e23d4a9640c586162a943004085804210b4213804f12fe1a1c34880772abe526430584fd004e0314204821d03660c440428453099e14fc43f87250d560fca042c4d50b660214552937313dd021690f921b2432021486040f58dfa13641268025004209cc343869102f20a04786842d084e0fac07a81210436050c10c86f90b2222a41938847108620c4434881d259222d402f826104ba17d42fe838d0642090423283b107662f0c5de8b5d17a618b62bf898088cb177427886cf0dd21192278cdc1077a2e4a232c7b109e2119464345e1a18648dc29b91ee86433c34027897f04e601dcaaf897501f62a9c55883490bc24804190898a8bc300943b0871f07ae14a43c4816d2a6a444a190c7050e4a178493240f580420a04786804f0d2205e426c824d004a09cc07c80f5058a02fc31683208cab3e1c3ce462d8b2221f4300d5f513dd16467a68633171914f69728fe72a8e42aa26cc4d90df913f64c8901e8643407c81f90190642211c421884510624b2446888b51d5602fc00480f504c212aca9644d980421a3c228c0bb0df110d65eb921a85030a9401040518ae254f2010c6fd00a2008437c8451050210d447e9159084e3b74180814705e910d617b823d028e2d62140c0510502008437c84510d1a02bc213859517162dfa140c435004225bc1408426897b01247d14435804209fa028c0510df90a0620384d884ff)) (q (ReplayFast.packedGroup 6 0x1bc4153802680ab0d7c3d58b3b056e486485191d924aa2bf402a40cb8b1a1c843b640c5804a29b2043c2c723ed00ce0439050804f008c00486f105020e0a011c0232bea009a018c40b0629009e0188009004e0b7c32180230d5208c40198fd70872004c12880b30df5009e01180310012009c06480330d923f5a013c027001200c401182310d5210e415380b38c6e0a6a013c009004e1b240118031006610e411886a926861e7417286cb0f02170c6b080b512de0a0413c81352b3654640c8960f09722e3466c8d6f0a0e1992019c0332c420bfc5dc403384620bfca794027801200c401186a904623f5c01380c3019202cc01980b512dd00ce01380330bde0a0413c8637268605343ce8781266a566c32b8b6f173502ce21c8077001200c401182310fbe02cc05ad62d0df502ce4b78413063204d404bd0c1024e486a041c1250105021e846812d2149020e14091c5232218a490e402380461bea035c04d20a1013e01380c52c21008e01880230012586c16f86a90fbe014c02780f713dd013e16f86370d1e02ca011c06b0832013c018800900460b1417286cb2a32021c139868f0d221fcc0418097024200ec1928847104a20c405a823b22fa46e474490b8816b47644429258807746440db90c1243200ec11d87e12bb1025e4f78097015304cc09290ca812f06dc5c3921a810f01ac043913b006208c400486a913c618dc027806b00460b1417286cb2a32021c05486790c3e243c090841900621fcc2168427171e020c10c83eb0292025c49982d7109502a6090803104fe04d404bc1912c1e12e401e84190fe602d4192884509be57645b34087809e002401186cb2a3200c417282c500d610643f98083010e553442580d90117349c3d48d22810f0644b0784b9016a04cc5a24083a11a42ac83e813525da4142011c00913c601ac027863700621aa4118807701061a3c33e86910fe610b4213808b0c3e1f7c1618403151a006c0098023019a032c253846b010e027c10c86cd036202a42b987090e061c2c2ef84cd14620de467081490316025c47740a980ee2a342cb85df09ae1724299853503ce0cfc5188d1b11de02a432d84f10ec23712054d07d212e0e14849408780121aa421382c301960334009801b00ee1f7c5468403046218dc30f808b085a02a40e681c9038e2dbc3848703205a177c26689ef0472052406b8086812f021c6bc8f5112ee0e143284083801201ac01880970fbe3f5c064814d043601ac04b800900621f7c0278fd70192053410c80cd0046004c00d823113c6020c03b8131151a1aa45cd868d0906121c242959b07ee09fcb07814903160a142b9870314623d444bb852b04fa4412142d3810361025e0048077009e00c435482d9012e1a34b0e82c2812f09fc4f7823901ae04d2041c0090c6e4ac4018406b805e013c00480310d5208c433c808b01061eec0c8806b012e0b9436595191406583c25c8134812f00243dd86a9046218dc4f1890f0cf2022c346868f0d9a1f7c13b8097011e165414280230192129c0a6846b16dd0a1611893512b2a0b3a13bcb9b1fad01ae34687ab0c6e278c487868f00d6011413b86cb1406143c28683171a7509de4f18077105a2a840314135a11a41f413a907682633c947bd82d31d75017e22686c4809f09e402f800900621a3c041804f05ca014caa6814b0fe600c2027c03100be09e400486a9009e1f7c07bc14b01920b0a027c03100121a3c027954c81071a3c1c1405f854a017a029c0530106486c09a903a810704c4099901e80bf09e413f4053a11a04d47f3404f8d521f7c16180c901e900c637d80f70012013c018915911fa0a8c0248643045a1b0c4f187ed0ace54ea027c03101ee08b4142800901ee020c0188ecd1466106414c81212276017c1628053009e010c8e291e72442407c630908c80a703dc04180311d9a002414c913b1466278c116812100be16bc0a8821905b63f3c029867900e60b1420c8277171e24cc425814902da43c488a8ff711e243ea16dcecd084e0fac13b90491266212c0a482d7ab8a553a02fcecd14661064321807704a2014c13b893300be287214cc00901ee00c47668a33000e09dcaa6408381ee00c41168083050b278cb1685e2810703dc0418049006208b4004852f0622019437d868f0d1a19e447e9159015a01cc2d7872327210a0e0248643045a0944a9d85af0ee9089e3478896810700c407b808300860aac1c18799004a279c2f140838062002407b8643045a1a3c33c89e3137609dc1c140438086020c8e241b7a43212e490d4111855628ca027c083009e0bda041c0430105043e1649018817f3df47bd877681070a64809403180620b5c05f403180621bea027c3291212211c418808323c2089c92f4031817e013c188800901ee21ec7458030810f415c851852b215900c64f18121083209dc13f86910062017c03b890906521b2c42392d310621f5c503808323c24964043847324b9020e3f38a0e80bf0c9c4238831140e0b2450d403184ee0c44090822d238a479c910901f211a482c02f80b70062345c62c810f022220d416287d9010e020c31981b725f64b3c9b090fa84ef0a0c142404f809e1bea08fc125059242fa027c11f009e03dc151800713dd047e08f827f05b603a6074827685b72fa48e2411f801203dc188804f017e08b44f1827f13de) (q (ReplayFast.packedGroup 6 0xe0c36186c90cb201cc0a58b8f2a322cec07b923f051246c452291590b2a1fb2026c043000e109c37d89c50295011e92a828d2361010e00980070012197c27c86f1029601a413886e705fa09541419381005d008e0128a4a8027008c00384af00461bec021802309f2001c1178009053e18dc3478691002601349588046809b1a3c31b86c1053600ba023c077001227cc31b80070cb208bc01786cd040e4cd43ce86a71d361e140128cd9006b0b7428685031c4d004e004814f000e0a7c026804300ee008c13981210832086410d87df13e6004c25584d1009e011c91091912182407c31980350c6a139c28a4047864e0174423803708e64ae43eb8441008e017a009c007053e002403b87df13e61a4434786370cb203440bc86cd12ea28b430a86a709f6013c23587d5000226b421383eb083209cc003800904ca102c0d883470eb208e433180130a5201543b0806b24460ddca73406b864e211c95c87d700ba00dc23980470886017e31a90b880bb4064163900c80ab177447f856903e6202495193c1199232ec2868cb4809f46c40439218809b008c00384af0295010e0118007095e002436186c9004613e4003822f02960bac156829b0d1e00bc36582c504e6048421382f902960bac12e869102f2010c191885104c2017480f4043908e210c41292c9007e08ec92c90c9109e47da01fd1b9115e461a01ec7db0076217c48981e1190100ee5cb87a91725008e37380090de2001c32f86a50d9e13e411786e905fa0c1c21380bb075a093c48787752a7a4c642c68023055a09540a3820b041e280c02f8b3480470a749e6814a800f008c3738006804f03144cd40138b2e3a4a005cbb3077a374a003c02300121bc40058419000e0b14365801304e6009c3ad8ecd054e0bac16f803f024200ec115806b165a010c1948b19108e210c422825b09be00f486690cb08e219d201fc0090de2109c1858009084e282c21684f90b5e1024126403b885a051415540278046002c013801304e6002400386cb058a002c20c80230de200fc01989ef00d6052c0518b2d00760b7c02183291632211c421884504b6137c01e90cd2176432c326862708e219c201ec03d2bb212e48fc964d23b5010e860921d23ce48643138088807700ec1948b19108e209411d917d236a013485c4033806602a404b403f8026002400380230de20bac15340138046004c00580278616109a009c009000e1b2401186f109f2009c17582df007e094c00980150092024402180f52a9900fe0048027004600fc37880e30e46191a01fc0090046002c378827f01d22dda013c009000e0b1400580230de20a0413f875b004e0bbc01f954d27020c042148219037500fe1408291010600ca013c02300121bc4140800700160b949c0830d081206ea003c00b0832002401186f100ee001c01f864300923e941288273085a109c027805502420514180806b0692009c8e290c1243a479c905864d254a1d94419815310d618941e9922306d62f82013c0270592470402690be80d7423483e806b214d0156011800b084e0c2c0058023084e0c04004802309f2013c01f8643000e01241288fa5045a01dc352805513de1b8c1d640558066047c04b404f8016008c213830b0012008c352803f0c86002c0038427143e10b411686f109f21024027890f0499013e0058009004600fc3218007009209447d28427081213e435286cd09a6132c50f842d045a1bc44f786e927021b8c318852501e6021410e80c1014a07340e3926108d60dec3848fbd017d00fe0118077007e52344eb800a807f00fc00480230de20a9a01fc00900461a943788007050200fc363807704fe013c0a387df13e1013e0229511009e03ca01fc6cd054e18fc071827e800f002401186f10556001a013d1fb0592429a003c00900461a9401386430de2002c0888007045a010ca7c825104fe553421383450032243c0a5815104120b6a013c00900461bc402180770552009ca4680530606052caa640278046002437882a9008601dc01384d1091a015400484d10956008c37882a90086002c01f954d029e086401180090de2002c3ef82a900860a5c186403f954a2dcc8c8921d0c6600fc90c40558606543c4f9829308ed009e00480230d4a1b3437882a90086093c13f400b801603fc00480230de20c2c374813b00aa1b24365802f140603f403a8065004e08b402482eb0506262c2d780cb28721dd498c80e312220d7c2af87ab25fa420c0668815074a044c1f88af281fb002401186f100860aac1c1405580461ba409d86e300160c0c00486a500aa03f4116864300923e9412883ad017503f627f825480ab008c374813b0dc6002c18580090de21a940218055045a190c4c58125121e032c1c1835f075a50e49e692fb2b5e001c24687ab0c6603f4089821f02a103f669d8b4d1692107407e41258176008a07bc1b72119033692790a10972493202ac00900461bc402182a90705002e00480230de21a9427c8027045a190c00582eb0d9600bc501890f1316032c7fc93190f56015459d90c8801700bc00480270c8608b401184f90d4a1b8c00580491f4a0eb4128400b80460024378802f004e08b435284f90c86243c4c580cb06be1b8c36684ab00860e0c1d69439279a4becad780f5029634ec5a08b4d02e243c48888ff700164432013c0090046) (ReplayFast.packedGroup 6 0x301c6208939189100461b283a480130d944824007a61e378a001c5d915150006008800700020084036822f05f60c14001800904aa3b1c0a08ed70fea3d2c2c9801b005e4e6c4ff8571244d006e0a087f5045e3b5c0228ec70036069403393fe803705043fa89c12a71002600380010042004400183050012006c9cd823d13fd006e32188df0d8601247e7806d045e00bc297953b0fd9004601e800700020084184822f00120bec18280111466011c053802f129e14bc147868d0f5600cc01a8077003601fc03140358012000401e800705f60c1400880211466011c18480a7129e00cc017828f0d1a1eac3a6852f04de08bc365807314061904319802f083e2e3c37f4033805e0a3c34687ab0286045c93e820f1406190431991b7006a1714040903a8023001c000830505f600f41848255008e029c017874d002200cc98d90490f564b3c3198053083e34ea019c011008e00f4003800100420c2405382fb04aa09bc017874d0a5e0c14117800929f22bec36186cb00e600f4501852f000e00bc117800900862e3c01986fe8023011c01e80070002008418480a705f60954137802f0e9a0c144a78117009a4c6c82480b90f564b3c319841f002201dc01f80810b8a16540944011807a14bc003822f00220022026c001022e011c01e800700420c2405382fb04aa09bc017874d0a5e0c14117800929f22bec008c6c30d9601cc01e8a030a5e001c017822f0012010c5c78011006600d492940478002001c182803d00420c2403685f90172253a008c011140500fe026901e804300040038309095e00040038309060a00f401f822f0012011c156863713c60082023c007045e0024321802f2c42081a01fd5ab0002001c184829f0df500f6003800100070c1421340018002000c01e80bb0df500f60038003084e0c1c37d40058aba18ba000c0030002001c002803d00d2011c9f7803e808f01a49ff8595181209c201fc009000e00f403480050002000c01f843905060954354822f015e010e1278b62807f01a417e87c327fe4fbc5448254807b000c37d8001000e0c1c373812f084e2bda019ca031ff203dc20e80cc800b000c0008007000a1bec071829d04ce08bc17e84f90aa20954a1c93190889004659d87aa800b000c37d800500021b9c0978af6800b000c55686fa8007000400380090de2000c0028413025e232c053802e800b00243788439007a18dc0038659000208bc346800500d202bc465822701be012402282550d520be430f870710510016004812f000e08bc37884392c5a000c0008af6800700243788637000e0004001800513de00cc09787df138a0c4a002c12308160c4a001c41900121bc421c803d000e0004117962d270217e4465805b025e55340018a33007e0212001c03d000e00249c085f9002218dc00182510009000e01e8007045e0024378843900024e042fc80710022003432c80730a4a000c002c00504a9000e00486c30de210e416f8fcf0626000c2048b6518c500f60008007054200f4347812f082500f600382a10002109c205868f025e27ba00dc05d203d004e5918eb11651000601e86fb007a13e40218013000e08bc00486590c6e00049cd93350bf21e74008801b0e9e01cc5d280fa800300040178009007a010c02384030fbe0c4a023c4190026000413f80090c6e001c32c8695007a010c5198121001a17e4465801d00b6053c01f8077145a1344245858b039605243ef8ef1135a1ccc0274001807a13e4003822f016a00f437d803d09f2002400980431466001c117868d008e0e0c02a826d00be1f7c02281472a760c4c056839d25ce037c64c806b00f201dc3ea8001073e556408540798f561b2c0728a03123e2cea035d23f24320a248d8405f8d42053c136868d0f561964117882d004a017c03b806b0d521b0435389f314063e7401a406b8e9a1a3431b84f90c3e1b34292849f01ce03b45ba846b035e0cf45b28cd7043d017e09086cb01d60b949ef803f0c6601e481782892019015627c812114660e0c46586a10cb209c4038805b001a18dc117882d004a00fc51686c1174a243c29285390ae62d94a85876b0b8a0dfc68d8da316a5011e00393811196001c32c8013270209c4038805b001a44ec20c80090c6e00f427c804314660484117814f008e00fc03b8a2d0d8213445d2890f0a4a1f7c3ea85390ae626b40a4950b0ed6013e7a8829500b900fe16282e504c20c9442192c90f6e0a2c01f404784324e0400981ba807b00243788013008628cc00386e7060e00f405d804704fd00f600386e700121bc432f86a509f2004c0218a33045e013c1c1828f00d201140a387c32a763cc43a693ff02b61db430f871113a61c1c390835f031a530401e404f83be001a023c429028e0a3a021c0430872004c003822f0012011c9cd804f00aa081c17c825504a201240a540558c0a190c138825500363f5a027c043000e00243648439045e011c36193430f3a4cd432c86fa809b043c7f3404780861bec0238077009a010c21c8013000e08bc00486590c6e052c0a6806911fa232c12a8131151a1aa42ff802f0d9a1a3424f846b16de09da023c04d008610e40098007045e0024365802f0706280c2d793190f56013ca9e80b90eea2914596858d1676011c90c404f8012013401780430872001c11785af26321eac3658a030026))))) (q (q (q (ReplayFast.packedGroup 6 0xc3ca01953911ae1a1c44f94ab0d8e006a026c7b10026011c5f184990026267402680fd189901362ea87150a32004c56a804717c61034612877d0b1201343c5892d1252201445d88c30a5a10ec9cd89ff183615742b68197077a24dc1fa934100ea199c2478c38809b004c56a804717c610344ce86b70d7a30fc088804d188e30e4284807d273627fca558c1b0e76199c7ff40eb8f623092023c013008e020e39a8b46808f004c09180eb032a17ac00981e30efa1b440238c530b06173c9cd840b13fe03f407d8c1d0e76052462483f90b764f9a023c7b11332266c2c486d10efa078c0ca85eb2736102c4ff80fd01f6081c60d873b0292311c31083bd07f2208c9f3934d0a321c542ea930505660ac440b8331010605bc33b89831182116c22f80468247309408fc7b1184d03ae0fc821d2cdd004e1f1801300ed01a644a87dc802701a400980eb023e1ec424c8b5c823f03ac20586d101fa03ec27a81dd0f622f24249811f178503ae5e980eb09322d6a075c6d117524e6c07e8b9d01d60522087c37106de0d8c4ae40f78bbe03da034c01300d21ec436885830bca1774090831b27364dcc20589ff01fa15a491987790e76052428c891314121c6c02e8809101a4b4445f8879116e235c2719403006e11bc25684e10a2903f6373840b0966001207dc117297101a608780fb1c3e293c06e86d100d20524002c6e726e6102c4ff82070b66001207dc10f0026078407d80fd1012533207ed2a306364e6c66493e71be103ee087877d0d7a037425586d10bba0f8c1238813125e1e2c38887610ebe59bc21180fb1312081c30380fd15ea18dc321921123e60b1c4ad410f8026043c08f8e6e821f043c08f8e0c821f043c08fc40b158e1b9c259410f83c24d540a4966f1522162436885dd0846086465c810f0ec253640b0917e821f549c9cd8dde81fb181c84e924915ea155a07bc4490e5a4bfc2a180f586ca3f32009c3e300ee03dc2ed80dd002603d45d58bd3159a2a3c0f0877d0bca144435e85450afe53345c28bbd1012043c5e440f580260f8c07b84ab01f21ec407e8ba8802703dc07a85db0956047c59b895712b22c542c181e1048e124c9688b2f11ae500c6ae8012823f037408f85112b92235c968889f1e4e169c508411f9c3e091c404880f2546228c49c8e7b0dca55f46f893e72c02332207ac0f701ba0f8c25580f90d7a01a40a480fd0f620f8c07c80f520da047c36686a90489047e396863720de1d7c83540f5949e294407a40fd8d7a03742ed84ab048e1df4409892f0f161d843af906301f7108c84e909b0de218dc3d087830d9903de1f1807701ee03ec56587b1159903ee07b80d701f603f45d58bd303c21744a4792d111ae05645de82b92af203c45e4850b1d5903f63d8966f12d625b45d480d7084628140268111040e20345dd8bc70d8e22449ba86eb16e103ee5e087b1178503de07b80fb01fa1ec458a840b03c225644ab85830ba204441038b2f1ab2047c59140fd966e2c4c0f0895312aa4d540a4840b0bbe0f8c2f782070d8e03f208fc5070be6235c96893db09de05840a485df296d03f639684490b7a150a07dcb290f622c9a07bc0d701ee174407d80fd0f62047c0918e0902b2235c96881f3216215a2091c4e90a262a1c563411f8ba2035c15c957901e205b40f692d111ae500c2858a9f158d03f606b8423043a044409d804d0f62047c289815909d2238470a87f101fa59ca08fce5515a23822088c6e506b61ce2026c2b91ab20134103410f817e125477f40fb81ee1ec47078a97152a13a428585131cce357472740f781ee03ec55b8ac681f703ec06b806902920ae4087811114a2293c43385df2a4a1cb42248e1325fe22aca598ca08223035c03481490572043c5028809101a4a8c40094a708560fac203840d12f63242087c0d7150a2a0c70381e1140a202495188670bbe549439684491ca64bfc7dc94b3196503ee211821d01f6387c55d8ab703c2081c6ac8e5f00fa042c0cb805d02d20522085d39b1be103ee10e842301ae17740348149057203ec0858a51149e05a2085c163101a2004a5386e70da21be4abe87a30d8e1b0451a934281fb03fc1b640fb950a2a0c0b440f781ae0f8c2ee80f91cde383403481e10efa058c0a48809101a4a8c40080f71d4e3aa443c849501f62e34a5395211bbd03ee77f8e651f7242c465c40f795262a4407ac169043903ce9878dda81db2c549878b0e81d71c54a9340e9a5ae06f2073c2b327a103965a5895f1dde029c60f40cd8f7a22ca062d04d057503060ee8756817f1df40f088788173058c8269266816b20041dc92da81530ffcae240a796962de403d946317e9029603d83c322c9028e35e8744812f10f40b684e3251a53da048c497098502260ee866c810f265c4d940838bd6067439f92a127cd01e61f38741259e15aa038c19500fa3bba035c1dd032a0172034c16d03da203445b93568007175400140678efe0f72031c19700b9017e2be816d22a607b202ec57d141205b48a9405b81ae214a02ac0990add014e52f80251325013e0d983cb07723752026c60d0c361cbc55540498afa05b48a993da808f10c4296403d807a0b846eb403d847e00f201fc19503ba175c0b692eb267d00f61998c8c806b05b42ee81e1225a4f140cb807d1b9d00ce39f93ec80430cec1d2401b95ae) (ReplayFast.packedGroup 6 0xe640b08a7514e6092417480a102423c9c0ac82211c6e38b40e78b7d02fa5122050c5cf03c207cc068839902c229d45398b1d01c218b471685a90142067cacf40e1836a360471b40b18016011c058874f036a1b9c53a8a7301621d4c11b40bd8016380201ac77d17a21e2a009c03523da004a05ac3f91045017605a8818809f3a940b68110806b4e6c01a403f810201aa01ac03f1bfe00fc6e98bb300ba34441dc804f0e92412c98c8e41017a2c6c01a8c30817b344471580811ba60ee40cb80699c563904618807902da300c71a403f809e1d2401f8b9920964c645d88baf27c22d5c5a181dd033a15dc2e785e507ce2e8c162877d27ce0fe441188170732155496880eb02e6141c286851303e602f4351806901c100fe027874900ba173c825931927c200fc60b8bef17ba30ac1dc89f928ee30b403c8ad2807f4f840788d03192e371c6fe83b9007d03c69f08749037603c44ff8dd1111e3232078c5cf032e0ee4896810701e1044629187110656308a083c9f91c51013e02e800b14e62ed453a8dd51a26065c0278c331c0244b41ac8169176a391c6198e01009e37540cb8583195e087c9f3881710324b444008a0521b20704068952f163903a607480f080bb4e6c088805d0026412c0a4812301c61c441b88115020e271c4cd885f12d5041e0098123020e038a091c68f00250176088800b1c8e01740718711209639046ff8bb31d4a30c202ec1110016391c8258e41176629c4536868b0ce60fac02e8cad2b8a30c202ec1110016391c6ff86931c56412c7208dd31766017461841118222004c08cc68f281e282c083c7230e52041c37d41158e921dd42af94af081a171c5dc83370425044608a8111209637f45d18dc7032e1a3ca07871106e2172c61082ad02da01d49bf411587ce04443a48241022a25a44b3868f281e54c4153872904d10456120904b0e92503c38887230e520454752898d131e1a3ca988269054d0456533810714190446005804714e62ed453a8dd5036a1e140cb82411c021df408a8359022232bc9f383f91046205c15792d1140a1bb406882f30d861b9c17a4115809203a403a880d25a20ab445b88d70d22138c3cd947c8223002c53a8a7302d103ee6128ba910be328202ec3e703c205b40cb805d08ea03ec03a807d1c6a38ec58d8115069503ee0f0877d02da14642c38197225a4f6c404886d268a0e1c1c583da81d3078427740bb86060bca05bc6cb109100e6219851b017d002e3ad800b0f661d6c00187b1082a00e430b8b1b0da638ec6ff877d186207842ee8a7114da02dc720851901d2202440685e7112238d410380bb01f635644a793751c5503a63ad80030f62011c0da8c311bfe078420a80390c2e2c6c2ee8a7114da07cc79380d11c6a081c05d93b10d962df431d8bd8816f1d6c00187b114e229b40b440b3a67e4b5c2774039800637fc61881e100162ecc5388a6d26aa05a4720403381d24f6a005c04700061ecc03b87b12c424e6c3738a6f14d629b46568dff1ba630c4088800b036617740ce83f90efa1b9c9cd834910464f9c157881710324b449a5892510c228149ed81d901a200e405b832f006604640dd824105e63eec36180b282331cfc1dd8259072d00ce3e487c5107e1fe475581770e2a1e2a005c77d1862374c6568bb30016087c01987fd101224dc50280752ad904466188cad03ba4e6c6e98dff0dce104c9f3881725a23c9c6c08e3482174e8c2e18f9c81f74ec40bf86e72b1103ae28c85d51181036e18989f7061d00ce1fc81e32546217443695e72a0600ca063cf9d1c75020e35e85d90f15011e16283e700070f8c001807680631c4438a80828007004c0018031133e268462980c717ca276461389a1133e2b5c9cd86e726e6102c4ff8005183a170c2b6814907f212ec27b8c488063000c0098031008e276458a40479c3e294c52a80c7194615a42ee948f10124b4495188d702b238249cd8dcb033a51846ae8e148063000c009803113b2011a04ac59321de028404a81d116e9011e0f085dd10364e6c0238ae113962734a4792d111ae056465a840b040e00146ac814901b632ea023d66f0efa108c023895712b22c3c10393e707f2549c40b882325a2281446982c90d8e1e24912404783c21774a47801b25a228e451d88d7040e00140ac81491bb6036c6ac8de080632aec55b80c7199200c44ec8b368063006c0854003802600c407587b113b2266c4ce80c717c61df49cd8ad5183651cc491966f000a011c0a48c3f00061c543e94047933a266c2118207022235646238203187100c600980470062206c19a403180262764009881b0f6200c2041c5f7029100c6009939b008e0f8c56f966f138e27243be81e10bba108c0b182071026181c49786e713fe00142ae857102921bbc2bd8cd10f16058435b81d52956232c018830e808f004c02389d927361ec40ee8b131b920aec0ce8809254650140fd946107d603fc3738b7b1c25011e3d8801313b2004c1f1939b2cde011c0a4804da6e603f42d98ed8808f108c3be81dd0bba15ec38a8cd12a4e05845868a35146e0aec10388130c0e24bc37389ff0f1615742b886b703aa52ac47e8639119600c47b1401ba9360aea009c3e300ee004c0418047002601345f2849918a60f8c56b89a1133e103410386050b9e4e6c373836d2c02046462486b10a16)) (q (ReplayFast.packedGroup 6 0x4cc09a8130825f2f9c05a8c1e82531df40f08129025e04c65888b0b104504b62ca821704360b140988075038e04b45f38ad9183e0c641fc86031f023e0c04284ff244e0c32096c5cf03c204cc09681358036058c06b8319101e3ab43f7850b0a2604dc6f48f951bb904ce0f08ae302c6035c18c880f1d5a1fbc2858513026e33047ca8cb682630b140988be715b2307c18c83f90c06471c04282708263173c0f08129025a04be00d80d71d5a144c3228ddc825b07845888b0b27ce20f4301412983c22b8c06b8ead0a26191465b412786e20dbc071937111fa2402009c7a90096000c4fe80131706019421080c38f6208e44f7801b1be901961628119024a1a3c34688fd2c3a070c1628b211fae2452022c59b25e604940328181044d004e02587c1009627f402280ab08560fac1a287a9058a1df42e780030f6208e46668df527ce06744118817055e4b440098a0504a2190cb4040ab88560d14162859518de0464092808f0d062714061823113b602ac69640c3858a23f4590895109fe1bc418840ab85821fb2022c1db00950086b27808501f201140e184ff0156030c6ac831313161d440104125aa7a038c1b98d6682331654a0e89eb039d04560d2817b067257b207ac363053a0e82053c1a5283a00440e7405d84363cec07a942c80970b1402583e680b31be437d86791749012e05387a900061ec4094805900ba08e46668df503c24f9c1fc801b102e0d3cae289ef25a20524a668e732ab20ae40258e7e80bb016400187a9014e04a42c1877d0b9e01744d18be7183e4f9c40b8819124a20040928c1f17ba503c07181bb0d1a0ee496d8c3c80bb016400187a9014e04a42e780170232503c07181bb0d1a017410e8b11015e2c941dc859880bb038c34681e10b060b142e78127025a065402e80dd299a124c6b1880908464a8c08893e71bd101766f18e5100ba0452096ccbd196e27e464a412783c2160c2e795590db64f6c40492d12546235ca018127032a4f9c66a80811bb9049e65b85071981016600187a9014e04a42c187b1058a0e04201896108560874088813b00b208e46668e7f03c2124c739812d01d2049c15c80f706ce1c9448283a1131609bc458412d8b9e179440492d12546235c45c94030a0e139473180bf057214640a44127800639cc1c089610b9e28149ed80e901a2058415c85df265a398c2a18fcd0876112c19c95a722e9016609d840300060e044b0877d0b9e524c98d814900b22f9c6258c3d0122141c621812728050166a4981490e9a100c21581e1002e13bc9b880e31016202440680110d060cac19c8363067621b445b83df1316138c15783130876050c04c814500b104a63d887a90006029c1628b4b11fe2d7c0f0812917424f9ca9383f90036067440b8711159e4b4407194cd0d1a2f145df95590afe2ccc5e5412980062d7c3d888ff12e625c43be85cf080627f4a49931b043a05245df81110aee2f2c0488507178a17cc093c8d7124a048c092c7110e461ca43c5898b282d048e20180e3101619e4341833b13162e9437c4115997a4f9c6f140a7858a0f9c0fc87a90006102410087b10246160c08a80a7047213a454785c0814f1ea40fc84090402000c09181150efa173c05381191346269460f81250e221c8c394898b024e30f498c868d0aa1049e2e788f30a26235ca2c892517ea1e2c34786f2824b503c0718bf50d1a51642898c3c8233058c2748017101a144ca0780e310021a346ee90d91a41029e0018409040206b4b18874d2636524c3c7964f06ce0cec1d48771015e05240af80e304de156c33386830c3e0464a0184e911b2029c61e8bf51122200418c84812055046628585131e26395a08ac5830b9e000c56c89ef03c2005ca0780e32a9a1a345928081022a2c440cb89f919aa1b6c5954115800627bc56c8017281e5534071868d164a0204333937103c210643be85cf0bca0e0408c81152c62524c4398809101a4b4419581491122235c0ec83df0a3235b4843840105620acc05f88750939048e3d882010b9e25c45a5897311fe2d040b192d111ae23cc5c48bbe82331ec42e7800311ba204408a816311e6315c98d8c3c822b000c56c89ef03c25334a4980e882231ba42d68f9c82170cbc0ab41078436459c9a9837326e103c60ce851903c615e422c88991fbe206427595e681c3100c1d240bd984a00946ff40b182c23904b308e3481430c647f940538846037c1b38828808f0f8c70140178e221cac752814880172dd40a64003802e000c00580251849002e00580170006009420c899b133a0f9c48e8b47008e2f8c08c83ef17e20f24966831d15aa56c43738d81021619fc8258c3f188e30e40488c4c808f4f8400540198e5251e200bc7b50005002e0018025089d000e00591ed0005004e0f081fd107a2c82005c0130016005c7238a6d14e2247200bd39b008e004cae385950e924c649c883730142005c12f86d1123a014c5204017802e006448e405380261d249c8837301424c6411286d100f2042c48e805314c626e4533809114b502863a493192b8e16540d089e903a6075448e8215003e005c05540478026002c0238dd5017a30cc3be80b1195e06749f383f9102e4a8c41192d12696249446a81d9065630cc65785cf03c207cc06882af073205843be81b50dce1e440da8c33195e173c0f081f301a2) (q (ReplayFast.packedGroup 6 0x2bc20480370292163482484370e8e00e4030819700f22bbc68e896501ae161c7f4803519a901e61dc9031241a0a2c8d24061961a376467e807d00f100e61fd8793161a28d46ec8cfd00fa262c18c9028806f07842ee877b0bd214649fb8a0902da3a94404880d0e261c6c4368931007222dc27180930e86065c1fd88bf0092042c11480670f2a193c03080370562039a049c16d0a5202bc5868dd919fa035c03e83191fca1e7c7f9407986324082031c5dd0ef62ea45658b9d03c20fec0b187431012204c4368931125e019c3ca8409055e1b3c189830f00da017c38883710f161adc410405fa81e17e40714011807e0044023c21d13f90046009803f2926052498d874d07c601dc0d684052c620044195836706c6503c07180af008e05b402f8e071a0e2c4c2b280a080bf05b428c85dd0ef617a40f08ea527b6148c38d8809101a1e4c43680bf116e0f7c27182af05aa1bc488c8ffd095a1f8c28b4047a63606b4202963106ce503c057874d1ebe0f8c03b800312da2b2c49980d70f9e0c647f2812301f100fe1f180770026080401f804700be1c44395801701f6052202fc013281e038c0dd868d00be32846e48e07032a499c1dc93ba80bf038c346940f03760f8c2ee801303c2014c0a4858d209210dc2b687472a8a017c1fe885b104e246a02fc13b0d1a1a0c4e38cb3197e262c051805e80a707844668cb31922020403140478bba1dec5d48b5b173a0ff49f39527102e1c44968824727b6011c5e081610da900fe100801329260524029803f0e22005c07d403f80a6524c0a4931b04020f8c03b8013281e2aac07193710d0627f42119631067601e46508e07007e341a03cc1e1119a272465980971316017e02c8cb880a74c6ca49874d04020f8c03b801312da25ac5d48b5b00a6017c38887230e5227f42118fcd0eea199c088898b00b2278202fc01307c601dc5d4820116b6014c4fe84231015014e1fe896b12da1dec195833b03b221cc9a5881125aa24d412394511782154cae08058808f25ac4b680e30d061a349fb8bbb007a2f1c20d89dd2a8900f60ce87430a3217a407884c8806b058437b401982da282423a880d1c6a22dc2f6874080271ed400187a90026011c00c8e02804708942ca85bf024a04645ba86832a3a35443f640198006004c3d48d5b006a000c00980230f52329461481dd14ae296400c82251c3a00f458b80d71d5a142c2898e171c1612940219316807b006410d80aa8043014c4fe40198f52004c0018bad0f52000c00980350f52000c0118013194a173c00c87b51c0500662c180031852077400c8dcd00420524395940f01c6342c34683b91c1645fc4fc86db1c210066a49931b1c3a382c42f806b0e22020400c40238f6a1ea40018013007a2eb401180471c06356c10b8065006900f600980030f52008c58b87b50026000c0238e031ab600d461480d70b9e00f46e6819700be0524395940f01c6342c34683b928ee382a02fc0d700be01d403e86451c1500f698d94931c1638742d288f280471ed43d48013004500d63d88e228047000c1008e028043065c48980b30e220ee400cd40f1a15004e0018019005e1ed401180210b2a1ea400c8013000606d465881e3186a01e458f8221006a08446eb803d1c8a06740d383991c72046409281610d9649fc347868d04bd01e600c80030f5230d40118cb1004201e4493818518f2375c01e83b51c7206743168e2e80f3008c3d48003003232c400981b5186a078c53e8a7900421df42f28e450aee024c6eb803d033a4f9c1cc8555102e058496880eb076a01e450284b11c71024e2ca874d250e016e36186df0df1008e001802300421ea400c800300b60894722405b800600643d4802107ce30d40f0859514fa29e40868b1f034e38e436585770342173c6ba8e3f0a1617cc46b88d925a222440f88161120201d402586670d1a421c717404b8b2a302407195bf0de900d60f08a7714f6173c2f2874d124e391428c8577034e54f4333868f0d1a345471788f30a2601fc46a88d711b23ab405f92d1124a224406980d503e200d4843847f02ce1a6c22e87cc8043000c0118003003200bc01087a9000600645db8583186a012c58f8a8f1c721b2c53c822300b6503c3988f89015e4c643a380868097000c0118019000600bc00187a900322edc0108c350b9e012c6eb805b281e0e0c04990452b3a01d432287aa81270e0c6eb8a7d14f22edc04987ab01371a343aa9318812727e42838a032ab238fa02dc7110e563a94722404b800630d4a49931b1c8a01e42ce816d0ffe38e2010c01300ed006636b8013858a0f9c02580030f52004c10d82170032108406180130846008409480f50096008409480930136004c211964f058a0994482946906720cec34389f5131634b406493388043012c00980030f52086c00c81eb025201d40d28423058a008409683190472173c2f2816301ae1ec4404880f1d66016c3f780bf0a1604dc24a958d1cfd04b602580130032086c00189ee8253012c0d280030f52004c10b821b003210840f184230b9e1ec411c89ef02c6035c96888d711e6398c2c9929702c206141b2814919be15dc9ee89068033004c3d4804b058a000c11280530292049c094940f00321a3c3918a0b13161bea094c5951812085c211821b0efa173c0dd812d055e04bc0f0812900ea) (ReplayFast.packedGroup 6 0x260088003001200ba01ac6cb01de16d2004c0110026000c1f187a7047201dc70f81e1001233241fe803713de006c15d8df110124a8c436840319b60e3c03380351cf500de3d38013002200246648e1f000608e40f085dd156a2ae41f180770ef600dc10d842b080637c401e937b1cde397c06e86bd001a39ec048849708b214040a48a11170a0d3444e88a1114a228c2a2851d0a3e01d49518a131122204c495847f08f6579c0fa80830c4a0104082400da9023e74aa281170dd2027c359800d062100f610d834507fa2aec55b9559012a39ec72f803902921d74799814d033e026201cc579007900de70f8cc907fa07842ee877b17a6233457c891b10b6052440b816106564b449a58925140a091c03382d11cde0b243c595590bbe0ae43888e7b2656397c2ae855f0aea11640708df100de3dfc2118efc801300440098003047208044f789ab07c601dc06b87a71c3e07842ee877b17a6058c2048809101e217443689310fde00246f88743032e0fec0338795055e1b3c189830f01fe047412b8e7b072e59cc1dc8e5f299234d2004c3e300ee17743d38e1f17a6058c40788a30ef610242f480091cde24e404e8e7a80132e0c0d683e300ee177470f8163101e1fbc404840901ae07846ba8e7b006e05244898789001100de6ba8e7b035a2aec55b85df057203dc0138e5f0d0a0554b398751063203fc4c5859e8013035c55d8ab70a3205b443c80371a6a2414004826b06c60cec5d285a320b100de03d8319027e139409b4027830e033c2258fcd06ce150a011c3fb07fa3242008c0130022008c1f38037004e165401c868300b61fb201cd53d0b5e012a01bc99d004a29c2011c01100260f8c01080231aae30946e48a4f14a22b94650802d006e2c4a016c595068a086c6f38c6f0b7e049408c89c50d0600b201bc0c524cd008e0088225029217541f18127004216540098023003200dc01c842300ee0fec1f1877b007e014c4cd899d17c60114411405387f6078405c81631392271c404886d00ce011615788210c06589c07c86c10fd900fe1fd877b15aa2b7c08488232a4e1b3c1578711061e0c4c036805e80730044009802300ca1b5a01bc0110026008c00c802107c6000c6a68c1b161a32440f082bb1faa202403292a310da108c66d81ff00ce379401ac0ff055e5792011c22502920f8c09380210b2a0d1410d810703b6379c63785bf024a04644e286830d1e06ec50a8023006a3e7408b86e90d660c4201ac13b005a271c5418a9b0af200e2016c02d01321fb436f8d708047086c1a281250d0616542df8c6f020e00841068a371bb200b401180990fda12a46ef8bfb05e1006610b81a1008a52b2008c0190022000c416401980221dec00983e3180a30945a3801915aa00d460d83fb006e1c4439187290e5605242ea803f17c608740f194051046205c157892500ae1e2a01fcc2518360fec4cd8c050812262c01f8a0d17e100fe1dc8319241900de56a8b4707c63014a0780e3006e2fc201ac047168e2b5498d8c3900fa26744cd83e3180a06b4202963106ce0ceca0780e317e202bc33c8683063240ac30f90210f121e4c81386a5205100660088013133a266c61283e3180a1dec1008be303c6006438887230e521cac0a485190baa262c02c8c3f0106248c7a285e7092a3e7462340198026004400c8c1b168e08045f183e3281e038c346803f0222108c01a403f8e86065461283fd0ef6078ca078bf107724d3419580e30d1a30e404085870d06199c4ce899b07c6311c01c81490b1a10dc82487ed06fa1d1c36f816100b2285c7b58c3e80730ff43bd85d5007900d6aa281172902290c23480ac803300440098b4704022f8c4ce899b07c6000ca4980190e461ca4201898b022201644c24019968e30949b88ab314d100460098003004a17740088bb30032374c01a8d3b007232b40ee87f70cda02a4058891a807300940018011006a34ec00980191ba62ecc6ff800300721c443958ea506bd00e60f081970bba00940098003281e0e0c1dc807b225a4f1472081610b1a59842a08e3508763c9c06c880d101e20044519341098a38ac9428e3a806b00940098011176600646e981970e861dec0018035195a07743fb93c10152042440c8e410d9e2184395940f07060ee405e83971046095c20b88f6806b004c00880251bfe00940098011176600646e9819714e229b400181e107f60f9c01c940f07060ee48968e4102260edc44687fd10124f6c0b09661006a38d201cc3e703c217743bd80030e221cac1b8835f02da291c45988bd116e21b4409892900ce07d44ca878a806b026c7158587010201a40df858d02c21504995843b0b6211ec0634019804a004c0088bb30006524c98d835f1c5600641118d3b0ac201f471a83e71bfe1b2c7528711281e02bc7c44019804a2ecc012931b1c560f9c6ff81e1003100462ee801300060f8c03b803f002200d401c805319422c4c0ee82bb1faa41349e04053802617741f18077007e004401a8039043a005ca0780e303761a3405780530292163421b842b129a0be402f8085164100e65d48acb16b602e45ce403580260f8c03b803f0022018c01a8dc903ee00e4388872b1216052201ccb13281e038c68380378d1a0ee418c807b015e407201ac01307c601dc01f801100c6177400181e1002e503c07186830d1a)))) (q (q (ReplayFast.packedGroup 6 0x15dc0468577008a17443be87a915c6322464a81750e3a379c29883eb019902364fe80df04361c440f28ada810b0214027c73707d6011436881e107b22d444d7804e810b078402287a907b23222041c3e1097a073a03ec045190e2d748a18c9280f3086c0d2962f25ce057453440458096011200dc233045a006a025c9ab009501be3d48d9680db1ea458840658f522c2201fd497007d018e3d887a91be9017e2ca85628097011401e8aaf009501763d88b1522862c3a029c077004f009c000404b80a6160c025803d0f52016c000801900ba018402f806300ca05242c680692286295c52c85631a1501a621f8a3d0ac63402032c95f0e3a07946e6406382d617441e1807b0b0245949848eb51002052406880d91c22373446c85df0d9641140ac931727e2142c70240618f621ea42c185d11c46078489f8a8f07b209ec289850b1ce6052413f8e631cfe1a442c5824a80bf160c02c931b02921c74ada81e509b901760258053007a016c3d489ef162e07848a183d9162201640a4405b8f52160c2e880411b2e2c245478db10002006436593171b5201f447988d725a24f6c50280e902c203442ef854727e210ec8ba8db880a7014c02bc03d155d014e1cd805300b6015c3d48ba1065a25cc4b8804b159e00040f0803d0ba2585400c877d00ba235446b886d25a20f7c97a8a051e4e0abc0b080d1178a177c47195a30d961c84ae682f30d1e0b9a02ec04b159e07842e885e502b22efc02e8809250a2f2c28585f30a8a21e42f384950b422f1202ec1e125ea3c9c0b090431789016e02b803d2c2a01660d684050a4217c42c6874d2c624c6c1d481c5208d015e1cd8053029207841ec4053807a00ec20687370711012e1008045802e0002020c7b11b89009634680250e0100fe3d48e22807b000c0004037881a06ac13181e88063177405f402f8d021842016c0031fb9009e0018772804b1d1c06540218e8e2e3a00dc00306f1006600183e8802f000c1f240138c3a057a008c6070d69003e29382ce801b000c8a4400b87fa1dfc951886d126207fc03389790f290026ab381388007004c00580090006009462a400b8012004c0018e4907c638846c28c550efa0044665801700323a1c0058b390036035c15d8df310260694497800d1ce203e4041875f0e221c543b0909b0292163c0c2951b1a8500360098003001239241f18d8518aa0044665800b16720aec409892f101e1fbc40688b71122230c40488a72546388400b801b1be6069406b80191d0e06cc2f585dd03c21df45608abd069212ac018878b0d6e1aec35c95931cfa040ca3081ff0a96153c2a98199033602fc24d800d0292163c0c282b903aa398403a9670801b17747e8852d02e6003c3dc888b119e2194220937509e60f4432e8a9c80170024001801300323a1c724801718aa0f8c6c2821b0016003473e80211ce24dec06e84971cc20f042c284590a020524508808d069a228469b8075112255fa010c0030026002472483e3002e086c005800d1cfa00446658df3033a0064743873d1faa17ac62a85dd1c4207843be8d85157e2b0c01880950f82398469b858508b23cac1dd8917123221b445f892507ba3ddc165878a8017000c00480131c92005c10d834500323a1c1f18abf1586100c9e180a7063e045402e81111d06023c73080991a6e39f438a866b10de002c7384019802e002400180130022332c7248c5507c636147108abf158600846f9801b005a2ce200bc0090006004c0088ccb1c92315471081e107c636145ea8195002e3a1c00c8b3900360aec6f98809101a100c951880103f63ee45ff80ff1cfa3e4c69b40198012000c0098bd5002e3a1c7248e210efa004466583e31b0a315400c8df31faa0ef49f38823102e20649688801140a24dc06882c900ea0544211920c80330024001801317aa005c7438e491c421df40088ccb07c6361462a81950bd617740f08403022239f421580191ce2037435e8247092e2024407881310f24a8c451892f03f6131c04184e70ec21d7c7d88fad0de23ea200cc003002600247248e210022332c1f18d8518aa100c0888e7d03c2005c74393550292065455f82b90bbe03dc0878e6108b2009c50280d1003234dc48293590676051414340198b120f3c335808100322cf440186b3112611f426b4027832a202440692a3100207ec07f80191a6e241499c8fb3067626c200cc589079e4b6a00bc0090006004c7248c550022332c0ca85dd1c4207841f18d85002e503c0718d370d1a39842c3808100d633540a486db292639c46f9949b048d00460048003002639244d580090006004c7248c5507c636141008b3901ae004474385dd1c421df45ea884102c60524406880f1026224440087ef114624bc204802f1cc2529c6f98027003239c407c80830ec24262017c0090026000c15c92851ce224e473e4027800600240098e4908120f8c6c28c550bba38841008b3917aa058c409892f101e228c3f7880d1122004474388410292035c0fc877d0702100443b88cf003239c407c808312721d8473e85fb0dd2427a00cc1ad0006004c0048abf15860ae42ef8d7501ee39840138e7d0d0a59cc9ba875101fe0a1c69b40118012000c0098c550bba38841f18d8504022ce400c80d717aa058c00b880f281e038c3f78d370d1a01ec18c8e61074e05547388d751cf9) (q (ReplayFast.packedGroup 6 0x1ea401880010006010c014800f0b1a302400c801f000e0b14022802b261e01b421f8a3d043616fc6f39069004a0fac0dd82711bba143431681932646075c3d78a148087010c018858300a21ea4007858d261e23a41e180688087000400c80310f52000c028801f000e011c98b86c313f659ac0214047832a011c987840f227d011e6c78da907f218b2018c0010006003c2c6931f004200c40908047263627f40358423002a4adc4144047808e00c6007858d0e9a1dd4333931f0e2201443d4801f00ba4c6c4fe821b165600c4592405d801e16343a687750cce4c7c388800100061ea498d8b0100ba00c46d48bbf00b63482018c77d0ba217942bf850d0be6235446b88d925a224944488a050f16130425a84790a9a00c202ec7a91b622f14045805b8b060d4a028c0010032000c3d4877d003e003c0228cbd13a2273c6448051192a450c5af805b15c62a3c2bf8b8900c9016e02289cf001e16346448c9522862d7c60489d1004201cc10d80251bce32dc1f5857f0a1a4cec438889100b61c9c4d9405ba08e038c2b6941d0cce551403a939319810146022931b196e15fc2868a8f227e2b8c25f8b5e805728ac5148d8f00ee0fe40ce80250c5a36a2014cba1261e2e5a003c0071b61007e02b801f00b600fa00fc05b00a200f4014800f008a0174015942b0d9e04f42ef85ef005641843a4801f287a292438c405d801e163402d805103ba00f401481210bbe174402987a900de1b2c98b80011c1623cc46b92d1115a07cc5d680d107da4fc40108e1700d624840ce8dcc80b7014401e802900b6014c365805d155e003c36c87b10f521df42ef85d100822b14080817d00c6398c47988d725a2100c1a193da80bb00f402d8aaf007a00a402080612c29016e028803d0052048400785df0b1a238c00080530d964c5c02d83ed1812008403591ed0b1a1ea43be85d100fa040451e8a3f00ba377203ec58d0f5217446d4966b14560176479861f11ae0afc96895cd140a1a3c0688f9105e5016e01e802900a2014c36593170f521df40078045003e016c02381011bba23945d04047808a0484023405b807a00a4090805b007501460228051011e011402889b7136a00f400787a9194a1c6400f40518052003c022805d00a61ec4028807980f2273407e40518f52003c2c785df008a1744365931700ca23cc28988d711b24b444488a0527b603440b095ad27e2151c21d80511982270c38c40518afe11648ba847900ea199c02881d480cb26fc4de8719196d017601e8029008a014c3d486cb00ba01e4554808480bb003c022801f262e32dc5af88e5191100a602e803d0052003c2ef80450f6201942f7802b1f8a418403e8719037203b4570407d808a251449f8947261e252a032c7a9007a014c365805d001e00a41f6858f008a27bc0328ae3162e4c5c9878021000201b4035c1a50e9a4c7c58089fd084620a40d4884d1f1e075202ec03d00a600a410d803581de1b2c3a08d810e96545c57d80ba805300a401e80350f6201ac5838acd13de2aa402e406b8f5200a401e8035001e011400f806b162d007e6a7802b0e923f14a1e801e80d7011410e8065261e27f4036403580a61b2c00785df01de1d0401a8d810fd62fac9f884db0892111c36785b7092a128403581dd0f6201f46ca803f17563f14046c5831702372a03ec7b10ba201f47e28db7004e15fc28388db1de901f63d887a911fe39fc0208e630a0e44fa035c9a90b1a35dc57d82f3046226c4356890f29be1c3a014c00f0bbe01143d487b100522b8449f894115c6238c825806a80531ec43d4800f0bbe01142e880010006006407786cb0e8200d46c087eb17d626a49f884db088e16dc014808d00fa328a046cd77003e06ec5af8c95196e1f1c66040299f8a01e44e7858d0d5a4c7a00fcbcf0dc21d2447185ef0bbe01ac00f80292ad606c4821846b0a7101ae5e7858d077e537cab8402781e6369a00ec01d06a9003e0a48027001e01141ec87b10ad1003e0a4802702ea0d240078577008a1c743d4902303ca3c7c652850b00561d24a1e8c9c809f102c39b4027807a2abc01e80530f52009c00781490aee01142e88d97191201045478db10d964c5c6d488f311aa4a8c9f38d8f034a31c45344027809e003c0a485770ba2009c046929102da01ac09580c0804f009c01d91ed07a9023646c880111ae4b4446a92a303ba05b40ca88b92c9207ba027c00f02420524022802716a232043d88c87009e016a013c00f000601140908c62801f015c01e8149004e003c0ee814907b201ba007c045136a2b744db87a9194a00f4640802b02ea1c747e293f9191622f43e8911f16aa023c01585ef0e922f3c2ca8e8f1db6571c98c943d0dc21bc4007808c811f1ec46514027807a009c0a48aaf03c20f6402040858f6201f203cc7b11dc1009e8f6802680ab35b494985d2804f023c01e808503c2052403c83d9004e0194b3580771bce0fac3d4821b1456363c0ce839902c21a64991819f00a901e60a4857701be01e438881e500c9023e8f6803d010a0524048808f03c21ea41ec8b97079a363a048c1e107b20192047d31b0292021401e81e10aee17443d483d9000216e45cb8da9003233443ff80c10e2236c407f940f01c62e442b54085829200f48f68084811b165489d821b0b7e00640418f75017615ba042c085008a) (ReplayFast.packedGroup 6 0xb400382172c32008c0d28007001e00b400280290002108c4f7877d0006010434481e1003a0ff43d38047029214842c7806d00f218243a8869507520e9415e832b0f960f6c374887316fa20447938e6e80f31e9c55d81a50d12593c03980792b2639ea03cc7a70002000c66d8b6b102e39bc968954329c101b655d81a50d12593c03686090ea208141d28e7b0e0e2dac29d8e6e80db2aec036401d80460694003800f005a00140148001084627bc00180410d12078474383c507461c5c0a4858f00f2398403f866b010a492c81a801d039212f4916910706a246a2042c58f0d2a57f431c8541039240da03ccac3034a1a24b2780790c121d4410283a51cfa1c1c5b5853b1ce101e6561806d80e6021a011c00f000a00b400382170bba01b42ca8c0900f228d46f98c91146e372401181dd0002000c2118d8b008e052401080831d8a09c40d181d502c207c440492a31056002a041c0430d06115203cc007001e085c016800500da01e46508ccb0046000400184230c9232141d7934680f300f400781dd000e00140168fd5280a205c968821700da16542ee800100f207cc793842301a2020c6c98dc31b5a1df405a81090d960abc36786f501b60bca041c1dd280a2064430819d261e0ebc0238e21149e294470695cf02921b2c47185df04ae0084ae68f912ca101b6014801b0002000c020930f2c31010e0718949097a24f2016c7e5155d003e0368043000e29fc000800308461f6c007802b2636087452e80af00b201ec1e18149031a05c47fa400f8106085c3ed8a5d078629fc03d802d22ca05240108341001e315460d83fb268d003e52e8a7f0f52307c00785cd1aea310a041c7db00df01146128be3261e306a036c0070086016eafa80578006108c39b404380ae08e2016c02d184900ae2ca81a51052037c98d801c800f27f400340278052010c4f74007800e009c015805b16e233f45f880639a6e341c6aa803d118d016e002802b004e1d8a015c027216206ea013c00700da00ac0138c1b173a2c3476e8d8b1b92078400f4027800a009a015c06d0056001c02d806f1dba018c1dc803100f6400c057868d225212f4071403180622c4a031cba900760ebc5c1806280df016c0368007168e309462a83b91dba304402e8b8317c5016e0368005005a3b74215840900b501b6036802b800e59bc0158239005227bc76e804383c2010a003c9fd00de001c216800303764bccafb81610106001467e8d071a6e33c42ee8456810706ecafb884a80df27f403780070b2a10b40018005009e01dc324842b07d610240418a37041a37246c58c9103c2302489480470d060524010898b046d020e2ee8079010632146508ccb075e4ea41969207233a21c413a906681070774a02881725a24d2c79381f103e603440418d931b8636b405b806681070ebc244407995be2c4c59c8079160901be037842d00062e0c3ed804500fb306c62a8c2517c601e61d7805c808b1ea40228c2880ef165404180e30ee24564a0e406f800e01b62058356800f27f40368005000e10ac204840b2c3101b60038239103612445f24007800e01b40028e1f1be24c3c01e8dc080db30746298c27261e304c3d484250816315a003c06d000a59bca4b80071dba5294a6d406dacde08e2035c3c523e901a65d48b5b173a52945e940659942387c89b8ba8809b37c41718cc8804b009408f804d0fd2307202ec77f00b9018e5c98b5b27062f52030cb31175101763a1841080b71ea402240538bba2d3a028c0331d0d01363d88024808f4f5c0c49388808b2f9c60a930f183d010eb0b801f0083536c6e0403f9b16007c5ce403196822ce45828d55161900b63d48c288057001411c40299c421e9c70f40278f52307a012cbe31836309460894a518a5007e2ee827a8037001c6f840118f4e314a007cb4b17ea307c56c94551895001e3d38df2800b1ec40028007001e011403c4005800e003c00887b1004a001400f8007007a00443d880250052006c0ee846307f24f9c0ce88170c5a4b440138f272bfe06e2014cdaf261e3782012c011007a001c3d8801b0f52077400f8aa91ce600944f78b6b1e4e2a3c73f88090a9615fc95181fb1f2a398a012c00f0ba2086c18f935d1cc605842bf850d23364f6a00dc011000e003c00d87b1004a00169878a3b147200140314025802200f400387b10036007c0208a2508c636bc5138b9507f206741a7862d0a06009c6ae8db6803700443d4803d000e007c3d88aa92c2a0104739913f00c2140c28689ef1cfe11847314011800e003c008804d007d004601e81dd000e1ec401f8d9517562aa40464007801e001c825804e800f001c0228029003e001c0158011003617440ee87a900a6384452c8a571b9a06740128b171e4e4b445c488d711e6382a012ca5714b2003c2c68c09004a379c70583eb0c59006e02287a900de32945d68aed1b990046007872b003600ac2c6801f281e008482480e3005a1a0c346837525a616cc2a0818704a2262c4f187ed0b5e0afc008402b801e1634018802b034a4c6c58089fd263e086c00e88290846000200ec84d256e00740ea402b8062001c015800f0b1a2c043d48bad1b2e016c6854031a926003a015c04500531ea4652400783c2007c3d4800100060144018800700523c9c54788090afe4a8c9f3843f147a2e246ee402980a2))) (q (ReplayFast.packedGroup 6 0x32142ee81dd15f20ff44668817123636ec968934b02c216340108a0500ce302403980d1055e0bcc57d8ea30a8216c42d987270c8e239a006c009000e006c027801d001a2dc45f88d371a0e014c633400d800e003498d8009003600740118be316b6328465985dd03c205ac15a4023800e0034201964f0e9a4c6c004801b009e007401381e3004600cc0c786830cf20524010898b13c608da011c023168d009e6128ba91c0e17740b583c30b0e45fa006c009000e006c027801d13be009c0068be316b60594648400d93be00a49878031001900a60308c24804f003c62a4015966235546484009800e006c001801d2276086c2ca8077006a27f460485bf037609c4021868d005200246da8da50f4a36b2004c003000e44ec10d8029003600744fe81bb0b2a16fc6048271008600d403b8039000e0074001821b00ee00d42ca8c090b7e27f4138801b0376010c89d8029009e0024013803700fa379c1f593a9065a21c4430801480731a3400d81bb1bb2377c3d28de4806f1a3400d89fd0376381c70687a51c2500a637481170df20bb40a640279c421b746f9400f8bba2f540b5800e8047315461c83c3032a161c0408bf6801b309460d800d17c6017462a401d800e006c00e8005009e011498d8a5d10961f6c2e7801b0006001402783c30f522f9c61e819501022d84286955a803b000c0038005009e086c2ca807703b627f460485bf001206ec13887db0f5230a460f801d0c5500361e183af167d001e0038027001a006c016801f8bba008c02096172c3244dc5a78e8680370804001400d804e001c01680030436076c21584030376003400180290036010410d842b07d6007ca52805d1d0d009e0028006803b30541d78c1e802b19240dd8077075e467490382750721004e5d495cb1941003e5ea891b199500360358dc1075e37c2004c3412bd623b2001c0090026000c00e800f001a1d340d68405074a518c3478059002a503a007c01d001e0024009874d0006087476e80050d1e00ca00ec00900261d34a1c8002802700f400780050012000c027802f004e102421582170d1e503c0098a0b0e2200740a48039006e364c7528b92807337247528b9c806f05d42ee895f17aa115c5d44027801e0014004804f0bba000c4ef868f004e08742158033007e25b44e495cb1445009e3478a0b281e013c4ef94390e8e152401380371b16324451b8dd903ba16bc55195cd0e4e052201bc7470e76013c2ee80470d9e1ba44c580371b6a1c9c6c98c851b8636940a4877d0071011e37a8b7d0b5e2a4c5618089139100fe3a3868f141616bcae686f504860c1c153403b9a8e0e5201bc03719420e54665403783ba5014987881f1c4224ec3bd87948067038c3ba87110aea16340a480fb1d4a07945c9403196622e72013cb0d15be2c4c9878b0480171b3c2d786f4801300f400785dd0006009c018800513de010401481e10efa00240d684050856085cb0b935f02d6202440688571186200445b8f030292002c74382650d3e24141d49277067a0574195855d023a22242918e7b0bbe1e4c2828e6e801705ac2ee87170b120f1c1c993c506c2154c03a8235253a1d9a004c005008227bc2ee96190012585c10e95cb07d610aa004c403034a0014b0c802903c201041328905075246342ae873b0ea205749e993fb00ea00247438e5f00162a8c40481491e4e53847374009a7f601043d383a31cc20524a708e7101b2143c5b58f271cfa203c37487ef001100c65548027801e2abc00280410052006c013930f2c32085cb0b816b1aaa0142013c0050052006c020842b07d61024013402b8bba05d438e8afe804f0014987801f0bba01a4ae5804d02d600cc648402380ca364a00fccc919423214648871707661cfc89c81e10efa4cec196934d029221c40c9858f10ae220c0e9400f8006003c12080070d1e3c8415383071419003e001800f000e1a3ca07801f035a101498d82cd00b258c400ad2b7210600545fe401f8006001ca07868f1416003c01695eb003e267462a8c11184a306c02f832d07f62d1c1d884092455007e0038003281e1a3c505802f005a1ea421787db183e017c52e895f0292007601087270755003e0168003000e1a3c0078be315aa304400e8b0126364ffc2c68c39168e01c40a4401d80de3042007c003000e1a3c016800f16024ffc2c681490f522b645f38c1516960654072400f805a0112003c02d0471000e0078403003e000c003802326363c8400e80051a0e087467881e100b2063c0a440238006003c325827e803f000c007864b1095003e0018007003e008c007804b19fa00b40314023800606ea00fcbf110961ec45f981bb00ae2db2007c21700962dc2001c00f000e000c10e804b0046007c202803726363c84057805902920634013802b03c2063c01d8da500f605b475290070f1236b43658ffa80572ea40528d92804f2c4c58281e1031d007e01e8007001e000c10e802300b6012c00080310846004c01381e1007e009c0f0802b00f6007c0cb83b91442370c02483fb029240c42c6802118123b14041402b97262f541d7832d07f64004915814900420d02013cba9149e37246c9807b077205ac4af81490b1a008460480831d8a09c42768ff4804700f40078003000e0874025802d004d000e0038023000600f400ec001084600aa001c00f000a) (q (ReplayFast.packedGroup 4 0x5c00c803d003600140048c11000e002c32580410d1e000c00f400b801200146428a23182228840038d8b005a370c3bd80410d1e000c019800b0211000e83480028013006c0028007001200340168011281e1c44007877b00262c042c681490baa0074781401393be00842ee8015002500865f18c251606306a007c00700221a3c0168009000a315400789df003f1d340194011805a003400480050042007c008402198aa332c89b8e86801b0024002800700060b1420c896b168e25b45ad8ba9005a2f54b0b868f281e00bc006858d00422c04039803b173900363888ba90efa2d1c2ee827302422f340c68175001a518c5dd802b003b22dc494878b0d6e35da006cba9173a57ac196811b21f24c1c94c4009800a001c001821b145e027c0b0941d2bf6512ca1c886300121e9c7378e5f1992314c55d800d1d02163c7b881830b7e19a2006c1dd0bb63cb445e88130ede07d2004c003000e086c04f941d287200240028c551d0e388466581e1294a37cc79d858f02921dbc4b14005800a003401687da801b0014003800d281e1c4400e802326362c042c681490f5230f402a8ac91885008e00e8003000a0804022401da3da003600282390006001424c864b004900264ec8002800f001c00e804f003600240068a211822288c5c98dc31b26) (ReplayFast.packedGroup 0 0x2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38649 : (runProg 6 (evenMask 217) (s38649,get4 s38649 0) p38649).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.H3 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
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
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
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
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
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
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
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
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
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
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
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
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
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
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1062 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1084 := (m.upC 20 1 [22, 4, 52] (by decide))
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
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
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
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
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
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1367 := (m.upC 26 0 [27, 30, 58] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1491 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1492 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1568 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1569 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1570 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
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
  have Z1597 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1615 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1616 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1618 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1634 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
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
  have Z1745 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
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
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1861 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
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
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1936 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1944 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1946 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1947 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1953 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1957 := (m.upC 37 0 [39, 45, 53] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1961 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z1997 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1999 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z2000 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2008 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z2012 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2041 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2050 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2051 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2053 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2056 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2058 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2060 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2062 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2064 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2067 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2072 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2075 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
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
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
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
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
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
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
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
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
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
  have Z2644 := (m.upC 51 0 [49, 35, 19] (by decide))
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
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2699 := (m.upC 52 0 [48, 60, 20] (by decide))
  have Z2700 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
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
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3065 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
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
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3160 := (m.upC 61 0 [60, 63, 53] (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3213 := (m.upC 62 0 [63, 60, 54] (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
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
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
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
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4169 := (m.poolC true [13, 47] [16] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4263 := (m.poolC true [19, 25] [32] 0 0 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4349 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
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
  have Z4578 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4585 := (m.poolC true [31, 62] [16] 0 0 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4587 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4654 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4664 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4689 := (m.poolC true [41, 62] [16] 0 0 (by decide))
  have Z4690 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4691 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4697 := (m.poolC true [47, 59] [16] 0 0 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4699 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4705 := (m.poolC true [47, 62] [16] 0 0 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5882 := (m.poolC false [6] [40, 46] 0 1 (by decide))
  have Z5918 := (m.poolC false [29] [40, 46] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 15] [46] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 30] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [46] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6037 := (m.poolC false [5, 15] [40] 0 0 (by decide))
  have Z6039 := (m.poolC false [5, 15] [46] 0 0 (by decide))
  have Z6040 := (m.poolC false [5, 15] [46] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6053 := (m.poolC false [5, 23] [40] 0 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 30] [40] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 30] [46] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 54] [46] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 15] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [6, 17] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [46] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 27] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 29] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 39] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 53] [46] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 15] [46] 0 1 (by decide))
  have Z6176 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6188 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 30] [46] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6240 := (m.poolC false [15, 18] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6245 := (m.poolC false [15, 23] [40] 0 0 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6253 := (m.poolC false [15, 27] [40] 0 0 (by decide))
  have Z6256 := (m.poolC false [15, 27] [46] 0 1 (by decide))
  have Z6257 := (m.poolC false [15, 29] [40] 0 0 (by decide))
  have Z6258 := (m.poolC false [15, 29] [40] 1 0 (by decide))
  have Z6259 := (m.poolC false [15, 29] [46] 0 0 (by decide))
  have Z6260 := (m.poolC false [15, 29] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [15, 30] [46] 0 1 (by decide))
  have Z6268 := (m.poolC false [15, 33] [46] 0 1 (by decide))
  have Z6269 := (m.poolC false [15, 39] [40] 0 0 (by decide))
  have Z6272 := (m.poolC false [15, 39] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [15, 53] [46] 0 1 (by decide))
  have Z6284 := (m.poolC false [15, 54] [46] 0 1 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6308 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6324 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6340 := (m.poolC false [17, 54] [46] 0 1 (by decide))
  have Z6344 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6364 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6365 := (m.poolC false [18, 29] [40] 0 0 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6367 := (m.poolC false [18, 29] [46] 0 0 (by decide))
  have Z6368 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6372 := (m.poolC false [18, 30] [46] 0 1 (by decide))
  have Z6376 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6380 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6388 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6396 := (m.poolC false [18, 57] [46] 0 1 (by decide))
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
  have Z6424 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6436 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6444 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6449 := (m.poolC false [23, 24] [40] 0 0 (by decide))
  have Z6452 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6453 := (m.poolC false [23, 27] [40] 0 0 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6461 := (m.poolC false [23, 30] [40] 0 0 (by decide))
  have Z6462 := (m.poolC false [23, 30] [40] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 54] [46] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6496 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6500 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6501 := (m.poolC false [24, 30] [40] 0 0 (by decide))
  have Z6504 := (m.poolC false [24, 30] [46] 0 1 (by decide))
  have Z6508 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6520 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [27, 30] [46] 0 1 (by decide))
  have Z6544 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6549 := (m.poolC false [27, 51] [40] 0 0 (by decide))
  have Z6552 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6553 := (m.poolC false [27, 53] [40] 0 0 (by decide))
  have Z6556 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6557 := (m.poolC false [27, 54] [40] 0 0 (by decide))
  have Z6560 := (m.poolC false [27, 54] [46] 0 1 (by decide))
  have Z6564 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6569 := (m.poolC false [29, 30] [40] 0 0 (by decide))
  have Z6572 := (m.poolC false [29, 30] [46] 0 1 (by decide))
  have Z6576 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6592 := (m.poolC false [29, 54] [46] 0 1 (by decide))
  have Z6596 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6604 := (m.poolC false [30, 33] [46] 0 1 (by decide))
  have Z6612 := (m.poolC false [30, 51] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [30, 53] [46] 0 1 (by decide))
  have Z6624 := (m.poolC false [30, 57] [46] 0 1 (by decide))
  have Z6632 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6640 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6648 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6656 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6664 := (m.poolC false [39, 54] [46] 0 1 (by decide))
  have Z6676 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6692 := (m.poolC false [53, 54] [46] 0 1 (by decide))
  have Z6696 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 15, 24] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 30] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 18, 30] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 29] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 29, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 30, 57] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 29, 54] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [15, 23, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [15, 24, 27] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 27, 30] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 30, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [29, 30, 57] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  intro h16 h30 h62 h64 h78 h87 h88 h92 h93 h104 h112 h120 h126
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u23 := (R u87 Z1148 87)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s38649 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3434,(R (R Z6767 u16 16) u88 88),(R u1 Z3 1)⟩,⟨(R Z749 u16 16),Z4330,(R Z7603 u30 30),(R Z749 u16 16)⟩,⟨(R Z1597 u23 23),(R Z5095 u78 78),(R Z1597 u23 23),(R Z1597 u23 23)⟩,⟨(R u49 Z2499 49),(R Z5714 u93 93),(R u49 Z2499 49),(R u49 Z2499 49)⟩⟩,⟨⟨Z161,Z3632,(R Z6959 u88 88),Z161⟩,⟨Z996,Z4600,Z996,Z996⟩,⟨Z1863,(R Z5236 u93 93),Z1863,Z1863⟩,⟨Z2663,(R Z5854 u112 112),Z2663,Z2663⟩⟩,⟨⟨Z307,Z3820,(R Z7239 u30 30),Z307⟩,⟨(R u87 Z1189 87),Z4812,(R u87 Z1189 87),(R u87 Z1189 87)⟩,⟨Z2050,Z5362,Z2050,Z2050⟩,⟨(R u49 Z2902 49),(R (R Z6253 u16 16) u92 92),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨Z499,(R Z4139 u78 78),Z7406,Z499⟩,⟨Z1360,Z4960,Z1360,Z1360⟩,⟨(R u43 Z2248 43),Z5498,(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨(R u109 Z3143 109),(R Z6462 u88 88),(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3488,(R Z6821 u88 88),(R u65 Z27 65)⟩,⟨(R (R Z827 u78 78) u112 112),(R Z4450 u112 112),(R (R Z7657 u30 30) u88 88),(R (R Z827 u78 78) u112 112)⟩,⟨(R (R Z1646 u16 16) u30 30),(R (R Z5138 u78 78) u93 93),(R (R Z1646 u16 16) u30 30),(R (R Z1646 u16 16) u30 30)⟩,⟨Z2522,(R (R Z5746 u93 93) u112 112),Z2522,Z2522⟩⟩,⟨⟨Z185,Z3674,(R Z7001 u30 30),Z185⟩,⟨Z1025,Z4664,Z1025,Z1025⟩,⟨(R u109 Z1924 109),(R (R Z5263 u93 93) u112 112),(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨(R u49 Z2699 49),Z6016,(R u49 Z2699 49),(R u49 Z2699 49)⟩⟩,⟨⟨Z353,Z3868,(R (R Z7295 u16 16) u88 88),Z353⟩,⟨(R (R Z1223 u23 23) u56 56),Z4870,(R (R Z1223 u23 23) u56 56),(R (R Z1223 u23 23) u56 56)⟩,⟨(R u109 (R u107 Z2129 107) 109),Z5389,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨Z2975,Z6308,Z2975,Z2975⟩⟩,⟨⟨(R u107 Z545 107),(R Z4180 u78 78),Z7442,(R u107 Z545 107)⟩,⟨(R Z1407 u92 92),Z5001,(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨(R u45 Z2306 45),Z5614,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R Z3261 u128 128),(R (R Z6536 u30 30) u92 92),(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3525,(R Z6853 u30 30),(R u1 Z44 1)⟩,⟨Z920,(R Z4514 u93 93),(R (R (R Z7735 u30 30) u92 92) u104 104),Z920⟩,⟨Z1754,(R Z5169 u78 78),Z1754,Z1754⟩,⟨(R u113 Z2554 113),(R Z5774 u112 112),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R u65 Z225 65),Z3719,(R (R Z7109 u30 30) u88 88),(R u65 Z225 65)⟩,⟨(R u87 Z1084 87),(R Z4707 u112 112),(R u87 Z1084 87),(R u87 Z1084 87)⟩,⟨Z1962,Z5297,Z1962,Z1962⟩,⟨(R u120 Z2763 120),Z6072,(R u120 Z2763 120),(R u120 Z2763 120)⟩⟩,⟨⟨Z380,Z3984,(R (R Z7326 u16 16) u104 104),Z380⟩,⟨(R Z1302 u93 93),(R (R Z4910 u78 78) u93 93),(R Z1302 u93 93),(R Z1302 u93 93)⟩,⟨Z2205,Z5437,Z2205,Z2205⟩,⟨(R u43 Z3015 43),(R Z6367 u30 30),(R u43 Z3015 43),(R u43 Z3015 43)⟩⟩,⟨⟨(R Z590 u16 16),Z4224,(R Z7492 u30 30),(R Z590 u16 16)⟩,⟨Z1425,(R Z5031 u112 112),Z1425,Z1425⟩,⟨(R u109 Z2324 109),(R Z5644 u112 112),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3321,(R Z6586 u30 30),Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3575,(R Z6921 u16 16),(R u1 Z92 1)⟩,⟨(R Z959 u23 23),Z4560,(R Z7792 u30 30),(R Z959 u23 23)⟩,⟨(R u107 Z1815 107),Z5198,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u113 Z2616 113),(R Z5810 u112 112),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z270,Z3764,(R Z7185 u16 16),Z270⟩,⟨Z1129,Z4781,Z1129,Z1129⟩,⟨Z1997,Z5324,Z1997,Z1997⟩,⟨(R u120 Z2818 120),Z6176,(R u120 Z2818 120),(R u120 Z2818 120)⟩⟩,⟨⟨Z459,Z4070,(R (R (R Z7353 u16 16) u30 30) u92 92),Z459⟩,⟨(R Z1333 u30 30),Z4937,(R Z1333 u30 30),(R Z1333 u30 30)⟩,⟨(R u107 Z2232 107),Z5466,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R u64 Z3065 64),Z6422,(R u64 Z3065 64),(R u64 Z3065 64)⟩⟩,⟨⟨(R u45 Z628 45),(R Z4270 u93 93),(R Z7536 u30 30),(R u45 Z628 45)⟩,⟨Z1492,(R Z5067 u78 78),Z1492,Z1492⟩,⟨(R (R (R Z2381 u78 78) u112 112) u126 126),Z5684,(R (R (R Z2381 u78 78) u112 112) u126 126),(R (R (R Z2381 u78 78) u112 112) u126 126)⟩,⟨Z3375,Z6714,Z3375,Z3375⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3451,(R Z6777 u16 16),(R u1 Z8 1)⟩,⟨Z758,(R Z4349 u112 112),(R (R Z7634 u30 30) u88 88),Z758⟩,⟨(R u87 Z1606 87),(R Z5101 u78 78),(R u87 Z1606 87),(R u87 Z1606 87)⟩,⟨(R u113 Z2508 113),(R Z5722 u93 93),(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z165,Z3639,Z6967,Z165⟩,⟨Z1000,Z4612,Z1000,Z1000⟩,⟨(R Z1884 u104 104),Z5246,(R Z1884 u104 104),(R Z1884 u104 104)⟩,⟨Z2668,Z5882,Z2668,Z2668⟩⟩,⟨⟨(R Z321 u23 23),Z3830,(R Z7255 u92 92),(R Z321 u23 23)⟩,⟨(R u87 Z1193 87),Z4837,(R u87 Z1193 87),(R u87 Z1193 87)⟩,⟨Z2056,(R Z5370 u93 93),Z2056,Z2056⟩,⟨(R u113 Z2930 113),(R (R Z6259 u16 16) u30 30),(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩,⟨⟨(R Z506 u78 78),(R (R Z4146 u78 78) u93 93),Z7415,(R Z506 u78 78)⟩,⟨Z1365,Z4981,Z1365,Z1365⟩,⟨(R u43 Z2252 43),Z5588,(R u43 Z2252 43),(R u43 Z2252 43)⟩,⟨(R u64 (R u62 Z3169 62) 64),(R (R Z6472 u88 88) u104 104),(R u64 (R u62 Z3169 62) 64),(R u64 (R u62 Z3169 62) 64)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3495,(R Z6826 u88 88),(R u65 Z31 65)⟩,⟨(R u49 (R u1 Z849 1) 49),Z4466,(R (R Z7688 u30 30) u92 92),(R u49 (R u1 Z849 1) 49)⟩,⟨(R (R Z1675 u88 88) u128 128),(R (R Z5147 u78 78) u93 93),(R (R Z1675 u88 88) u128 128),(R (R Z1675 u88 88) u128 128)⟩,⟨(R u49 Z2526 49),Z5755,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z189,Z3682,(R Z7005 u30 30),Z189⟩,⟨(R Z1038 u88 88),Z4682,(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨(R u109 Z1936 109),Z5270,(R u109 Z1936 109),(R u109 Z1936 109)⟩,⟨(R u113 Z2714 113),(R Z6039 u16 16),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z359,Z3876,(R Z7302 u16 16),Z359⟩,⟨(R Z1227 u56 56),Z4880,(R Z1227 u56 56),(R Z1227 u56 56)⟩,⟨Z2155,(R Z5398 u112 112),Z2155,Z2155⟩,⟨Z2987,Z6320,Z2987,Z2987⟩⟩,⟨⟨(R u107 Z554 107),Z4192,(R Z7448 u92 92),(R u107 Z554 107)⟩,⟨(R Z1411 u92 92),(R (R Z5007 u93 93) u112 112),(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨(R u45 Z2311 45),Z5624,(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨(R u64 (R u62 Z3267 62) 64),(R Z6549 u92 92),(R u64 (R u62 Z3267 62) 64),(R u64 (R u62 Z3267 62) 64)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3548,(R Z6870 u104 104),(R u65 Z64 65)⟩,⟨Z926,(R Z4526 u93 93),(R Z7759 u92 92),Z926⟩,⟨Z1774,(R Z5175 u78 78),Z1774,Z1774⟩,⟨(R u113 Z2558 113),(R Z5782 u112 112),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3733,(R Z7138 u30 30),(R u65 Z232 65)⟩,⟨Z1098,Z4745,Z1098,Z1098⟩,⟨Z1975,(R Z5304 u112 112),Z1975,Z1975⟩,⟨(R u120 Z2773 120),Z6088,(R u120 Z2773 120),(R u120 Z2773 120)⟩⟩,⟨⟨(R Z400 u88 88),Z4004,(R Z7330 u16 16),(R Z400 u88 88)⟩,⟨Z1307,(R Z4918 u78 78),Z1307,Z1307⟩,⟨(R u43 Z2213 43),Z5444,(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨(R u107 Z3031 107),(R Z6380 u104 104),(R u107 Z3031 107),(R u107 Z3031 107)⟩⟩,⟨⟨Z602,(R Z4236 u112 112),(R (R Z7506 u88 88) u104 104),Z602⟩,⟨Z1430,Z5039,Z1430,Z1430⟩,⟨(R u109 Z2328 109),(R (R Z5658 u93 93) u112 112),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3325,Z6604,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3583,(R (R Z6926 u16 16) u104 104),(R u65 Z117 65)⟩,⟨(R u87 Z969 87),Z4568,(R u87 Z969 87),(R u87 Z969 87)⟩,⟨(R u107 Z1828 107),Z5205,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨Z2644,(R Z5823 u112 112),Z2644,Z2644⟩⟩,⟨⟨Z283,Z3793,(R Z7192 u92 92),Z283⟩,⟨Z1139,Z4790,Z1139,Z1139⟩,⟨Z2008,Z5342,Z2008,Z2008⟩,⟨(R u120 (R u87 Z2823 87) 120),(R Z6188 u88 88),(R u120 (R u87 Z2823 87) 120),(R u120 (R u87 Z2823 87) 120)⟩⟩,⟨⟨Z470,Z4084,(R (R Z7359 u16 16) u92 92),Z470⟩,⟨Z1341,Z4942,Z1341,Z1341⟩,⟨(R u107 Z2236 107),Z5472,(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨Z3080,Z6434,Z3080,Z3080⟩⟩,⟨⟨(R (R Z665 u78 78) u93 93),Z4280,(R Z7570 u88 88),(R (R Z665 u78 78) u93 93)⟩,⟨(R (R (R Z1570 u78 78) u93 93) u126 126),(R Z5073 u78 78),(R (R (R Z1570 u78 78) u93 93) u126 126),(R (R (R Z1570 u78 78) u93 93) u126 126)⟩,⟨(R u45 (R u43 Z2394 43) 45),Z5692,(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,⟨Z3388,Z6723,Z3388,Z3388⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3456,(R Z6796 u92 92),(R u65 Z19 65)⟩,⟨Z775,Z4358,(R (R Z7647 u88 88) u92 92),Z775⟩,⟨(R u87 Z1616 87),(R (R Z5122 u78 78) u112 112),(R u87 Z1616 87),(R u87 Z1616 87)⟩,⟨(R u113 Z2512 113),(R Z5731 u93 93),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z173,Z3654,(R Z6978 u88 88),Z173⟩,⟨Z1004,(R Z4630 u112 112),Z1004,Z1004⟩,⟨(R Z1888 u104 104),(R Z5253 u112 112),(R Z1888 u104 104),(R Z1888 u104 104)⟩,⟨(R u120 Z2673 120),(R Z5968 u16 16),(R u120 Z2673 120),(R u120 Z2673 120)⟩⟩,⟨⟨(R u87 Z332 87),Z3847,(R Z7260 u30 30),(R u87 Z332 87)⟩,⟨(R (R u87 Z1197 87) u88 88),Z4848,(R (R u87 Z1197 87) u88 88),(R (R u87 Z1197 87) u88 88)⟩,⟨Z2064,(R Z5377 u112 112),Z2064,Z2064⟩,⟨Z2946,(R (R Z6269 u16 16) u104 104),Z2946,Z2946⟩⟩,⟨⟨(R Z511 u78 78),(R Z4156 u78 78),(R (R Z7425 u30 30) u88 88),(R Z511 u78 78)⟩,⟨Z1381,Z4985,Z1381,Z1381⟩,⟨(R u107 Z2276 107),(R Z5598 u93 93),(R u107 Z2276 107),(R u107 Z2276 107)⟩,⟨(R u64 Z3216 64),(R Z6488 u88 88),(R u64 Z3216 64),(R u64 Z3216 64)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3501,(R Z6840 u92 92),(R u1 Z36 1)⟩,⟨(R u113 (R u65 Z875 65) 113),Z4476,(R Z7697 u30 30),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u49 (R u1 Z1688 1) 49),(R (R Z5152 u78 78) u112 112),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u49 Z2530 49),Z5761,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z193,Z3690,(R (R Z7056 u16 16) u88 88),Z193⟩,⟨Z1050,Z4691,Z1050,Z1050⟩,⟨Z1947,Z5276,Z1947,Z1947⟩,⟨(R u113 Z2725 113),Z6052,(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨Z366,Z3880,(R (R Z7310 u16 16) u92 92),Z366⟩,⟨Z1267,(R Z4889 u112 112),Z1267,Z1267⟩,⟨Z2178,Z5405,Z2178,Z2178⟩,⟨(R Z2994 u126 126),Z6336,(R Z2994 u126 126),(R Z2994 u126 126)⟩⟩,⟨⟨Z559,Z4206,(R Z7454 u30 30),Z559⟩,⟨Z1416,Z5015,Z1416,Z1416⟩,⟨(R u109 Z2315 109),Z5631,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R u64 (R u62 Z3276 62) 64),(R Z6557 u92 92),(R u64 (R u62 Z3276 62) 64),(R u64 (R u62 Z3276 62) 64)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3557,(R Z6892 u30 30),(R u65 Z68 65)⟩,⟨Z932,(R (R Z4536 u93 93) u112 112),(R Z7774 u30 30),Z932⟩,⟨Z1780,(R Z5182 u78 78),Z1780,Z1780⟩,⟨(R u49 Z2588 49),Z5795,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z247,Z3741,(R Z7143 u30 30),Z247⟩,⟨Z1105,(R Z4755 u78 78),Z1105,Z1105⟩,⟨Z1988,Z5315,Z1988,Z1988⟩,⟨Z2801,Z6112,Z2801,Z2801⟩⟩,⟨⟨(R (R Z405 u88 88) u104 104),Z4016,(R (R Z7336 u16 16) u88 88),(R (R Z405 u88 88) u104 104)⟩,⟨Z1315,Z4924,Z1315,Z1315⟩,⟨(R u43 Z2223 43),Z5453,(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨(R u107 Z3041 107),(R Z6404 u88 88),(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨Z613,Z4252,(R (R Z7522 u30 30) u92 92),Z613⟩,⟨Z1434,Z5046,Z1434,Z1434⟩,⟨(R u45 Z2333 45),Z5666,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3339,(R Z6632 u104 104),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3593,Z6933,(R u65 Z128 65)⟩,⟨Z986,(R Z4572 u112 112),Z986,Z986⟩,⟨Z1849,(R Z5211 u93 93),Z1849,Z1849⟩,⟨(R Z2651 u56 56),(R Z5831 u112 112),(R Z2651 u56 56),(R Z2651 u56 56)⟩⟩,⟨⟨Z292,Z3799,(R Z7206 u30 30),Z292⟩,⟨(R Z1143 u88 88),Z4796,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z2020,(R Z5347 u112 112),Z2020,Z2020⟩,⟨(R u120 Z2867 120),Z6208,(R u120 Z2867 120),(R u120 Z2867 120)⟩⟩,⟨⟨Z475,Z4118,(R (R Z7366 u16 16) u30 30),Z475⟩,⟨Z1351,(R Z4947 u112 112),Z1351,Z1351⟩,⟨(R u107 Z2240 107),(R Z5483 u112 112),(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R (R Z3101 u92 92) u128 128),Z6444,(R (R Z3101 u92 92) u128 128),(R (R Z3101 u92 92) u128 128)⟩⟩,⟨⟨(R (R Z694 u16 16) u30 30),Z4302,(R (R Z7588 u30 30) u92 92),(R (R Z694 u16 16) u30 30)⟩,⟨Z1576,(R (R Z5083 u78 78) u112 112),Z1576,Z1576⟩,⟨(R u109 (R u107 Z2421 107) 109),(R Z5699 u112 112),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,⟨Z3399,(R Z6748 u16 16),Z3399,Z3399⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3463,(R Z6809 u30 30),(R u65 Z23 65)⟩,⟨Z811,(R Z4428 u93 93),(R (R Z7653 u30 30) u88 88),Z811⟩,⟨Z1625,(R Z5132 u78 78),Z1625,Z1625⟩,⟨(R u113 Z2518 113),(R (R Z5738 u93 93) u112 112),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z179,Z3666,(R Z6993 u92 92),Z179⟩,⟨Z1008,Z4650,Z1008,Z1008⟩,⟨(R u45 Z1904 45),(R Z5259 u93 93),(R u45 Z1904 45),(R u45 Z1904 45)⟩,⟨(R u49 Z2682 49),(R Z5992 u92 92),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u87 Z340 87),Z3859,(R Z7280 u104 104),(R u87 Z340 87)⟩,⟨Z1213,Z4862,Z1213,Z1213⟩,⟨(R u45 (R u43 Z2103 43) 45),Z5383,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨Z2962,Z6296,Z2962,Z2962⟩⟩,⟨⟨(R u43 Z525 43),(R (R Z4169 u78 78) u112 112),(R Z7430 u88 88),(R u43 Z525 43)⟩,⟨Z1386,Z4992,Z1386,Z1386⟩,⟨(R u45 Z2299 45),Z5608,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3252,Z6504,Z3252,Z3252⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3517,(R Z6849 u30 30),(R u1 Z40 1)⟩,⟨Z905,Z4502,(R Z7703 u30 30),Z905⟩,⟨(R u113 (R u65 Z1723 65) 113),(R (R Z5160 u78 78) u112 112),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u113 Z2550 113),Z5767,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R u1 Z201 1),Z3712,(R Z7073 u30 30),(R u1 Z201 1)⟩,⟨(R Z1064 u23 23),(R Z4699 u112 112),(R Z1064 u23 23),(R Z1064 u23 23)⟩,⟨Z1956,(R Z5287 u112 112),Z1956,Z1956⟩,⟨(R u62 Z2743 62),(R Z6064 u92 92),(R u62 Z2743 62),(R u62 Z2743 62)⟩⟩,⟨⟨(R Z375 u16 16),Z3885,(R Z7321 u16 16),(R Z375 u16 16)⟩,⟨Z1283,(R Z4897 u112 112),Z1283,Z1283⟩,⟨Z2201,Z5416,Z2201,Z2201⟩,⟨(R Z2998 u126 126),(R Z6356 u88 88),(R Z2998 u126 126),(R Z2998 u126 126)⟩⟩,⟨⟨(R Z586 u16 16),Z4214,(R Z7458 u30 30),(R Z586 u16 16)⟩,⟨Z1421,Z5023,Z1421,Z1421⟩,⟨(R u109 Z2320 109),Z5637,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3317,(R Z6572 u30 30),Z3317,Z3317⟩⟩⟩,⟨⟨⟨Z87,Z3569,Z6913,Z87⟩,⟨Z944,(R Z4552 u93 93),(R Z7779 u30 30),Z944⟩,⟨(R u43 Z1789 43),Z5193,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u113 Z2605 113),(R Z5802 u112 112),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z262,Z3760,(R (R Z7176 u16 16) u88 88),Z262⟩,⟨Z1114,(R Z4767 u78 78),Z1114,Z1114⟩,⟨(R Z1992 u104 104),Z5319,(R Z1992 u104 104),(R Z1992 u104 104)⟩,⟨(R (R Z2812 u23 23) u56 56),(R Z6136 u30 30),(R (R Z2812 u23 23) u56 56),(R (R Z2812 u23 23) u56 56)⟩⟩,⟨⟨(R u65 Z434 65),Z4040,(R (R Z7340 u16 16) u88 88),(R u65 Z434 65)⟩,⟨Z1322,Z4931,Z1322,Z1322⟩,⟨(R u107 Z2227 107),(R Z5461 u93 93),(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨Z3047,(R Z6414 u30 30),Z3047,Z3047⟩⟩,⟨⟨(R Z617 u92 92),Z4263,(R Z7532 u30 30),(R Z617 u92 92)⟩,⟨Z1477,(R Z5057 u78 78),Z1477,Z1477⟩,⟨(R u62 (R u45 Z2337 45) 62),(R Z5675 u112 112),(R u62 (R u45 Z2337 45) 62),(R u62 (R u45 Z2337 45) 62)⟩,⟨Z3357,(R Z6664 u104 104),Z3357,Z3357⟩⟩⟩,⟨⟨⟨Z151,Z3613,Z6938,Z151⟩,⟨Z992,Z4586,Z992,Z992⟩,⟨Z1858,(R Z5217 u112 112),Z1858,Z1858⟩,⟨(R u120 Z2659 120),Z5842,(R u120 Z2659 120),(R u120 Z2659 120)⟩⟩,⟨⟨(R Z297 u78 78),Z3813,(R Z7227 u88 88),(R Z297 u78 78)⟩,⟨(R u87 Z1185 87),Z4803,(R u87 Z1185 87),(R u87 Z1185 87)⟩,⟨(R Z2044 u104 104),Z5353,(R Z2044 u104 104),(R Z2044 u104 104)⟩,⟨(R (R u120 (R (R Z2890 u88 88) u104 104) 120) u128 128),(R Z6242 u16 16),(R (R u120 (R (R Z2890 u88 88) u104 104) 120) u128 128),(R (R u120 (R (R Z2890 u88 88) u104 104) 120) u128 128)⟩⟩,⟨⟨Z484,(R Z4128 u78 78),(R Z7399 u88 88),Z484⟩,⟨(R Z1355 u92 92),(R Z4955 u93 93),(R Z1355 u92 92),(R Z1355 u92 92)⟩,⟨(R u43 Z2244 43),Z5491,(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨Z3105,(R (R Z6456 u88 88) u92 92),Z3105,Z3105⟩⟩,⟨⟨Z724,Z4322,(R (R Z7599 u30 30) u104 104),Z724⟩,⟨Z1584,(R Z5090 u78 78),Z1584,Z1584⟩,⟨(R u49 Z2492 49),(R Z5709 u93 93),(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3417,(R Z6758 u104 104),Z3417,Z3417⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3436,(R (R Z6769 u16 16) u92 92),(R u1 Z4 1)⟩,⟨Z750,Z4332,Z7608,Z750⟩,⟨(R u87 Z1603 87),(R Z5096 u78 78),(R u87 Z1603 87),(R u87 Z1603 87)⟩,⟨(R u49 Z2505 49),(R Z5716 u93 93),(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z162,Z3633,(R Z6961 u92 92),Z162⟩,⟨Z997,(R Z4602 u112 112),Z997,Z997⟩,⟨Z1873,Z5241,Z1873,Z1873⟩,⟨(R u120 Z2665 120),(R Z5856 u112 112),(R u120 Z2665 120),(R u120 Z2665 120)⟩⟩,⟨⟨Z309,Z3821,Z7246,Z309⟩,⟨(R u87 Z1190 87),Z4830,(R u87 Z1190 87),(R u87 Z1190 87)⟩,⟨Z2051,(R Z5363 u93 93),Z2051,Z2051⟩,⟨(R u113 Z2921 113),(R (R Z6256 u16 16) u92 92),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z500,(R Z4140 u78 78),(R Z7411 u88 88),Z500⟩,⟨Z1361,(R Z4961 u112 112),Z1361,Z1361⟩,⟨(R u43 Z2249 43),(R Z5500 u112 112),(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨(R u109 Z3145 109),(R Z6464 u88 88),(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3489,(R (R Z6823 u88 88) u104 104),(R u65 Z28 65)⟩,⟨(R (R Z829 u78 78) u112 112),(R Z4452 u112 112),(R (R Z7658 u30 30) u88 88),(R (R Z829 u78 78) u112 112)⟩,⟨Z1654,(R (R Z5142 u78 78) u93 93),Z1654,Z1654⟩,⟨(R u49 Z2523 49),(R Z5751 u93 93),(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z186,Z3675,(R Z7002 u30 30),Z186⟩,⟨Z1031,Z4672,Z1031,Z1031⟩,⟨(R u109 Z1925 109),(R Z5265 u93 93),(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨(R u49 Z2700 49),Z6032,(R u49 Z2700 49),(R u49 Z2700 49)⟩⟩,⟨⟨Z354,Z3873,(R (R Z7297 u16 16) u92 92),Z354⟩,⟨(R (R Z1224 u23 23) u56 56),Z4873,(R (R Z1224 u23 23) u56 56),(R (R Z1224 u23 23) u56 56)⟩,⟨(R u109 (R u107 Z2139 107) 109),(R Z5392 u112 112),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨Z2976,(R Z6312 u92 92),Z2976,Z2976⟩⟩,⟨⟨(R u107 Z547 107),(R Z4186 u78 78),(R (R Z7444 u30 30) u92 92),(R u107 Z547 107)⟩,⟨(R Z1408 u92 92),(R Z5002 u93 93),(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨(R u45 Z2308 45),Z5616,(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨(R Z3262 u128 128),(R Z6540 u92 92),(R Z3262 u128 128),(R Z3262 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3545,(R Z6857 u104 104),(R u1 Z45 1)⟩,⟨Z922,(R Z4516 u93 93),(R (R Z7736 u30 30) u92 92),Z922⟩,⟨Z1755,(R Z5171 u78 78),Z1755,Z1755⟩,⟨(R u113 Z2555 113),Z5776,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3721,(R Z7119 u30 30),(R u65 Z226 65)⟩,⟨(R Z1093 u93 93),(R Z4708 u112 112),(R Z1093 u93 93),(R Z1093 u93 93)⟩,⟨Z1964,(R Z5298 u112 112),Z1964,Z1964⟩,⟨(R u120 Z2764 120),Z6076,(R u120 Z2764 120),(R u120 Z2764 120)⟩⟩,⟨⟨Z381,Z3988,(R Z7327 u16 16),Z381⟩,⟨Z1304,(R Z4911 u78 78),Z1304,Z1304⟩,⟨Z2206,(R Z5438 u112 112),Z2206,Z2206⟩,⟨(R u43 Z3018 43),(R Z6368 u30 30),(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩,⟨⟨(R Z591 u16 16),Z4226,(R (R Z7502 u88 88) u92 92),(R Z591 u16 16)⟩,⟨Z1427,Z5033,Z1427,Z1427⟩,⟨(R u109 Z2325 109),(R Z5646 u112 112),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3322,(R Z6588 u30 30),Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3578,(R (R Z6922 u16 16) u92 92),(R u1 Z100 1)⟩,⟨Z960,Z4562,Z960,Z960⟩,⟨(R u107 Z1818 107),Z5199,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u113 Z2617 113),Z5815,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z272,Z3765,Z7189,Z272⟩,⟨Z1130,Z4783,Z1130,Z1130⟩,⟨Z1999,Z5326,Z1999,Z1999⟩,⟨(R u120 (R u87 Z2820 87) 120),Z6180,(R u120 (R u87 Z2820 87) 120),(R u120 (R u87 Z2820 87) 120)⟩⟩,⟨⟨Z460,Z4076,(R (R Z7354 u16 16) u92 92),Z460⟩,⟨Z1338,Z4939,Z1338,Z1338⟩,⟨(R u107 Z2233 107),Z5467,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z3067,Z6424,Z3067,Z3067⟩⟩,⟨⟨(R u45 Z634 45),(R Z4272 u93 93),(R Z7537 u30 30),(R u45 Z634 45)⟩,⟨Z1556,(R (R Z5068 u78 78) u112 112),Z1556,Z1556⟩,⟨Z2382,Z5686,Z2382,Z2382⟩,⟨Z3376,(R Z6715 u16 16),Z3376,Z3376⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3452,(R Z6783 u92 92),(R u1 Z9 1)⟩,⟨Z772,(R Z4350 u112 112),(R (R (R Z7643 u30 30) u88 88) u92 92),Z772⟩,⟨(R u87 Z1607 87),(R Z5117 u78 78),(R u87 Z1607 87),(R u87 Z1607 87)⟩,⟨(R u113 Z2509 113),(R Z5724 u93 93),(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z166,Z3641,(R (R Z6972 u88 88) u92 92),Z166⟩,⟨Z1001,Z4620,Z1001,Z1001⟩,⟨(R Z1885 u104 104),(R Z5247 u93 93),(R Z1885 u104 104),(R Z1885 u104 104)⟩,⟨Z2669,(R Z5918 u30 30),Z2669,Z2669⟩⟩,⟨⟨(R Z323 u23 23),Z3842,(R Z7257 u30 30),(R Z323 u23 23)⟩,⟨(R u87 Z1194 87),(R Z4838 u93 93),(R u87 Z1194 87),(R u87 Z1194 87)⟩,⟨Z2058,(R Z5372 u93 93),Z2058,Z2058⟩,⟨(R u113 Z2934 113),(R (R Z6260 u16 16) u30 30),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R Z507 u78 78),(R (R Z4148 u78 78) u93 93),Z7419,(R Z507 u78 78)⟩,⟨Z1367,Z4982,Z1367,Z1367⟩,⟨(R u107 Z2270 107),(R Z5593 u112 112),(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨(R u62 (R Z3183 u30 30) 62),(R Z6476 u88 88),(R u62 (R Z3183 u30 30) 62),(R u62 (R Z3183 u30 30) 62)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3496,(R Z6827 u88 88),(R u65 Z32 65)⟩,⟨(R u49 (R u1 Z850 1) 49),Z4468,(R Z7689 u92 92),(R u49 (R u1 Z850 1) 49)⟩,⟨(R (R (R Z1676 u88 88) u92 92) u128 128),(R Z5148 u78 78),(R (R (R Z1676 u88 88) u92 92) u128 128),(R (R (R Z1676 u88 88) u92 92) u128 128)⟩,⟨(R u49 Z2527 49),(R Z5756 u112 112),(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z190,Z3683,(R Z7006 u30 30),Z190⟩,⟨(R (R Z1040 u88 88) u92 92),Z4684,(R (R Z1040 u88 88) u92 92),(R (R Z1040 u88 88) u92 92)⟩,⟨Z1943,Z5271,Z1943,Z1943⟩,⟨(R u113 Z2718 113),(R Z6040 u16 16),(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨Z360,Z3877,(R Z7303 u16 16),Z360⟩,⟨Z1254,Z4882,Z1254,Z1254⟩,⟨Z2175,Z5400,Z2175,Z2175⟩,⟨Z2988,Z6324,Z2988,Z2988⟩⟩,⟨⟨(R u107 Z556 107),Z4194,(R Z7449 u92 92),(R u107 Z556 107)⟩,⟨Z1412,(R Z5009 u93 93),Z1412,Z1412⟩,⟨(R u45 Z2312 45),Z5626,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R u64 (R u62 Z3268 62) 64),(R Z6552 u92 92),(R u64 (R u62 Z3268 62) 64),(R u64 (R u62 Z3268 62) 64)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3550,(R Z6871 u104 104),(R u65 Z65 65)⟩,⟨Z927,(R Z4530 u93 93),(R Z7761 u92 92),Z927⟩,⟨Z1775,(R Z5177 u78 78),Z1775,Z1775⟩,⟨(R u49 Z2576 49),Z5787,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R u65 Z237 65),Z3735,(R (R Z7139 u30 30) u104 104),(R u65 Z237 65)⟩,⟨Z1099,(R Z4746 u112 112),Z1099,Z1099⟩,⟨Z1979,(R Z5306 u112 112),Z1979,Z1979⟩,⟨(R u120 Z2776 120),Z6092,(R u120 Z2776 120),(R u120 Z2776 120)⟩⟩,⟨⟨(R (R Z402 u88 88) u104 104),(R Z4006 u93 93),(R (R Z7332 u16 16) u88 88),(R (R Z402 u88 88) u104 104)⟩,⟨Z1309,(R Z4920 u78 78),Z1309,Z1309⟩,⟨(R u43 Z2214 43),Z5448,(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨(R u107 Z3033 107),Z6388,(R u107 Z3033 107),(R u107 Z3033 107)⟩⟩,⟨⟨Z604,Z4242,(R Z7507 u88 88),Z604⟩,⟨Z1431,Z5041,Z1431,Z1431⟩,⟨(R u45 Z2330 45),(R Z5660 u93 93),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3326,Z6612,Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3585,(R Z6927 u16 16),(R u65 Z118 65)⟩,⟨Z971,(R Z4569 u112 112),Z971,Z971⟩,⟨Z1833,Z5207,Z1833,Z1833⟩,⟨Z2648,Z5825,Z2648,Z2648⟩⟩,⟨⟨Z285,Z3794,(R Z7193 u30 30),Z285⟩,⟨Z1140,Z4792,Z1140,Z1140⟩,⟨Z2012,Z5343,Z2012,Z2012⟩,⟨(R u87 Z2828 87),(R Z6196 u92 92),(R u87 Z2828 87),(R u87 Z2828 87)⟩⟩,⟨⟨Z471,(R Z4102 u112 112),(R (R Z7362 u16 16) u30 30),Z471⟩,⟨Z1342,Z4943,Z1342,Z1342⟩,⟨(R u107 Z2237 107),(R Z5476 u112 112),(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨Z3092,Z6436,Z3092,Z3092⟩⟩,⟨⟨Z676,Z4284,(R Z7574 u88 88),Z676⟩,⟨Z1572,(R Z5075 u78 78),Z1572,Z1572⟩,⟨(R u45 (R u43 Z2395 43) 45),(R Z5693 u112 112),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,⟨Z3392,(R Z6725 u104 104),Z3392,Z3392⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3458,(R Z6797 u30 30),(R u65 Z20 65)⟩,⟨Z776,Z4360,(R (R Z7648 u88 88) u92 92),Z776⟩,⟨Z1617,(R Z5124 u78 78),Z1617,Z1617⟩,⟨(R u113 Z2513 113),(R (R Z5733 u93 93) u112 112),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z175,Z3656,(R Z6983 u30 30),Z175⟩,⟨Z1005,(R Z4632 u112 112),Z1005,Z1005⟩,⟨(R Z1889 u104 104),Z5255,(R Z1889 u104 104),(R Z1889 u104 104)⟩,⟨Z2674,Z5972,Z2674,Z2674⟩⟩,⟨⟨(R u87 Z334 87),Z3849,(R Z7261 u30 30),(R u87 Z334 87)⟩,⟨(R (R u87 Z1198 87) u88 88),(R (R Z4854 u93 93) u112 112),(R (R u87 Z1198 87) u88 88),(R (R u87 Z1198 87) u88 88)⟩,⟨Z2067,Z5379,Z2067,Z2067⟩,⟨(R u62 Z2952 62),(R (R Z6272 u16 16) u104 104),(R u62 Z2952 62),(R u62 Z2952 62)⟩⟩,⟨⟨Z512,(R Z4158 u78 78),(R Z7426 u88 88),Z512⟩,⟨Z1382,(R Z4986 u112 112),Z1382,Z1382⟩,⟨(R u107 Z2277 107),(R (R Z5603 u93 93) u112 112),(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨(R u64 Z3220 64),(R Z6496 u92 92),(R u64 Z3220 64),(R u64 Z3220 64)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3503,(R (R Z6842 u92 92) u104 104),(R u1 Z37 1)⟩,⟨(R u113 (R u65 Z876 65) 113),Z4480,(R Z7698 u30 30),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u49 (R u1 Z1697 1) 49),(R Z5154 u78 78),(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,⟨(R u49 Z2531 49),Z5762,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z194,Z3707,(R Z7060 u16 16),Z194⟩,⟨Z1051,Z4692,Z1051,Z1051⟩,⟨Z1949,(R Z5280 u112 112),Z1949,Z1949⟩,⟨(R u113 Z2726 113),(R Z6053 u88 88),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z369,Z3881,(R (R Z7311 u16 16) u30 30),Z369⟩,⟨Z1276,Z4891,Z1276,Z1276⟩,⟨Z2195,Z5407,Z2195,Z2195⟩,⟨(R Z2995 u126 126),Z6340,(R Z2995 u126 126),(R Z2995 u126 126)⟩⟩,⟨⟨Z565,Z4208,(R (R Z7455 u30 30) u104 104),Z565⟩,⟨Z1417,(R Z5016 u112 112),Z1417,Z1417⟩,⟨(R u109 Z2316 109),Z5632,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R u64 (R u62 Z3277 62) 64),(R Z6560 u92 92),(R u64 (R u62 Z3277 62) 64),(R u64 (R u62 Z3277 62) 64)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3563,(R Z6895 u104 104),(R u65 Z69 65)⟩,⟨Z933,(R Z4542 u93 93),(R (R Z7776 u30 30) u104 104),Z933⟩,⟨Z1781,(R (R Z5184 u78 78) u112 112),Z1781,Z1781⟩,⟨(R u113 Z2602 113),(R Z5797 u112 112),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z249,Z3756,Z7150,Z249⟩,⟨Z1107,(R Z4758 u78 78),Z1107,Z1107⟩,⟨Z1989,(R Z5316 u93 93),Z1989,Z1989⟩,⟨Z2804,Z6118,Z2804,Z2804⟩⟩,⟨⟨Z406,(R Z4030 u112 112),(R (R (R Z7337 u16 16) u88 88) u104 104),Z406⟩,⟨Z1316,Z4925,Z1316,Z1316⟩,⟨(R u43 Z2224 43),(R Z5454 u93 93),(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨(R u107 Z3042 107),Z6406,(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨(R Z614 u92 92),Z4254,(R Z7523 u92 92),(R Z614 u92 92)⟩,⟨Z1435,(R Z5048 u112 112),Z1435,Z1435⟩,⟨(R u45 Z2334 45),(R Z5667 u112 112),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3351,Z6640,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3595,(R Z6934 u88 88),(R u65 Z130 65)⟩,⟨Z989,Z4578,Z989,Z989⟩,⟨Z1850,Z5212,Z1850,Z1850⟩,⟨Z2652,Z5836,Z2652,Z2652⟩⟩,⟨⟨(R Z294 u78 78),Z3800,(R Z7215 u88 88),(R Z294 u78 78)⟩,⟨(R Z1144 u88 88),Z4798,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z2021,Z5349,Z2021,Z2021⟩,⟨(R (R u120 (R Z2887 u104 104) 120) u128 128),Z6220,(R (R u120 (R Z2887 u104 104) 120) u128 128),(R (R u120 (R Z2887 u104 104) 120) u128 128)⟩⟩,⟨⟨Z477,Z4120,(R (R Z7368 u16 16) u30 30),Z477⟩,⟨Z1352,Z4951,Z1352,Z1352⟩,⟨(R u107 Z2241 107),Z5485,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R Z3102 u92 92),(R Z6449 u88 88),(R Z3102 u92 92),(R Z3102 u92 92)⟩⟩,⟨⟨(R (R Z695 u16 16) u30 30),Z4304,(R Z7592 u92 92),(R (R Z695 u16 16) u30 30)⟩,⟨Z1578,(R Z5085 u78 78),Z1578,Z1578⟩,⟨(R Z2457 u16 16),(R Z5701 u112 112),(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨Z3405,(R Z6752 u88 88),Z3405,Z3405⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3464,(R Z6812 u104 104),(R u65 Z24 65)⟩,⟨Z820,Z4430,(R (R (R Z7654 u30 30) u88 88) u104 104),Z820⟩,⟨Z1630,(R (R Z5133 u78 78) u112 112),Z1630,Z1630⟩,⟨(R u113 Z2519 113),(R Z5740 u93 93),(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z181,Z3670,(R Z6996 u92 92),Z181⟩,⟨Z1009,(R Z4654 u112 112),Z1009,Z1009⟩,⟨(R u45 Z1905 45),(R Z5260 u93 93),(R u45 Z1905 45),(R u45 Z1905 45)⟩,⟨(R u49 Z2687 49),(R Z5996 u30 30),(R u49 Z2687 49),(R u49 Z2687 49)⟩⟩,⟨⟨(R u87 Z343 87),Z3860,Z7285,(R u87 Z343 87)⟩,⟨Z1215,(R Z4863 u112 112),Z1215,Z1215⟩,⟨(R u45 (R u43 Z2113 43) 45),Z5384,(R u45 (R u43 Z2113 43) 45),(R u45 (R u43 Z2113 43) 45)⟩,⟨(R u62 Z2963 62),Z6298,(R u62 Z2963 62),(R u62 Z2963 62)⟩⟩,⟨⟨(R u43 Z530 43),(R (R Z4170 u78 78) u112 112),(R Z7432 u88 88),(R u43 Z530 43)⟩,⟨Z1397,Z4996,Z1397,Z1397⟩,⟨(R u45 Z2300 45),Z5609,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z3255,Z6508,Z3255,Z3255⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3519,(R (R Z6850 u30 30) u104 104),(R u1 Z41 1)⟩,⟨Z906,Z4504,Z7710,Z906⟩,⟨Z1731,(R Z5162 u78 78),Z1731,Z1731⟩,⟨(R u113 Z2551 113),(R Z5769 u112 112),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R u1 Z206 1),Z3713,(R Z7086 u30 30),(R u1 Z206 1)⟩,⟨(R Z1065 u23 23),(R Z4700 u112 112),(R Z1065 u23 23),(R Z1065 u23 23)⟩,⟨Z1957,Z5289,Z1957,Z1957⟩,⟨(R u62 Z2752 62),(R Z6066 u30 30),(R u62 Z2752 62),(R u62 Z2752 62)⟩⟩,⟨⟨(R Z377 u16 16),Z3886,(R (R Z7322 u16 16) u92 92),(R Z377 u16 16)⟩,⟨Z1284,Z4902,Z1284,Z1284⟩,⟨Z2202,Z5431,Z2202,Z2202⟩,⟨Z2999,(R Z6364 u92 92),Z2999,Z2999⟩⟩,⟨⟨(R Z587 u16 16),Z4216,(R Z7459 u30 30),(R Z587 u16 16)⟩,⟨Z1422,(R Z5024 u112 112),Z1422,Z1422⟩,⟨(R u109 Z2321 109),(R Z5638 u112 112),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3318,(R Z6576 u30 30),Z3318,Z3318⟩⟩⟩,⟨⟨⟨Z88,Z3570,(R Z6917 u16 16),Z88⟩,⟨Z956,Z4554,(R (R Z7783 u30 30) u104 104),Z956⟩,⟨(R u43 Z1792 43),Z5195,(R u43 Z1792 43),(R u43 Z1792 43)⟩,⟨(R u113 Z2612 113),Z5804,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z263,Z3761,(R (R Z7179 u16 16) u30 30),Z263⟩,⟨Z1126,Z4771,Z1126,Z1126⟩,⟨(R Z1993 u104 104),Z5320,(R Z1993 u104 104),(R Z1993 u104 104)⟩,⟨(R u120 Z2815 120),(R Z6148 u104 104),(R u120 Z2815 120),(R u120 Z2815 120)⟩⟩,⟨⟨(R u65 Z437 65),Z4048,(R (R Z7341 u16 16) u88 88),(R u65 Z437 65)⟩,⟨Z1323,(R Z4932 u112 112),Z1323,Z1323⟩,⟨(R u107 Z2228 107),(R Z5463 u93 93),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z3052,(R Z6416 u30 30),Z3052,Z3052⟩⟩,⟨⟨Z618,Z4264,(R (R Z7533 u30 30) u104 104),Z618⟩,⟨(R Z1489 u30 30),(R Z5058 u78 78),(R Z1489 u30 30),(R Z1489 u30 30)⟩,⟨(R u45 Z2338 45),Z5677,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3359,Z6676,Z3359,Z3359⟩⟩⟩,⟨⟨⟨Z158,Z3614,Z6942,Z158⟩,⟨Z993,Z4587,Z993,Z993⟩,⟨Z1859,Z5219,Z1859,Z1859⟩,⟨(R u120 Z2660 120),(R Z5844 u112 112),(R u120 Z2660 120),(R u120 Z2660 120)⟩⟩,⟨⟨(R Z298 u78 78),Z3816,(R (R Z7229 u30 30) u88 88),(R Z298 u78 78)⟩,⟨(R u87 Z1186 87),Z4805,(R u87 Z1186 87),(R u87 Z1186 87)⟩,⟨(R Z2046 u104 104),Z5357,(R Z2046 u104 104),(R Z2046 u104 104)⟩,⟨(R (R u120 (R (R Z2891 u88 88) u104 104) 120) u128 128),(R Z6244 u16 16),(R (R u120 (R (R Z2891 u88 88) u104 104) 120) u128 128),(R (R u120 (R (R Z2891 u88 88) u104 104) 120) u128 128)⟩⟩,⟨⟨Z488,(R Z4130 u78 78),(R Z7401 u92 92),Z488⟩,⟨(R Z1356 u92 92),Z4956,(R Z1356 u92 92),(R Z1356 u92 92)⟩,⟨(R u43 Z2245 43),Z5493,(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨(R u62 (R u45 Z3108 45) 62),(R (R Z6458 u30 30) u88 88),(R u62 (R u45 Z3108 45) 62),(R u62 (R u45 Z3108 45) 62)⟩⟩,⟨⟨(R Z746 u16 16),Z4324,(R Z7600 u30 30),(R Z746 u16 16)⟩,⟨Z1585,(R (R Z5091 u78 78) u93 93),Z1585,Z1585⟩,⟨(R u49 Z2495 49),(R Z5710 u93 93),(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3420,Z6760,Z3420,Z3420⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3437,(R (R Z6773 u16 16) u104 104),(R u1 Z5 1)⟩,⟨Z752,Z4346,Z7628,Z752⟩,⟨Z1604,(R (R Z5097 u78 78) u112 112),Z1604,Z1604⟩,⟨(R u113 Z2506 113),(R Z5718 u93 93),(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z163,Z3635,(R Z6962 u30 30),Z163⟩,⟨Z998,(R Z4604 u112 112),Z998,Z998⟩,⟨Z1879,(R Z5242 u112 112),Z1879,Z1879⟩,⟨(R u120 Z2666 120),Z5861,(R u120 Z2666 120),(R u120 Z2666 120)⟩⟩,⟨⟨Z315,Z3823,(R (R Z7248 u30 30) u92 92),Z315⟩,⟨(R u87 Z1191 87),(R Z4833 u112 112),(R u87 Z1191 87),(R u87 Z1191 87)⟩,⟨Z2053,(R Z5367 u93 93),Z2053,Z2053⟩,⟨(R u113 Z2924 113),(R (R Z6257 u16 16) u30 30),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨Z501,(R Z4142 u78 78),(R Z7413 u92 92),Z501⟩,⟨Z1362,Z4963,Z1362,Z1362⟩,⟨(R u43 Z2250 43),(R Z5502 u112 112),(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨(R (R Z3153 u93 93) u126 126),(R Z6466 u88 88),(R (R Z3153 u93 93) u126 126),(R (R Z3153 u93 93) u126 126)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3491,(R Z6824 u88 88),(R u65 Z29 65)⟩,⟨(R u49 (R u1 Z840 1) 49),Z4458,(R Z7663 u88 88),(R u49 (R u1 Z840 1) 49)⟩,⟨(R (R Z1672 u88 88) u92 92),(R (R (R Z5143 u78 78) u93 93) u112 112),(R (R Z1672 u88 88) u92 92),(R (R Z1672 u88 88) u92 92)⟩,⟨(R u49 Z2524 49),Z5753,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z187,Z3679,(R (R Z7003 u30 30) u104 104),Z187⟩,⟨(R (R Z1036 u88 88) u92 92),(R Z4674 u112 112),(R (R Z1036 u88 88) u92 92),(R (R Z1036 u88 88) u92 92)⟩,⟨(R u109 Z1930 109),(R Z5267 u93 93),(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R u113 Z2708 113),Z6036,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z356,Z3874,(R (R Z7298 u16 16) u30 30),Z356⟩,⟨(R (R Z1225 u23 23) u56 56),Z4875,(R (R Z1225 u23 23) u56 56),(R (R Z1225 u23 23) u56 56)⟩,⟨(R u109 (R u107 Z2140 107) 109),Z5394,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨Z2982,(R Z6314 u30 30),Z2982,Z2982⟩⟩,⟨⟨(R u107 Z548 107),(R Z4188 u78 78),(R Z7445 u92 92),(R u107 Z548 107)⟩,⟨(R Z1409 u92 92),(R Z5004 u93 93),(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨(R u45 Z2309 45),(R Z5620 u112 112),(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨Z3263,(R Z6544 u92 92),Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3546,(R Z6863 u104 104),(R u65 Z62 65)⟩,⟨Z923,(R Z4520 u93 93),(R (R Z7737 u30 30) u92 92),Z923⟩,⟨Z1756,(R Z5172 u78 78),Z1756,Z1756⟩,⟨(R u113 Z2556 113),Z5778,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3722,(R (R Z7128 u30 30) u92 92),(R u65 Z227 65)⟩,⟨Z1095,Z4726,Z1095,Z1095⟩,⟨Z1965,Z5300,Z1965,Z1965⟩,⟨Z2770,(R Z6080 u104 104),Z2770,Z2770⟩⟩,⟨⟨Z384,Z3998,(R Z7328 u16 16),Z384⟩,⟨(R Z1305 u93 93),(R Z4915 u78 78),(R Z1305 u93 93),(R Z1305 u93 93)⟩,⟨(R u43 Z2210 43),Z5442,(R u43 Z2210 43),(R u43 Z2210 43)⟩,⟨(R u43 Z3019 43),Z6372,(R u43 Z3019 43),(R u43 Z3019 43)⟩⟩,⟨⟨Z592,Z4232,(R (R Z7503 u30 30) u88 88),Z592⟩,⟨Z1428,Z5035,Z1428,Z1428⟩,⟨(R u109 Z2326 109),Z5651,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3323,(R Z6592 u30 30),Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3581,(R (R Z6923 u16 16) u30 30),(R u65 Z115 65)⟩,⟨(R u87 Z967 87),Z4564,(R u87 Z967 87),(R u87 Z967 87)⟩,⟨(R u107 Z1819 107),Z5202,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨Z2626,(R Z5818 u112 112),Z2626,Z2626⟩⟩,⟨⟨Z276,Z3769,(R Z7190 u88 88),Z276⟩,⟨Z1131,Z4786,Z1131,Z1131⟩,⟨Z2000,Z5340,Z2000,Z2000⟩,⟨(R u120 Z2821 120),Z6182,(R u120 Z2821 120),(R u120 Z2821 120)⟩⟩,⟨⟨Z463,(R Z4080 u93 93),(R (R (R Z7356 u16 16) u92 92) u104 104),Z463⟩,⟨Z1339,Z4940,Z1339,Z1339⟩,⟨(R u107 Z2234 107),(R Z5468 u112 112),(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R u64 Z3070 64),(R Z6426 u104 104),(R u64 Z3070 64),(R u64 Z3070 64)⟩⟩,⟨⟨(R u109 Z657 109),Z4274,(R (R Z7568 u88 88) u92 92),(R u109 Z657 109)⟩,⟨(R (R (R Z1568 u78 78) u93 93) u126 126),(R Z5070 u78 78),(R (R (R Z1568 u78 78) u93 93) u126 126),(R (R (R Z1568 u78 78) u93 93) u126 126)⟩,⟨(R u45 (R u43 Z2383 43) 45),(R Z5688 u112 112),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,⟨Z3378,(R Z6719 u88 88),Z3378,Z3378⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3454,(R Z6784 u30 30),(R u1 Z14 1)⟩,⟨Z773,(R Z4351 u112 112),(R (R Z7644 u88 88) u92 92),Z773⟩,⟨Z1608,(R Z5120 u78 78),Z1608,Z1608⟩,⟨(R u113 Z2510 113),(R (R Z5727 u93 93) u112 112),(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z167,Z3652,(R (R Z6973 u30 30) u88 88),Z167⟩,⟨Z1002,Z4626,Z1002,Z1002⟩,⟨(R Z1886 u104 104),Z5248,(R Z1886 u104 104),(R Z1886 u104 104)⟩,⟨(R u120 Z2671 120),Z5956,(R u120 Z2671 120),(R u120 Z2671 120)⟩⟩,⟨⟨Z328,Z3843,(R Z7258 u30 30),Z328⟩,⟨(R (R u87 Z1195 87) u88 88),(R Z4844 u112 112),(R (R u87 Z1195 87) u88 88),(R (R u87 Z1195 87) u88 88)⟩,⟨Z2060,Z5373,Z2060,Z2060⟩,⟨(R u113 Z2937 113),(R Z6264 u16 16),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R Z508 u78 78),(R Z4150 u78 78),Z7421,(R Z508 u78 78)⟩,⟨Z1368,Z4983,Z1368,Z1368⟩,⟨(R u107 Z2271 107),Z5595,(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨Z3211,(R Z6480 u88 88),Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3498,(R Z6833 u104 104),(R u65 Z34 65)⟩,⟨(R u113 (R u65 Z866 65) 113),(R Z4472 u93 93),(R Z7692 u92 92),(R u113 (R u65 Z866 65) 113)⟩,⟨(R (R (R Z1677 u88 88) u92 92) u128 128),(R Z5149 u78 78),(R (R (R Z1677 u88 88) u92 92) u128 128),(R (R (R Z1677 u88 88) u92 92) u128 128)⟩,⟨(R u49 Z2528 49),Z5758,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z191,Z3684,(R Z7007 u30 30),Z191⟩,⟨(R (R Z1041 u88 88) u92 92),Z4689,(R (R Z1041 u88 88) u92 92),(R (R Z1041 u88 88) u92 92)⟩,⟨Z1944,(R Z5272 u112 112),Z1944,Z1944⟩,⟨(R u113 Z2719 113),Z6044,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z363,Z3878,(R Z7307 u16 16),Z363⟩,⟨Z1255,(R Z4884 u112 112),Z1255,Z1255⟩,⟨Z2176,Z5402,Z2176,Z2176⟩,⟨Z2992,(R Z6328 u104 104),Z2992,Z2992⟩⟩,⟨⟨(R u107 Z557 107),Z4196,(R Z7451 u92 92),(R u107 Z557 107)⟩,⟨Z1414,(R Z5011 u93 93),Z1414,Z1414⟩,⟨(R u109 Z2313 109),(R Z5627 u112 112),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R u64 Z3270 64),(R Z6553 u92 92),(R u64 Z3270 64),(R u64 Z3270 64)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3553,(R Z6872 u104 104),(R u65 Z66 65)⟩,⟨Z930,(R Z4532 u93 93),(R Z7769 u30 30),Z930⟩,⟨Z1778,(R (R Z5178 u78 78) u112 112),Z1778,Z1778⟩,⟨(R u49 Z2579 49),(R Z5791 u112 112),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R u65 Z239 65),Z3737,(R Z7140 u30 30),(R u65 Z239 65)⟩,⟨Z1101,Z4748,Z1101,Z1101⟩,⟨Z1986,Z5311,Z1986,Z1986⟩,⟨(R Z2785 u126 126),Z6096,(R Z2785 u126 126),(R Z2785 u126 126)⟩⟩,⟨⟨(R (R Z403 u88 88) u104 104),(R Z4008 u93 93),(R (R (R Z7333 u16 16) u88 88) u92 92),(R (R Z403 u88 88) u104 104)⟩,⟨Z1310,Z4921,Z1310,Z1310⟩,⟨(R u43 Z2216 43),(R Z5449 u112 112),(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨(R u107 Z3035 107),Z6396,(R u107 Z3035 107),(R u107 Z3035 107)⟩⟩,⟨⟨Z609,Z4244,(R Z7512 u92 92),Z609⟩,⟨Z1432,(R Z5042 u112 112),Z1432,Z1432⟩,⟨(R u45 Z2331 45),(R Z5662 u93 93),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3327,Z6616,Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3589,(R Z6928 u16 16),(R u65 Z126 65)⟩,⟨(R u87 Z979 87),(R Z4570 u112 112),(R u87 Z979 87),(R u87 Z979 87)⟩,⟨Z1837,Z5209,Z1837,Z1837⟩,⟨(R Z2649 u56 56),Z5827,(R Z2649 u56 56),(R Z2649 u56 56)⟩⟩,⟨⟨Z286,Z3795,Z7198,Z286⟩,⟨Z1141,Z4793,Z1141,Z1141⟩,⟨Z2017,Z5345,Z2017,Z2017⟩,⟨(R u87 Z2831 87),(R Z6200 u30 30),(R u87 Z2831 87),(R u87 Z2831 87)⟩⟩,⟨⟨Z472,(R Z4104 u112 112),(R (R Z7363 u16 16) u30 30),Z472⟩,⟨Z1343,Z4944,Z1343,Z1343⟩,⟨(R u107 Z2238 107),Z5478,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R Z3099 u128 128),Z6438,(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩,⟨⟨(R (R Z692 u16 16) u30 30),(R Z4294 u112 112),(R Z7576 u88 88),(R (R Z692 u16 16) u30 30)⟩,⟨Z1573,(R Z5076 u78 78),Z1573,Z1573⟩,⟨(R u109 (R u107 Z2419 107) 109),Z5695,(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,⟨Z3393,(R Z6739 u30 30),Z3393,Z3393⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3460,(R Z6800 u104 104),(R u65 Z21 65)⟩,⟨Z808,Z4366,(R (R Z7650 u88 88) u92 92),Z808⟩,⟨(R u87 Z1618 87),(R Z5126 u78 78),(R u87 Z1618 87),(R u87 Z1618 87)⟩,⟨(R u113 Z2515 113),(R Z5735 u93 93),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z176,Z3661,Z6984,Z176⟩,⟨Z1006,Z4638,Z1006,Z1006⟩,⟨Z1890,Z5257,Z1890,Z1890⟩,⟨Z2678,Z5978,Z2678,Z2678⟩⟩,⟨⟨Z335,Z3854,(R Z7262 u30 30),Z335⟩,⟨(R (R u87 Z1199 87) u88 88),(R Z4856 u93 93),(R (R u87 Z1199 87) u88 88),(R (R u87 Z1199 87) u88 88)⟩,⟨(R Z2072 u56 56),Z5381,(R Z2072 u56 56),(R Z2072 u56 56)⟩,⟨(R u62 Z2958 62),(R Z6280 u16 16),(R u62 Z2958 62),(R u62 Z2958 62)⟩⟩,⟨⟨(R u43 Z519 43),(R Z4166 u78 78),(R (R Z7428 u88 88) u104 104),(R u43 Z519 43)⟩,⟨Z1383,Z4988,Z1383,Z1383⟩,⟨(R u107 Z2278 107),(R Z5605 u93 93),(R u107 Z2278 107),(R u107 Z2278 107)⟩,⟨Z3237,(R Z6500 u30 30),Z3237,Z3237⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3505,(R Z6843 u92 92),(R u1 Z38 1)⟩,⟨Z883,(R Z4494 u112 112),(R Z7700 u30 30),Z883⟩,⟨(R u113 (R u65 Z1714 65) 113),(R Z5156 u78 78),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u49 Z2532 49),(R Z5763 u112 112),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R u1 Z195 1),Z3708,(R (R Z7062 u16 16) u104 104),(R u1 Z195 1)⟩,⟨Z1062,(R Z4697 u112 112),Z1062,Z1062⟩,⟨Z1953,Z5282,Z1953,Z1953⟩,⟨Z2731,(R Z6056 u88 88),Z2731,Z2731⟩⟩,⟨⟨Z372,Z3882,(R (R Z7314 u16 16) u104 104),Z372⟩,⟨Z1278,Z4893,Z1278,Z1278⟩,⟨Z2196,(R Z5409 u112 112),Z2196,Z2196⟩,⟨Z2996,Z6344,Z2996,Z2996⟩⟩,⟨⟨Z568,(R Z4210 u93 93),(R Z7456 u30 30),Z568⟩,⟨Z1418,Z5018,Z1418,Z1418⟩,⟨(R u109 Z2317 109),(R Z5633 u112 112),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R u64 (R u62 Z3280 62) 64),(R Z6564 u92 92),(R u64 (R u62 Z3280 62) 64),(R u64 (R u62 Z3280 62) 64)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3564,(R Z6901 u16 16),(R u65 Z70 65)⟩,⟨Z934,(R Z4544 u93 93),(R Z7777 u30 30),Z934⟩,⟨Z1782,(R (R Z5186 u78 78) u112 112),Z1782,Z1782⟩,⟨(R u113 Z2603 113),Z5799,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z258,Z3758,(R Z7152 u104 104),Z258⟩,⟨Z1108,(R (R Z4763 u78 78) u112 112),Z1108,Z1108⟩,⟨(R Z1990 u104 104),Z5317,(R Z1990 u104 104),(R Z1990 u104 104)⟩,⟨(R (R Z2809 u23 23) u56 56),(R Z6124 u88 88),(R (R Z2809 u23 23) u56 56),(R (R Z2809 u23 23) u56 56)⟩⟩,⟨⟨(R u1 Z414 1),(R Z4032 u112 112),(R (R Z7338 u16 16) u88 88),(R u1 Z414 1)⟩,⟨Z1317,(R Z4926 u93 93),Z1317,Z1317⟩,⟨(R u43 Z2225 43),(R Z5458 u93 93),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨(R u107 Z3044 107),(R Z6410 u92 92),(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩,⟨⟨(R Z615 u92 92),Z4256,(R (R Z7525 u92 92) u104 104),(R Z615 u92 92)⟩,⟨Z1437,(R Z5050 u112 112),Z1437,Z1437⟩,⟨(R u62 (R u45 Z2335 45) 62),Z5669,(R u62 (R u45 Z2335 45) 62),(R u62 (R u45 Z2335 45) 62)⟩,⟨Z3352,Z6648,Z3352,Z3352⟩⟩⟩,⟨⟨⟨Z141,Z3610,(R Z6936 u92 92),Z141⟩,⟨Z990,Z4580,Z990,Z990⟩,⟨Z1853,Z5213,Z1853,Z1853⟩,⟨(R Z2653 u56 56),(R Z5838 u112 112),(R Z2653 u56 56),(R Z2653 u56 56)⟩⟩,⟨⟨(R Z295 u78 78),Z3810,(R Z7218 u30 30),(R Z295 u78 78)⟩,⟨(R Z1145 u88 88),Z4800,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z2041,Z5351,Z2041,Z2041⟩,⟨(R (R u120 (R Z2888 u88 88) 120) u128 128),(R Z6236 u16 16),(R (R u120 (R Z2888 u88 88) 120) u128 128),(R (R u120 (R Z2888 u88 88) 120) u128 128)⟩⟩,⟨⟨Z478,(R Z4122 u78 78),(R (R Z7377 u16 16) u104 104),Z478⟩,⟨Z1353,Z4953,Z1353,Z1353⟩,⟨Z2242,Z5487,Z2242,Z2242⟩,⟨(R (R Z3103 u92 92) u128 128),(R Z6452 u88 88),(R (R Z3103 u92 92) u128 128),(R (R Z3103 u92 92) u128 128)⟩⟩,⟨⟨(R Z696 u30 30),Z4310,(R Z7593 u92 92),(R Z696 u30 30)⟩,⟨Z1579,(R Z5087 u78 78),Z1579,Z1579⟩,⟨(R u49 Z2490 49),Z5706,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3412,(R Z6754 u92 92),Z3412,Z3412⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3465,(R (R Z6819 u88 88) u92 92),(R u65 Z25 65)⟩,⟨(R (R Z825 u78 78) u112 112),Z4432,(R (R Z7655 u30 30) u88 88),(R (R Z825 u78 78) u112 112)⟩,⟨(R u64 Z1634 64),(R Z5135 u78 78),(R u64 Z1634 64),(R u64 Z1634 64)⟩,⟨(R u113 Z2520 113),(R Z5742 u93 93),(R u113 Z2520 113),(R u113 Z2520 113)⟩⟩,⟨⟨Z182,Z3671,(R Z6997 u92 92),Z182⟩,⟨Z1018,(R Z4656 u112 112),Z1018,Z1018⟩,⟨Z1913,(R Z5261 u93 93),Z1913,Z1913⟩,⟨(R u49 Z2688 49),Z6000,(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨(R u87 Z346 87),Z3861,(R Z7293 u16 16),(R u87 Z346 87)⟩,⟨Z1218,Z4865,Z1218,Z1218⟩,⟨(R u45 (R u43 Z2114 43) 45),(R Z5385 u112 112),(R u45 (R u43 Z2114 43) 45),(R u45 (R u43 Z2114 43) 45)⟩,⟨(R u62 Z2965 62),Z6300,(R u62 Z2965 62),(R u62 Z2965 62)⟩⟩,⟨⟨(R u43 Z531 43),(R (R Z4172 u78 78) u112 112),(R Z7434 u92 92),(R u43 Z531 43)⟩,⟨Z1403,(R Z4997 u112 112),Z1403,Z1403⟩,⟨(R u45 Z2301 45),Z5611,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R Z3258 u128 128),Z6520,(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3521,(R Z6851 u30 30),(R u1 Z42 1)⟩,⟨Z907,Z4510,(R (R Z7733 u30 30) u92 92),Z907⟩,⟨Z1742,(R Z5164 u78 78),Z1742,Z1742⟩,⟨(R u113 Z2552 113),Z5771,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R u1 Z213 1),Z3715,Z7087,(R u1 Z213 1)⟩,⟨(R u87 Z1071 87),(R Z4705 u112 112),(R u87 Z1071 87),(R u87 Z1071 87)⟩,⟨Z1959,Z5291,Z1959,Z1959⟩,⟨(R u62 Z2754 62),(R Z6068 u30 30),(R u62 Z2754 62),(R u62 Z2754 62)⟩⟩,⟨⟨(R Z378 u16 16),(R Z3980 u78 78),(R (R Z7323 u16 16) u30 30),(R Z378 u16 16)⟩,⟨Z1296,(R Z4906 u78 78),Z1296,Z1296⟩,⟨Z2203,Z5433,Z2203,Z2203⟩,⟨(R u43 Z3005 43),(R Z6365 u30 30),(R u43 Z3005 43),(R u43 Z3005 43)⟩⟩,⟨⟨(R Z588 u16 16),Z4218,Z7464,(R Z588 u16 16)⟩,⟨Z1423,Z5026,Z1423,Z1423⟩,⟨(R u109 Z2322 109),Z5640,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3319,(R (R Z6580 u30 30) u104 104),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3572,(R Z6919 u16 16),(R u1 Z89 1)⟩,⟨(R Z957 u23 23),Z4556,(R (R Z7784 u30 30) u104 104),(R Z957 u23 23)⟩,⟨(R u43 Z1793 43),Z5196,(R u43 Z1793 43),(R u43 Z1793 43)⟩,⟨(R u113 Z2613 113),Z5806,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z267,Z3762,(R (R Z7182 u16 16) u104 104),Z267⟩,⟨Z1127,(R Z4773 u93 93),Z1127,Z1127⟩,⟨Z1994,Z5321,Z1994,Z1994⟩,⟨(R u120 Z2816 120),Z6156,(R u120 Z2816 120),(R u120 Z2816 120)⟩⟩,⟨⟨(R u65 Z440 65),Z4062,(R (R Z7343 u16 16) u92 92),(R u65 Z440 65)⟩,⟨Z1327,Z4934,Z1327,Z1327⟩,⟨(R u107 Z2229 107),Z5464,(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨Z3061,Z6418,Z3061,Z3061⟩⟩,⟨⟨(R u45 Z622 45),Z4266,(R Z7534 u30 30),(R u45 Z622 45)⟩,⟨(R Z1490 u30 30),(R Z5061 u78 78),(R Z1490 u30 30),(R Z1490 u30 30)⟩,⟨(R u62 (R u45 Z2339 45) 62),Z5679,(R u62 (R u45 Z2339 45) 62),(R u62 (R u45 Z2339 45) 62)⟩,⟨Z3372,Z6692,Z3372,Z3372⟩⟩⟩,⟨⟨⟨Z159,Z3615,(R Z6950 u30 30),Z159⟩,⟨Z994,Z4588,Z994,Z994⟩,⟨Z1861,Z5221,Z1861,Z1861⟩,⟨(R u120 Z2661 120),(R Z5846 u112 112),(R u120 Z2661 120),(R u120 Z2661 120)⟩⟩,⟨⟨(R Z299 u78 78),Z3817,(R Z7234 u88 88),(R Z299 u78 78)⟩,⟨(R u87 Z1187 87),(R Z4808 u112 112),(R u87 Z1187 87),(R u87 Z1187 87)⟩,⟨(R Z2047 u104 104),(R Z5358 u112 112),(R Z2047 u104 104),(R Z2047 u104 104)⟩,⟨(R (R u120 (R (R Z2892 u88 88) u104 104) 120) u128 128),(R (R Z6245 u16 16) u88 88),(R (R u120 (R (R Z2892 u88 88) u104 104) 120) u128 128),(R (R u120 (R (R Z2892 u88 88) u104 104) 120) u128 128)⟩⟩,⟨⟨Z489,(R Z4132 u78 78),(R Z7402 u30 30),Z489⟩,⟨(R Z1357 u92 92),Z4957,(R Z1357 u92 92),(R Z1357 u92 92)⟩,⟨(R u43 Z2246 43),(R Z5494 u112 112),(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨(R u62 (R u45 Z3115 45) 62),(R (R Z6460 u30 30) u88 88),(R u62 (R u45 Z3115 45) 62),(R u62 (R u45 Z3115 45) 62)⟩⟩,⟨⟨(R Z747 u16 16),(R Z4326 u93 93),(R Z7601 u30 30),(R Z747 u16 16)⟩,⟨Z1588,(R Z5092 u78 78),Z1588,Z1588⟩,⟨(R u49 Z2496 49),(R Z5711 u93 93),(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3432,Z6761,Z3432,Z3432⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3439,(R Z6775 u16 16),(R u1 Z6 1)⟩,⟨Z756,Z4348,(R (R Z7633 u88 88) u92 92),Z756⟩,⟨Z1605,(R Z5099 u78 78),Z1605,Z1605⟩,⟨(R u113 Z2507 113),(R (R Z5720 u93 93) u112 112),(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z164,Z3637,Z6963,Z164⟩,⟨Z999,Z4610,Z999,Z999⟩,⟨Z1883,Z5244,Z1883,Z1883⟩,⟨(R u120 Z2667 120),(R Z5867 u112 112),(R u120 Z2667 120),(R u120 Z2667 120)⟩⟩,⟨⟨Z318,Z3825,(R Z7252 u92 92),Z318⟩,⟨(R u87 Z1192 87),Z4835,(R u87 Z1192 87),(R u87 Z1192 87)⟩,⟨Z2054,(R (R Z5368 u93 93) u112 112),Z2054,Z2054⟩,⟨(R u113 Z2928 113),(R (R Z6258 u16 16) u30 30),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z505,(R Z4144 u78 78),(R Z7414 u30 30),Z505⟩,⟨Z1364,Z4965,Z1364,Z1364⟩,⟨(R u43 Z2251 43),Z5507,(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨(R u64 (R u62 Z3160 62) 64),(R Z6468 u88 88),(R u64 (R u62 Z3160 62) 64),(R u64 (R u62 Z3160 62) 64)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3493,(R Z6825 u88 88),(R u65 Z30 65)⟩,⟨(R u49 (R u1 Z846 1) 49),Z4460,(R Z7683 u88 88),(R u49 (R u1 Z846 1) 49)⟩,⟨(R (R (R Z1673 u88 88) u92 92) u128 128),(R (R Z5145 u78 78) u93 93),(R (R (R Z1673 u88 88) u92 92) u128 128),(R (R (R Z1673 u88 88) u92 92) u128 128)⟩,⟨(R u49 Z2525 49),Z5754,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z188,Z3680,(R Z7004 u30 30),Z188⟩,⟨(R (R Z1037 u88 88) u92 92),(R Z4676 u112 112),(R (R Z1037 u88 88) u92 92),(R (R Z1037 u88 88) u92 92)⟩,⟨(R u109 Z1931 109),Z5269,(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R u113 Z2713 113),(R Z6037 u16 16),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z357,Z3875,(R (R Z7301 u16 16) u104 104),Z357⟩,⟨(R (R Z1226 u23 23) u56 56),(R Z4878 u112 112),(R (R Z1226 u23 23) u56 56),(R (R Z1226 u23 23) u56 56)⟩,⟨(R u109 (R u107 Z2141 107) 109),Z5396,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨Z2986,(R Z6316 u30 30),Z2986,Z2986⟩⟩,⟨⟨(R u107 Z551 107),Z4190,(R (R Z7447 u92 92) u104 104),(R u107 Z551 107)⟩,⟨(R Z1410 u92 92),(R Z5006 u93 93),(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨(R u45 Z2310 45),Z5622,(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨(R u64 (R u62 Z3265 62) 64),(R (R Z6548 u92 92) u104 104),(R u64 (R u62 Z3265 62) 64),(R u64 (R u62 Z3265 62) 64)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3547,(R Z6869 u104 104),(R u65 Z63 65)⟩,⟨Z924,(R Z4524 u93 93),(R (R Z7739 u30 30) u92 92),Z924⟩,⟨Z1768,(R (R Z5173 u78 78) u112 112),Z1768,Z1768⟩,⟨(R u113 Z2557 113),(R Z5780 u112 112),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R u65 Z231 65),Z3724,(R Z7129 u92 92),(R u65 Z231 65)⟩,⟨Z1096,Z4728,Z1096,Z1096⟩,⟨Z1967,Z5302,Z1967,Z1967⟩,⟨(R u120 Z2772 120),Z6084,(R u120 Z2772 120),(R u120 Z2772 120)⟩⟩,⟨⟨Z390,Z4002,(R Z7329 u16 16),Z390⟩,⟨(R Z1306 u93 93),(R (R Z4916 u78 78) u112 112),(R Z1306 u93 93),(R Z1306 u93 93)⟩,⟨(R u43 Z2212 43),(R Z5443 u93 93),(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨(R u107 Z3028 107),Z6376,(R u107 Z3028 107),(R u107 Z3028 107)⟩⟩,⟨⟨Z596,(R Z4234 u112 112),(R Z7504 u88 88),Z596⟩,⟨Z1429,(R Z5037 u112 112),Z1429,Z1429⟩,⟨(R u109 Z2327 109),(R Z5653 u93 93),(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨Z3324,(R Z6596 u30 30),Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3582,(R Z6925 u16 16),(R u65 Z116 65)⟩,⟨(R u87 Z968 87),Z4566,(R u87 Z968 87),(R u87 Z968 87)⟩,⟨(R u107 Z1827 107),(R Z5203 u112 112),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨Z2628,Z5820,Z2628,Z2628⟩⟩,⟨⟨Z277,Z3773,Z7191,Z277⟩,⟨Z1138,Z4789,Z1138,Z1138⟩,⟨Z2006,(R Z5341 u93 93),Z2006,Z2006⟩,⟨(R u120 (R u87 Z2822 87) 120),Z6184,(R u120 (R u87 Z2822 87) 120),(R u120 (R u87 Z2822 87) 120)⟩⟩,⟨⟨Z466,Z4082,(R (R Z7357 u16 16) u92 92),Z466⟩,⟨Z1340,(R Z4941 u93 93),Z1340,Z1340⟩,⟨(R u107 Z2235 107),Z5470,(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨Z3076,Z6430,Z3076,Z3076⟩⟩,⟨⟨(R u109 Z659 109),Z4276,(R (R Z7569 u30 30) u88 88),(R u109 Z659 109)⟩,⟨(R (R (R Z1569 u78 78) u93 93) u126 126),(R Z5072 u78 78),(R (R (R Z1569 u78 78) u93 93) u126 126),(R (R (R Z1569 u78 78) u93 93) u126 126)⟩,⟨(R u45 (R u43 Z2393 43) 45),Z5690,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨Z3382,(R Z6722 u30 30),Z3382,Z3382⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3455,(R Z6794 u88 88),(R u1 Z18 1)⟩,⟨Z774,(R Z4352 u112 112),(R (R (R Z7646 u88 88) u92 92) u104 104),Z774⟩,⟨(R u87 Z1615 87),(R Z5121 u78 78),(R u87 Z1615 87),(R u87 Z1615 87)⟩,⟨(R u113 Z2511 113),(R Z5729 u93 93),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z172,Z3653,(R Z6974 u88 88),Z172⟩,⟨Z1003,Z4628,Z1003,Z1003⟩,⟨Z1887,Z5252,Z1887,Z1887⟩,⟨(R u120 Z2672 120),Z5960,(R u120 Z2672 120),(R u120 Z2672 120)⟩⟩,⟨⟨(R u87 Z329 87),Z3845,(R (R Z7259 u30 30) u104 104),(R u87 Z329 87)⟩,⟨(R (R u87 Z1196 87) u88 88),Z4846,(R (R u87 Z1196 87) u88 88),(R (R u87 Z1196 87) u88 88)⟩,⟨Z2062,Z5376,Z2062,Z2062⟩,⟨Z2942,(R Z6268 u16 16),Z2942,Z2942⟩⟩,⟨⟨(R Z510 u78 78),(R Z4152 u78 78),(R (R Z7424 u88 88) u92 92),(R Z510 u78 78)⟩,⟨Z1375,Z4984,Z1375,Z1375⟩,⟨(R u107 Z2272 107),Z5597,(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨(R u64 Z3213 64),(R Z6484 u88 88),(R u64 Z3213 64),(R u64 Z3213 64)⟩⟩⟩,⟨⟨⟨Z35,Z3500,(R (R Z6839 u30 30) u92 92),Z35⟩,⟨(R u113 (R u65 Z872 65) 113),Z4474,(R Z7695 u92 92),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1678,(R Z5151 u78 78),Z1678,Z1678⟩,⟨(R u49 Z2529 49),Z5760,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z192,Z3688,(R Z7055 u16 16),Z192⟩,⟨Z1042,Z4690,Z1042,Z1042⟩,⟨Z1946,Z5274,Z1946,Z1946⟩,⟨(R u113 Z2720 113),Z6050,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z365,Z3879,(R (R Z7308 u16 16) u88 88),Z365⟩,⟨Z1266,Z4886,Z1266,Z1266⟩,⟨Z2177,(R Z5403 u112 112),Z2177,Z2177⟩,⟨(R Z2993 u126 126),Z6332,(R Z2993 u126 126),(R Z2993 u126 126)⟩⟩,⟨⟨(R u107 Z558 107),Z4202,(R Z7453 u30 30),(R u107 Z558 107)⟩,⟨Z1415,Z5012,Z1415,Z1415⟩,⟨(R u109 Z2314 109),Z5629,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R u64 Z3274 64),(R Z6556 u92 92),(R u64 Z3274 64),(R u64 Z3274 64)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3555,(R Z6891 u92 92),(R u65 Z67 65)⟩,⟨Z931,(R (R Z4534 u93 93) u112 112),(R (R Z7770 u30 30) u104 104),Z931⟩,⟨Z1779,(R Z5180 u78 78),Z1779,Z1779⟩,⟨(R u49 Z2587 49),Z5793,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z244,Z3739,(R Z7141 u30 30),Z244⟩,⟨Z1102,Z4750,Z1102,Z1102⟩,⟨Z1987,Z5314,Z1987,Z1987⟩,⟨Z2787,(R Z6108 u16 16),Z2787,Z2787⟩⟩,⟨⟨(R (R Z404 u88 88) u104 104),Z4012,(R (R (R Z7334 u16 16) u30 30) u88 88),(R (R Z404 u88 88) u104 104)⟩,⟨Z1311,Z4922,Z1311,Z1311⟩,⟨(R u43 Z2218 43),Z5451,(R u43 Z2218 43),(R u43 Z2218 43)⟩,⟨(R u107 Z3037 107),(R Z6402 u88 88),(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨(R Z612 u92 92),Z4250,(R Z7513 u30 30),(R Z612 u92 92)⟩,⟨Z1433,Z5044,Z1433,Z1433⟩,⟨(R u62 (R u45 Z2332 45) 62),Z5663,(R u62 (R u45 Z2332 45) 62),(R u62 (R u45 Z2332 45) 62)⟩,⟨Z3328,Z6624,Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3591,(R Z6930 u16 16),(R u65 Z127 65)⟩,⟨(R u87 Z980 87),(R Z4571 u112 112),(R u87 Z980 87),(R u87 Z980 87)⟩,⟨Z1841,Z5210,Z1841,Z1841⟩,⟨(R Z2650 u56 56),(R Z5829 u112 112),(R Z2650 u56 56),(R Z2650 u56 56)⟩⟩,⟨⟨Z289,Z3797,Z7200,Z289⟩,⟨(R Z1142 u88 88),(R Z4794 u112 112),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z2018,Z5346,Z2018,Z2018⟩,⟨(R u87 Z2833 87),Z6204,(R u87 Z2833 87),(R u87 Z2833 87)⟩⟩,⟨⟨Z474,Z4112,(R (R (R Z7364 u16 16) u30 30) u104 104),Z474⟩,⟨Z1350,Z4946,Z1350,Z1350⟩,⟨(R u107 Z2239 107),Z5480,(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R (R Z3100 u92 92) u128 128),Z6442,(R (R Z3100 u92 92) u128 128),(R (R Z3100 u92 92) u128 128)⟩⟩,⟨⟨(R Z693 u16 16),(R Z4296 u112 112),(R Z7579 u30 30),(R Z693 u16 16)⟩,⟨Z1575,(R Z5078 u78 78),Z1575,Z1575⟩,⟨(R u109 (R u107 Z2420 107) 109),Z5697,(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,⟨Z3395,(R Z6742 u104 104),Z3395,Z3395⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3462,Z6801,(R u65 Z22 65)⟩,⟨Z809,Z4368,(R (R Z7652 u30 30) u88 88),Z809⟩,⟨(R Z1621 u93 93),(R Z5128 u78 78),(R Z1621 u93 93),(R Z1621 u93 93)⟩,⟨(R u113 Z2516 113),(R Z5737 u93 93),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z178,Z3665,(R (R Z6992 u30 30) u92 92),Z178⟩,⟨Z1007,Z4640,Z1007,Z1007⟩,⟨(R u45 Z1892 45),(R Z5258 u93 93),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨Z2681,(R Z5984 u88 88),Z2681,Z2681⟩⟩,⟨⟨(R u87 Z336 87),Z3858,(R Z7263 u30 30),(R u87 Z336 87)⟩,⟨Z1212,(R Z4858 u93 93),Z1212,Z1212⟩,⟨(R Z2075 u56 56),Z5382,(R Z2075 u56 56),(R Z2075 u56 56)⟩,⟨(R u62 Z2959 62),(R Z6284 u16 16),(R u62 Z2959 62),(R u62 Z2959 62)⟩⟩,⟨⟨(R u43 Z522 43),(R Z4168 u78 78),(R Z7429 u88 88),(R u43 Z522 43)⟩,⟨Z1385,Z4990,Z1385,Z1385⟩,⟨(R Z2294 u112 112),(R Z5607 u93 93),(R Z2294 u112 112),(R Z2294 u112 112)⟩,⟨Z3250,Z6501,Z3250,Z3250⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3506,(R Z6846 u92 92),(R u1 Z39 1)⟩,⟨Z904,(R Z4496 u112 112),(R Z7701 u30 30),Z904⟩,⟨(R u113 (R u65 Z1720 65) 113),(R Z5159 u78 78),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u113 Z2549 113),Z5765,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R u1 Z200 1),Z3710,(R Z7066 u16 16),(R u1 Z200 1)⟩,⟨(R Z1063 u23 23),(R Z4698 u112 112),(R Z1063 u23 23),(R Z1063 u23 23)⟩,⟨Z1955,Z5284,Z1955,Z1955⟩,⟨Z2734,Z6060,Z2734,Z2734⟩⟩,⟨⟨(R Z374 u16 16),Z3883,(R (R Z7320 u16 16) u88 88),(R Z374 u16 16)⟩,⟨Z1279,(R Z4895 u112 112),Z1279,Z1279⟩,⟨Z2197,(R Z5411 u112 112),Z2197,Z2197⟩,⟨(R Z2997 u126 126),Z6350,(R Z2997 u126 126),(R Z2997 u126 126)⟩⟩,⟨⟨Z579,(R Z4212 u93 93),(R Z7457 u30 30),Z579⟩,⟨Z1419,Z5020,Z1419,Z1419⟩,⟨(R u109 Z2319 109),Z5635,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R u64 Z3283 64),(R Z6569 u30 30),(R u64 Z3283 64),(R u64 Z3283 64)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3566,(R Z6908 u30 30),(R u65 Z71 65)⟩,⟨Z936,(R Z4550 u93 93),(R Z7778 u30 30),Z936⟩,⟨Z1784,(R Z5191 u78 78),Z1784,Z1784⟩,⟨(R u113 Z2604 113),Z5801,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z261,Z3759,(R Z7175 u16 16),Z261⟩,⟨Z1111,(R Z4765 u78 78),Z1111,Z1111⟩,⟨(R Z1991 u104 104),Z5318,(R Z1991 u104 104),(R Z1991 u104 104)⟩,⟨(R (R Z2811 u23 23) u56 56),(R Z6132 u92 92),(R (R Z2811 u23 23) u56 56),(R (R Z2811 u23 23) u56 56)⟩⟩,⟨⟨Z429,Z4038,(R (R Z7339 u16 16) u88 88),Z429⟩,⟨Z1321,Z4927,Z1321,Z1321⟩,⟨(R u107 Z2226 107),(R (R Z5459 u93 93) u112 112),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R u107 Z3045 107),(R Z6412 u92 92),(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩,⟨⟨(R Z616 u92 92),Z4262,(R Z7526 u92 92),(R Z616 u92 92)⟩,⟨Z1439,Z5055,Z1439,Z1439⟩,⟨(R u45 Z2336 45),Z5671,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3353,(R Z6656 u104 104),Z3353,Z3353⟩⟩⟩,⟨⟨⟨Z147,Z3612,(R Z6937 u30 30),Z147⟩,⟨Z991,Z4585,Z991,Z991⟩,⟨Z1856,Z5216,Z1856,Z1856⟩,⟨(R Z2654 u56 56),Z5840,(R Z2654 u56 56),(R Z2654 u56 56)⟩⟩,⟨⟨Z296,Z3811,Z7223,Z296⟩,⟨(R Z1147 u88 88),Z4801,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R Z2043 u104 104),(R Z5352 u93 93),(R Z2043 u104 104),(R Z2043 u104 104)⟩,⟨(R u120 (R (R Z2889 u88 88) u104 104) 120),(R Z6240 u16 16),(R u120 (R (R Z2889 u88 88) u104 104) 120),(R u120 (R (R Z2889 u88 88) u104 104) 120)⟩⟩,⟨⟨Z483,(R Z4124 u78 78),(R (R Z7383 u16 16) u104 104),Z483⟩,⟨(R Z1354 u92 92),Z4954,(R Z1354 u92 92),(R Z1354 u92 92)⟩,⟨(R u43 Z2243 43),(R Z5489 u112 112),(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨(R (R Z3104 u92 92) u128 128),(R (R Z6453 u88 88) u92 92),(R (R Z3104 u92 92) u128 128),(R (R Z3104 u92 92) u128 128)⟩⟩,⟨⟨(R (R Z697 u16 16) u30 30),Z4312,(R Z7598 u30 30),(R (R Z697 u16 16) u30 30)⟩,⟨Z1582,(R Z5089 u78 78),Z1582,Z1582⟩,⟨(R u49 Z2491 49),(R Z5708 u93 93),(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3413,(R Z6755 u30 30),Z3413,Z3413⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3467,(R (R Z6820 u30 30) u88 88),(R u65 Z26 65)⟩,⟨(R (R Z826 u78 78) u112 112),Z4446,(R (R Z7656 u30 30) u88 88),(R (R Z826 u78 78) u112 112)⟩,⟨(R u64 Z1643 64),(R Z5137 u78 78),(R u64 Z1643 64),(R u64 Z1643 64)⟩,⟨(R u113 Z2521 113),(R (R Z5744 u93 93) u112 112),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z184,Z3672,(R Z6998 u92 92),Z184⟩,⟨Z1019,Z4662,Z1019,Z1019⟩,⟨(R u109 Z1918 109),(R Z5262 u93 93),(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R u49 Z2694 49),(R Z6006 u104 104),(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨Z348,Z3866,(R Z7294 u16 16),Z348⟩,⟨(R Z1222 u23 23),Z4867,(R Z1222 u23 23),(R Z1222 u23 23)⟩,⟨(R u45 (R u43 Z2115 43) 45),Z5387,(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,⟨Z2970,(R Z6304 u88 88),Z2970,Z2970⟩⟩,⟨⟨(R u107 Z542 107),(R Z4178 u78 78),(R Z7435 u30 30),(R u107 Z542 107)⟩,⟨Z1404,Z4999,Z1404,Z1404⟩,⟨(R u45 Z2305 45),(R Z5612 u112 112),(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨(R Z3260 u128 128),(R (R Z6534 u30 30) u92 92),(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3524,(R Z6852 u30 30),(R u1 Z43 1)⟩,⟨Z908,Z4512,(R (R Z7734 u30 30) u92 92),Z908⟩,⟨Z1745,(R (R Z5167 u78 78) u112 112),Z1745,Z1745⟩,⟨(R u113 Z2553 113),Z5773,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3716,(R Z7098 u30 30),(R u65 Z221 65)⟩,⟨(R u87 Z1072 87),(R Z4706 u112 112),(R u87 Z1072 87),(R u87 Z1072 87)⟩,⟨Z1961,(R Z5293 u112 112),Z1961,Z1961⟩,⟨(R Z2757 u56 56),Z6070,(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨(R Z379 u16 16),Z3982,(R Z7325 u16 16),(R Z379 u16 16)⟩,⟨(R Z1301 u93 93),(R Z4909 u78 78),(R Z1301 u93 93),(R Z1301 u93 93)⟩,⟨Z2204,Z5435,Z2204,Z2204⟩,⟨(R u43 Z3009 43),(R Z6366 u30 30),(R u43 Z3009 43),(R u43 Z3009 43)⟩⟩,⟨⟨Z589,Z4220,Z7484,Z589⟩,⟨Z1424,Z5028,Z1424,Z1424⟩,⟨(R u109 Z2323 109),Z5642,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3320,(R Z6584 u30 30),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3574,(R (R Z6920 u16 16) u88 88),(R u1 Z91 1)⟩,⟨(R Z958 u23 23),Z4558,(R Z7788 u30 30),(R Z958 u23 23)⟩,⟨(R u43 Z1801 43),(R Z5197 u93 93),(R u43 Z1801 43),(R u43 Z1801 43)⟩,⟨(R u113 Z2614 113),(R Z5808 u112 112),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z268,Z3763,(R Z7184 u16 16),Z268⟩,⟨Z1128,(R Z4779 u112 112),Z1128,Z1128⟩,⟨(R Z1995 u104 104),(R Z5322 u112 112),(R Z1995 u104 104),(R Z1995 u104 104)⟩,⟨(R u120 (R u87 Z2817 87) 120),(R Z6172 u16 16),(R u120 (R u87 Z2817 87) 120),(R u120 (R u87 Z2817 87) 120)⟩⟩,⟨⟨Z455,Z4064,(R (R Z7344 u16 16) u30 30),Z455⟩,⟨(R Z1330 u30 30),Z4936,(R Z1330 u30 30),(R Z1330 u30 30)⟩,⟨(R u107 Z2230 107),Z5465,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R u64 Z3063 64),Z6420,(R u64 Z3063 64),(R u64 Z3063 64)⟩⟩,⟨⟨(R u45 Z627 45),Z4268,(R Z7535 u30 30),(R u45 Z627 45)⟩,⟨(R Z1491 u30 30),(R Z5063 u78 78),(R Z1491 u30 30),(R Z1491 u30 30)⟩,⟨(R u109 Z2360 109),(R Z5682 u112 112),(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3373,Z6696,Z3373,Z3373⟩⟩⟩,⟨⟨⟨Z160,Z3620,Z6951,Z160⟩,⟨Z995,Z4598,Z995,Z995⟩,⟨Z1862,Z5235,Z1862,Z1862⟩,⟨Z2662,Z5851,Z2662,Z2662⟩⟩,⟨⟨Z300,Z3818,(R Z7238 u92 92),Z300⟩,⟨(R u87 Z1188 87),Z4810,(R u87 Z1188 87),(R u87 Z1188 87)⟩,⟨Z2048,Z5360,Z2048,Z2048⟩,⟨Z2893,(R (R Z6248 u16 16) u88 88),Z2893,Z2893⟩⟩,⟨⟨Z495,(R Z4138 u78 78),(R Z7405 u104 104),Z495⟩,⟨(R Z1359 u92 92),Z4959,(R Z1359 u92 92),(R Z1359 u92 92)⟩,⟨(R u43 Z2247 43),Z5496,(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨(R u45 Z3121 45),(R Z6461 u88 88),(R u45 Z3121 45),(R u45 Z3121 45)⟩⟩,⟨⟨(R Z748 u16 16),(R Z4328 u93 93),(R Z7602 u30 30),(R Z748 u16 16)⟩,⟨Z1591,(R Z5093 u78 78),Z1591,Z1591⟩,⟨(R u49 Z2497 49),(R (R Z5712 u93 93) u112 112),(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨Z3433,(R Z6766 u16 16),Z3433,Z3433⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38649 ok38649)
