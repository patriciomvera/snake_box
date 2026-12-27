import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H4_R1_H3_R1_H2_R1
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
private def s31320 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3449251) (lf 57349) (lf 57349)) (node (lf 59926672416811) (lf 9150503878454858579992) (lf 59926672416811) (lf 59926672416811)) (node (lf 15772246155) (lf 7527136373262611120182) (lf 15772246155) (lf 15772246155)) (node (lf 13429734148749317144652) (lf 7010528436916257636364) (lf 13429734148749317144652) (lf 13429734148749317144652))) (node (node (lf 900812294652502150) (lf 900827139132686376) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 62126769446959) (lf 954868679756480542) (lf 62126769446959) (lf 62126769446959)) (node (lf 102762974726248130400632900) (lf 8855337980866691924032) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 1085498367919390896) (lf 6567779561946705330196) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 14295408773) (lf 918841539252813888) (lf 14295408773) (lf 14295408773)) (node (lf 8120705079) (lf 8265006128515753967656) (lf 8120705079) (lf 8120705079)) (node (lf 614427) (lf 9372026976508780085344) (lf 614427) (lf 614427)) (node (lf 14093884496544365527102) (lf 127554355527716) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 1026915284114751620) (lf 7822176175558769311768) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 565315) (lf 8855446056262632734764) (lf 565315) (lf 565315)) (node (lf 16443547813) (lf 12617244732) (lf 16443547813) (lf 16443547813)) (node (lf 3375425) (lf 8707718984583891894322) (lf 3375425) (lf 3375425)))) (node (node (node (lf 1597587) (lf 107212584632344) (lf 1597587) (lf 1597587)) (node (lf 59927477723149) (lf 9372062965723380514840) (lf 59927477723149) (lf 59927477723149)) (node (lf 130306155323533) (lf 8855392018564662329398) (lf 130306155323533) (lf 130306155323533)) (node (lf 132507057627309) (lf 97865930522636) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 1155085) (lf 1008913530458210348) (lf 1155085) (lf 1155085)) (node (lf 131954281685164) (lf 1144026463994478622) (lf 131954281685164) (lf 131954281685164)) (node (lf 778263) (lf 9150539929242110165056) (lf 778263) (lf 778263)) (node (lf 16443547861) (lf 6936777493816350752788) (lf 16443547861) (lf 16443547861))) (node (node (lf 10268893333) (lf 954873085252239432) (lf 10268893333) (lf 10268893333)) (node (lf 34638576115755) (lf 94561892679724) (lf 34638576115755) (lf 34638576115755)) (node (lf 794719) (lf 14161117196) (lf 794719) (lf 794719)) (node (lf 3350935) (lf 6567833617236861780010) (lf 3350935) (lf 3350935))) (node (node (lf 26940786663461) (lf 819738698689396760) (lf 26940786663461) (lf 26940786663461)) (node (lf 8412670172896167502018) (lf 109955995090990) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1908841) (lf 8781280757807751200776) (lf 1908841) (lf 1908841)) (node (lf 3490125) (lf 134153036005436) (lf 3490125) (lf 3490125)))) (node (node (node (lf 11074117765) (lf 1116982327987077144) (lf 11074117765) (lf 11074117765)) (node (lf 103915460010125) (lf 1008900880973791262) (lf 103915460010125) (lf 103915460010125)) (node (lf 114912858267791) (lf 1144019866924613690) (lf 114912858267791) (lf 114912858267791)) (node (lf 140203907735783) (lf 130851279847436) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 43433863667727) (lf 139651063988270) (lf 43433863667727) (lf 43433863667727)) (node (lf 7852236851) (lf 774711497971826728) (lf 7852236851) (lf 7852236851)) (node (lf 2023623) (lf 9150539933640156676168) (lf 2023623) (lf 2023623)) (node (lf 17114783927) (lf 6567788577942053109796) (lf 17114783927) (lf 17114783927))) (node (node (lf 1220749) (lf 1080980471888609364) (lf 1220749) (lf 1220749)) (node (lf 35738356244527) (lf 864785690750566444) (lf 35738356244527) (lf 35738356244527)) (node (lf 876647) (lf 1004406082002976804) (lf 876647) (lf 876647)) (node (lf 3424537) (lf 9002857878166480322602) (lf 3424537) (lf 3424537))) (node (node (lf 3288670217) (lf 7822239225953552613400) (lf 3288670217) (lf 3288670217)) (node (lf 57729259987013) (lf 918844280247222318) (lf 57729259987013) (lf 57729259987013)) (node (lf 132506789388457) (lf 103363220307976) (lf 132506789388457) (lf 132506789388457)) (node (lf 3391835) (lf 15570960488) (lf 3391835) (lf 3391835)))) (node (node (node (lf 13356032135) (lf 116561319460894) (lf 13356032135) (lf 13356032135)) (node (lf 25841409253391) (lf 918834384642424862) (lf 25841409253391) (lf 25841409253391)) (node (lf 132505178579145) (lf 1117005965339246650) (lf 132505178579145) (lf 132505178579145)) (node (lf 1657386792662171752) (lf 7010564466812788293646) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 1543675923) (lf 109962102112314) (lf 1543675923) (lf 1543675923)) (node (lf 4228309031) (lf 1080956277062221864) (lf 4228309031) (lf 4228309031)) (node (lf 14564368585) (lf 9150593979034708475980) (lf 14564368585) (lf 14564368585)) (node (lf 2056435) (lf 96768029491236) (lf 2056435) (lf 2056435))) (node (node (lf 303139) (lf 864774695634059288) (lf 303139) (lf 303139)) (node (lf 69823216672815) (lf 7822320301741961707564) (lf 69823216672815) (lf 69823216672815)) (node (lf 8929278100447367282850) (lf 14966669354) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3326247) (lf 8707709976285125509168) (lf 3326247) (lf 3326247))) (node (node (lf 8560081976655523119240) (lf 7600923333064909127704) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 128106595131529) (lf 1144030862041055278) (lf 128106595131529) (lf 128106595131529)) (node (lf 7315742763) (lf 7231790286609372577804) (lf 7315742763) (lf 7315742763)) (lf 3342697)))) (node (node (node (node (lf 1138821) (lf 3359103) (lf 1138821) (lf 1138821)) (node (lf 33538124898317) (lf 8855364980474223640600) (lf 33538124898317) (lf 33538124898317)) (node (lf 12249052438445024641036) (lf 8855301946572114755638) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 13429734148748914294828) (lf 9002776796880513089548) (lf 13429734148748914294828) (lf 13429734148748914294828))) (node (node (lf 2885787659) (lf 107213926809644) (lf 2885787659) (lf 2885787659)) (node (lf 62126769446957) (lf 1144019866924613662) (lf 62126769446957) (lf 62126769446957)) (node (lf 102762974726246480931749908) (lf 7822338327135587500096) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 16443662515) (lf 9002749779680795328532) (lf 16443662515) (lf 16443662515))) (node (node (lf 3691192343) (lf 954870336271843392) (lf 3691192343) (lf 3691192343)) (node (lf 532505) (lf 7527172394363048755240) (lf 532505) (lf 532505)) (node (lf 2056415) (lf 1004399483054063624) (lf 2056415) (lf 2056415)) (node (lf 140204578824383) (lf 6936741474914936373286) (lf 140204578824383) (lf 140204578824383))) (node (node (lf 88859811120685952419553314) (lf 9371702677753190219800) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 1613893) (lf 9372026947921477763116) (lf 1613893) (lf 1613893)) (node (lf 7047274535) (lf 1704019) (lf 7047274535) (lf 7047274535)) (node (lf 3547567) (lf 130853829984306) (lf 3547567) (lf 3547567)))) (node (node (node (lf 2483101701) (lf 107212584730648) (lf 2483101701) (lf 2483101701)) (node (lf 130304007577771) (lf 864783491727163422) (lf 130304007577771) (lf 130304007577771)) (node (lf 1062963875027697804) (lf 9150593966940080570422) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 8855504637150434525356) (lf 8560136003903971360780) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 11610988683) (lf 107214597963822) (lf 11610988683) (lf 11610988683)) (node (lf 3959873587) (lf 1117005965339246622) (lf 3959873587) (lf 3959873587)) (node (lf 103367511432038938879508502) (lf 9371954901322555981888) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 8121147447) (lf 97866467393556) (lf 8121147447) (lf 8121147447))) (node (node (lf 14563877001) (lf 1117002671837872200) (lf 14563877001) (lf 14563877001)) (node (lf 94905178124558541550600218) (lf 954857684640055340) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1843423) (lf 14161133582) (lf 1843423) (lf 1843423)) (node (lf 3178765) (lf 8707655929791062081578) (lf 3178765) (lf 3178765))) (node (node (lf 3288670247) (lf 918817891967942680) (lf 3288670247) (lf 3288670247)) (node (lf 8412670172895966150788) (lf 123151745237038) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 66527500509225) (lf 78074452492296) (lf 66527500509225) (lf 66527500509225)) (node (lf 3440975) (lf 13960200254) (lf 3440975) (lf 3440975)))) (node (node (node (lf 13221798021) (lf 107213658325022) (lf 13221798021) (lf 13221798021)) (node (lf 8707709976289488486540) (lf 100059182383134) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 8781650092566125297862) (lf 1008916274136809530) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 140203773452495) (lf 81373390077966) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 13825597578) (lf 878307492667850806) (lf 13825597578) (lf 13825597578)) (node (lf 499749) (lf 7379472340983537303592) (lf 499749) (lf 499749)) (node (lf 1777753) (lf 9371954905720602493000) (lf 1777753) (lf 1777753)) (node (lf 13872496543863466164312) (lf 6567806592340562624548) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 103364428988556) (lf 1080987068958376032) (lf 103364428988556) (lf 103364428988556)) (node (lf 35738356211743) (lf 1080958476085575724) (lf 35738356211743) (lf 35738356211743)) (node (lf 1990885) (lf 122609506484260) (lf 1990885) (lf 1990885)) (node (lf 3440927) (lf 936856486041649194) (lf 3440927) (lf 3440927))) (node (node (lf 97318121824421) (lf 9371765728147973521432) (lf 97318121824421) (lf 97318121824421)) (node (lf 12101460469257547055112) (lf 1144024264971190318) (lf 12101460469257547055112) (lf 12101460469257547055112)) (node (lf 136905372803273) (lf 13959757832) (lf 136905372803273) (lf 136905372803273)) (node (lf 3440993) (lf 130857453863016) (lf 3440993) (lf 3440993)))) (node (node (node (lf 4899151881) (lf 131954482479134) (lf 4899151881) (lf 4899151881)) (node (lf 61026049810447) (lf 1144014369366392862) (lf 61026049810447) (lf 61026049810447)) (node (lf 1008921229322191048) (lf 1117009263874179130) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 1657386792527921200) (lf 103363622961166) (lf 1657386792527921200) (lf 1657386792527921200))) (node (node (lf 12013756563) (lf 113262784528442) (lf 12013756563) (lf 12013756563)) (node (lf 135801968418983) (lf 8264961092519480180776) (lf 135801968418983) (lf 135801968418983)) (node (lf 16711950553) (lf 8855392031758801862734) (lf 16711950553) (lf 16711950553)) (node (lf 16846332141) (lf 8560090981101837107236) (lf 16846332141) (lf 16846332141))) (node (node (lf 1351843) (lf 954846689523646488) (lf 1351843) (lf 1351843)) (node (lf 12886466742) (lf 9371846803936382615596) (lf 12886466742) (lf 12886466742)) (node (lf 7315693637) (lf 1044957720908464176) (lf 7315693637) (lf 7315693637)) (node (lf 3309867) (lf 13960085552) (lf 3309867) (lf 3309867))) (node (node (lf 32438747504683) (lf 9371810764144247308312) (lf 32438747504683) (lf 32438747504683)) (node (lf 7969930299079227113608) (lf 1117024657037197358) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 16040960235) (lf 6272631652368769122316) (lf 16040960235) (lf 16040960235)) (lf 3309933)))) (node (node (node (node (lf 1138823) (lf 3473791) (lf 1138823) (lf 1138823)) (node (lf 26941055082509) (lf 8855392002071987912728) (lf 26941055082509) (lf 26941055082509)) (node (lf 114912724082885) (lf 9371846809433940754486) (lf 114912724082885) (lf 114912724082885)) (node (lf 15906726093) (lf 7231916387398939181068) (lf 15906726093) (lf 15906726093))) (node (node (lf 11476770955) (lf 107213926907948) (lf 11476770955) (lf 11476770955)) (node (lf 7583834161) (lf 1080973869248479262) (lf 7583834161) (lf 7583834161)) (node (lf 972894631594852500) (lf 9371864829330008408128) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 7852679253) (lf 6936741465019331723284) (lf 7852679253) (lf 7852679253))) (node (node (lf 10268893319) (lf 1080971125838446656) (lf 10268893319) (lf 10268893319)) (node (lf 991257) (lf 9371846801737359360040) (lf 991257) (lf 991257)) (node (lf 1728667) (lf 1004392886252634124) (lf 1728667) (lf 1728667)) (node (lf 1148555359906676926) (lf 96768163708966) (lf 1148555359906676926) (lf 1148555359906676926))) (node (node (lf 127005875314855) (lf 7084324427007554584600) (lf 127005875314855) (lf 127005875314855)) (node (lf 97926681115941660810297348) (lf 900819985864507438) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 15638257863) (lf 1099008065611399276) (lf 15638257863) (lf 15638257863)) (node (lf 3342661) (lf 104466221613116) (lf 3342661) (lf 3342661)))) (node (node (node (lf 2483200005) (lf 918823944382414872) (lf 2483200005) (lf 2483200005)) (node (lf 130304812884139) (lf 1144006672784883742) (lf 130304812884139) (lf 130304812884139)) (node (lf 12322920488879339946054) (lf 9372062982216054931510) (lf 12322920488879339946054) (lf 12322920488879339946054)) (node (lf 62129856700463) (lf 8707718963693170966540) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 13758734477) (lf 107215269134382) (lf 13758734477) (lf 13758734477)) (node (lf 1089971177395601554) (lf 1117009263874179102) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 2023641) (lf 7600977402648716738632) (lf 2023641) (lf 2023641)) (node (lf 8523800631) (lf 104463537258516) (lf 8523800631) (lf 8523800631))) (node (node (lf 1269907) (lf 1080976073842098252) (lf 1269907) (lf 1269907)) (node (lf 4094124077) (lf 1144008871808188460) (lf 4094124077) (lf 4094124077)) (node (lf 1585320401457348696) (lf 950363984912433172) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3375377) (lf 7010564482205951082538) (lf 3375377) (lf 3375377))) (node (node (lf 7046766631) (lf 1080947480969199640) (lf 7046766631) (lf 7046766631)) (node (lf 13893181639) (lf 900825483422728238) (lf 13893181639) (lf 13893181639)) (node (lf 136905372803303) (lf 8560027915313891016712) (lf 136905372803303) (lf 136905372803303)) (node (lf 3375445) (lf 134153170223166) (lf 3375445) (lf 3375445)))) (node (node (node (lf 2617434119) (lf 107214597963806) (lf 2617434119) (lf 2617434119)) (node (lf 34637904994347) (lf 116553870065694) (lf 34637904994347) (lf 34637904994347)) (node (lf 8781650092016033906830) (lf 954875276826345530) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 1144046262788374734) (lf 6936723447322287325198) (lf 1144046262788374734) (lf 1144046262788374734))) (node (node (lf 3288457229) (lf 1008906383028650038) (lf 3288457229) (lf 3288457229)) (node (lf 958501) (lf 9150359772062875484200) (lf 958501) (lf 958501)) (node (lf 5973385241) (lf 8265069198701746569292) (lf 5973385241) (lf 5973385241)) (node (lf 136905708437720) (lf 8707628904894762926116) (lf 136905708437720) (lf 136905708437720))) (node (node (lf 10551960982613777367054) (lf 1117024662070427760) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 69823350956063) (lf 7527136367765052981292) (lf 69823350956063) (lf 69823350956063)) (node (lf 1990887) (lf 14966620196) (lf 1990887) (lf 1990887)) (node (lf 3178789) (lf 129753781469226) (lf 3178789) (lf 3178789))) (node (node (lf 128104984289447) (lf 927825091356999704) (lf 128104984289447) (lf 128104984289447)) (node (lf 128106595147973) (lf 1117004865827602478) (lf 128106595147973) (lf 128106595147973)) (node (lf 9150666052579048063176) (lf 134149546344456) (lf 9150666052579048063176) (lf 9150666052579048063176)) (lf 3539297))) (node (node (node (lf 110511187370119) (lf 139651063988254) (lf 110511187370119) (lf 110511187370119)) (node (lf 91276186993368266130636814) (lf 116553870163998) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 1080987069898653896) (lf 1144037459110920250) (lf 1080987069898653896) (lf 1080987069898653896)) (node (lf 132507192074449) (lf 1044949472289554446) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 5704458261) (lf 131954482479162) (lf 5704458261) (lf 5704458261)) (node (lf 1107989974220161174) (lf 918826688061063208) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 16711884953) (lf 9150666037728258162766) (lf 16711884953) (lf 16711884953)) (node (lf 16779215084) (lf 936852087592419364) (lf 16779215084) (lf 16779215084))) (node (node (lf 1351717) (lf 1143997876691779608) (lf 1351717) (lf 1351717)) (node (lf 17047216310) (lf 9371864818334892130348) (lf 17047216310) (lf 17047216310)) (node (lf 15906709733) (lf 14161412144) (lf 15906709733) (lf 15906709733)) (node (lf 3506479) (lf 134152230699056) (lf 3506479) (lf 3506479))) (node (node (lf 128654404575394) (lf 8265042148516679974936) (lf 128654404575394) (lf 128654404575394)) (node (lf 8560262142083443753096) (lf 900819985864540214) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 16846282987) (lf 7010501415318493364236) (lf 16846282987) (lf 16846282987)) (lf 3342703)))) (node (node (node (node (lf 1204363) (lf 107212584501272) (lf 1204363) (lf 1204363)) (node (lf 59926672416781) (lf 9150593950447406153752) (lf 59926672416781) (lf 59926672416781)) (node (lf 112713566560397) (lf 8855355989767643299894) (lf 112713566560397) (lf 112713566560397)) (node (lf 132507057823949) (lf 96766418878476) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 13624270987) (lf 918828892922937388) (lf 13624270987) (lf 13624270987)) (node (lf 132504104607917) (lf 954875276826345502) (lf 132504104607917) (lf 132504104607917)) (node (lf 729159) (lf 9150512907644345892928) (lf 729159) (lf 729159)) (node (lf 16443662549) (lf 6567833605142233874452) (lf 16443662549) (lf 16443662549))) (node (node (lf 819738705199775878) (lf 1144021520621748288) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 8120508441) (lf 8855446054063609479208) (lf 8120508441) (lf 8120508441)) (node (lf 1126021966727823514) (lf 950363984375562252) (lf 1126021966727823514) (lf 1126021966727823514)) (node (lf 3187075) (lf 103365233573926) (lf 3187075) (lf 3187075))) (node (node (lf 1035920284480454790) (lf 8264916047727113371672) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 125908377215173) (lf 1080963973643681838) (lf 125908377215173) (lf 125908377215173)) (node (lf 16040911015) (lf 16376291444) (lf 16040911015) (lf 16040911015)) (node (lf 3457353) (lf 13960183868) (lf 3457353) (lf 3457353)))) (node (node (node (lf 10000343173) (lf 1008895936929988632) (lf 10000343173) (lf 10000343173)) (node (lf 130304007577765) (lf 864785690750451742) (lf 130304007577765) (lf 130304007577765)) (node (lf 100949364644899552838074382) (lf 954868679756480570) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 110621361578709332567638062) (lf 1071971069919608844) (lf 110621361578709332567638062) (lf 110621361578709332567638062))) (node (node (lf 5301723143) (lf 123158389325870) (lf 5301723143) (lf 5301723143)) (node (lf 417813) (lf 1144037459110920222) (lf 417813) (lf 417813)) (node (lf 1728663) (lf 8265069196502723313736) (lf 1728663) (lf 1728663)) (node (lf 16712130743) (lf 129752305074196) (lf 16712130743) (lf 16712130743))) (node (node (lf 1548443) (lf 1117005970372755534) (lf 1548443) (lf 1548443)) (node (lf 1581245) (lf 7822239236948668891180) (lf 1581245) (lf 1581245)) (node (lf 193520556818520) (lf 1004396186398179364) (lf 193520556818520) (lf 193520556818520)) (node (lf 3178773) (lf 7010609518202224869418) (lf 3178773) (lf 3178773))) (node (node (lf 57727649128485) (lf 7084369463003828371480) (lf 57727649128485) (lf 57727649128485)) (node (lf 13893165191) (lf 1008911876090232878) (lf 13893165191) (lf 13893165191)) (node (lf 136904835915945) (lf 936842190108573704) (lf 136904835915945) (lf 136904835915945)) (node (lf 3539285) (lf 127556503011396) (lf 3539285) (lf 3539285)))) (node (node (node (lf 10134610055) (lf 107215269134366) (lf 10134610055) (lf 10134610055)) (node (lf 26941189316623) (lf 139646432821278) (lf 26941189316623) (lf 26941189316623)) (node (lf 123709085573321) (lf 1144026463994478650) (lf 123709085573321) (lf 123709085573321)) (node (lf 62129856946281) (lf 6936741461720796839950) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 149536802717708) (lf 1116999922186387510) (lf 149536802717708) (lf 149536802717708)) (node (lf 7852236821) (lf 864783491727212584) (lf 7852236821) (lf 7852236821)) (node (lf 8120901705) (lf 8855392030659290234956) (lf 8120901705) (lf 8120901705)) (node (lf 2056315) (lf 6936768495413189017636) (lf 2056315) (lf 2056315))) (node (node (lf 1843393) (lf 774702701744472088) (lf 1843393) (lf 1843393)) (node (lf 34638576082975) (lf 8855301941074556616748) (lf 34638576082975) (lf 34638576082975)) (node (lf 1925315) (lf 1004399485335765034) (lf 1925315) (lf 1925315)) (node (lf 3326245) (lf 8707664940288851722288) (lf 3326245) (lf 3326245))) (node (node (lf 128104447385737) (lf 1116976278525132824) (lf 128104447385737) (lf 128104447385737)) (node (lf 119311039013061) (lf 1117005965339246638) (lf 119311039013061) (lf 119311039013061)) (node (lf 9150666052579047833768) (lf 6272559594774731063308) (lf 9150666052579047833768) (lf 9150666052579047833768)) (lf 3178857))) (node (node (node (lf 110512261243017) (lf 819747502097350696) (lf 110512261243017) (lf 110512261243017)) (node (lf 3288719405) (lf 139646432919582) (lf 3288719405) (lf 3288719405)) (node (lf 1990867) (lf 7527172407557188288576) (lf 1990867) (lf 1990867)) (node (lf 132507057856689) (lf 129751902421006) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 14295408787) (lf 139651063988282) (lf 14295408787) (lf 14295408787)) (node (lf 532535) (lf 7379562412976084877352) (lf 532535) (lf 532535)) (node (lf 680011) (lf 9150593983432754987092) (lf 680011) (lf 680011)) (node (lf 16376496316) (lf 8707718976887310499876) (lf 16376496316) (lf 16376496316))) (node (node (lf 774711505958748292) (lf 7084306412609045069848) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 12953575601) (lf 8265096202707324796972) (lf 12953575601) (lf 12953575601)) (node (lf 16443613413) (lf 1062965523153518652) (lf 16443613413) (lf 16443613413)) (node (lf 3473723) (lf 9002857882564526833714) (lf 3473723) (lf 3473723))) (node (node (lf 1417261) (lf 7600977376260437671960) (lf 1417261) (lf 1417261)) (node (lf 13893214411) (lf 1080963973643714614) (lf 13893214411) (lf 13893214411)) (node (lf 15772246187) (lf 91268860657676) (lf 15772246187) (lf 15772246187)) (lf 3506545))))) (node (node (node (node (node (lf 90119) (lf 3187075) (lf 90119) (lf 90119)) (node (lf 33538124898341) (lf 9371864807339775852568) (lf 33538124898341) (lf 33538124898341)) (node (lf 8634004080183119200394) (lf 7600923349557583544374) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 13429734148749317144620) (lf 7231889365801174908940) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 900812294652502148) (lf 1008913530189774888) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 7583703087) (lf 1008911876090232862) (lf 7583703087) (lf 7583703087)) (node (lf 102762089264516544363790356) (lf 9150485886046581620800) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 1085498367650955440) (lf 6936714443421567451156) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 954846693886673028) (lf 927847087293972544) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 3691323417) (lf 8855301938875533361192) (lf 3691323417) (lf 3691323417)) (node (lf 1007643) (lf 9372063005305799114848) (lf 1007643) (lf 1007643)) (node (lf 14093884494345342271550) (lf 129753378816036) (lf 14093884494345342271550) (lf 14093884494345342271550))) (node (node (lf 1368103) (lf 8264898033328603856920) (lf 1368103) (lf 1368103)) (node (lf 1614019) (lf 9150593961442522431532) (lf 1614019) (lf 1614019)) (node (lf 15369543845) (lf 14966816828) (lf 15369543845) (lf 15369543845)) (node (lf 3473729) (lf 104465550524466) (lf 3473729) (lf 3473729)))) (node (node (node (lf 7158066364012550996100) (lf 819744752580083736) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 97318390292645) (lf 774711497837576222) (lf 97318390292645) (lf 97318390292645)) (node (lf 130305886822541) (lf 9150539923744552026166) (lf 130305886822541) (lf 130305886822541)) (node (lf 15906676941) (lf 7010609501709550452748) (lf 15906676941) (lf 15906676941))) (node (node (lf 5167489035) (lf 1080958479508570156) (lf 5167489035) (lf 5167489035)) (node (lf 131954281685160) (lf 954876376337989662) (lf 131954281685160) (lf 131954281685160)) (node (lf 974919) (lf 9371900858127027437632) (lf 974919) (lf 974919)) (node (lf 1117027414004498644) (lf 7010564470111323176980) (lf 1117027414004498644) (lf 1117027414004498644))) (node (node (lf 10268893321) (lf 1008916280780783688) (lf 10268893321) (lf 10268893321)) (node (lf 94902964506261946789871642) (lf 864785690750468140) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 778319) (lf 14966423564) (lf 778319) (lf 778319)) (node (lf 3514795) (lf 6936768498711723900970) (lf 3514795) (lf 3514795))) (node (node (lf 2751782949) (lf 83566776401944) (lf 2751782949) (lf 2751782949)) (node (lf 7822338331541218279556) (lf 112155286781998) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 66528037642313) (lf 76974940848136) (lf 66528037642313) (lf 66528037642313)) (node (lf 3539277) (lf 936856487383826494) (lf 3539277) (lf 3539277)))) (node (node (node (lf 13221601413) (lf 1116999920173121560) (lf 13221601413) (lf 13221601413)) (node (lf 130303739076749) (lf 1080958476085461022) (lf 130303739076749) (lf 130303739076749)) (node (lf 131405666967695) (lf 918844280247222330) (lf 131405666967695) (lf 131405666967695)) (node (lf 132507192058063) (lf 134149814779916) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 9597698182) (lf 100066497347638) (lf 9597698182) (lf 9597698182)) (node (lf 3422855189) (lf 6715389554328785485864) (lf 3422855189) (lf 3422855189)) (node (lf 1630359) (lf 9371900862525073948744) (lf 1630359) (lf 1630359)) (node (lf 16577781943) (lf 6936723459416915230756) (lf 16577781943) (lf 16577781943))) (node (node (lf 1548437) (lf 1117009268907638868) (lf 1548437) (lf 1548437)) (node (lf 35738356244511) (lf 900814488306401324) (lf 35738356244511) (lf 35738356244511)) (node (lf 106994141370981130044981282) (lf 950363985986175012) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3522841) (lf 103365502009386) (lf 3522841) (lf 3522841))) (node (node (lf 7046832169) (lf 8264961083723387158552) (lf 7046832169) (lf 7046832169)) (node (lf 57730333745221) (lf 927851479636181038) (lf 57730333745221) (lf 57730333745221)) (node (lf 136904835899593) (lf 104462731952136) (lf 136904835899593) (lf 136904835899593)) (node (lf 3318163) (lf 15839395948) (lf 3318163) (lf 3318163)))) (node (node (node (lf 7305658333200028598407) (lf 123156241842206) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 61026049810471) (lf 1008906378532012062) (lf 61026049810471) (lf 61026049810471)) (node (lf 132506252353741) (lf 1144027563506122810) (lf 132506252353741) (lf 132506252353741)) (node (lf 13577312605488510992432) (lf 97866064740366) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 3422740499) (lf 109964249595962) (lf 3422740499) (lf 3422740499)) (node (lf 105015642841255) (lf 1116985074618056744) (lf 105015642841255) (lf 105015642841255)) (node (lf 16711885013) (lf 9371954907919625748556) (lf 16711885013) (lf 16711885013)) (node (lf 2056427) (lf 6936777502612443775012) (lf 2056427) (lf 2056427))) (node (node (lf 319523) (lf 900803493189894168) (lf 319523) (lf 319523)) (node (lf 69823216672799) (lf 8265042159511796252716) (lf 69823216672799) (lf 69823216672799)) (node (lf 7315726437) (lf 950362887279837232) (lf 7315726437) (lf 7315726437)) (node (lf 3162411) (lf 9002857881465015205936) (lf 3162411) (lf 3162411))) (node (node (lf 1044928033423917192) (lf 7822284261949826400280) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 119311039013001) (lf 1080987063388209198) (lf 119311039013001) (lf 119311039013001)) (node (lf 8255299691) (lf 8707529812508821061644) (lf 8255299691) (lf 8255299691)) (lf 3178861)))) (node (node (node (node (lf 1204357) (lf 3383707) (lf 1204357) (lf 1204357)) (node (lf 59927477723179) (lf 9150512885654113337368) (lf 59927477723179) (lf 59927477723179)) (node (lf 12249124496039062568972) (lf 9150449851752004452406) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 16175177963) (lf 93467883945996) (lf 16175177963) (lf 16175177963))) (node (node (lf 2885804043) (lf 819749701120606252) (lf 2885804043) (lf 2885804043)) (node (lf 7583703085) (lf 927851479636181022) (lf 7583703085) (lf 7583703085)) (node (lf 134704738771141) (lf 8265060184905422045248) (lf 134704738771141) (lf 134704738771141)) (node (lf 16846315699) (lf 90169885884436) (lf 16846315699) (lf 16846315699))) (node (node (lf 3691241495) (lf 1008911880586788928) (lf 3691241495) (lf 3691241495)) (node (lf 991297) (lf 7600959370658021179432) (lf 991297) (lf 991297)) (node (lf 1826971) (lf 1044957718224109576) (lf 1826971) (lf 1826971)) (node (lf 140204310388927) (lf 6567833615037838524454) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 88859811084653856798556166) (lf 774702701878804504) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 46734412161093) (lf 9372062976718496792620) (lf 46734412161093) (lf 46734412161093)) (node (lf 7449927719) (lf 1728720) (lf 7449927719) (lf 7449927719)) (node (lf 3195205) (lf 134152364916786) (lf 3195205) (lf 3195205)))) (node (node (node (lf 4630585349) (lf 864780748853870616) (lf 4630585349) (lf 4630585349)) (node (lf 103915460059301) (lf 900812289282998302) (lf 103915460059301) (lf 103915460059301)) (node (lf 1062962225558880396) (lf 9371954895824997842998) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 1957999) (lf 8707709956493916209164) (lf 1957999) (lf 1957999))) (node (node (lf 13758472331) (lf 10939220014) (lf 13758472331) (lf 13758472331)) (node (lf 133602945163411) (lf 1144027563506122782) (lf 133602945163411) (lf 133602945163411)) (node (lf 1777875) (lf 9150666030031676768320) (lf 1777875) (lf 1777875)) (node (lf 8523800691) (lf 7010609506107596963860) (lf 8523800691) (lf 8523800691))) (node (node (lf 972861642219094152) (lf 954875282128011340) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 1548349) (lf 1008900880973807660) (lf 1548349) (lf 1548349)) (node (lf 1827023) (lf 14966439950) (lf 1827023) (lf 1827023)) (node (lf 3244301) (lf 9002803834970951778346) (lf 3244301) (lf 3244301))) (node (node (lf 26940786663433) (lf 927825091356901400) (lf 26940786663433) (lf 26940786663433)) (node (lf 1630279) (lf 131948912001070) (lf 1630279) (lf 1630279)) (node (lf 108807751488355205487820840) (lf 81372987424776) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (node (lf 3457359) (lf 127556100358206) (lf 3457359) (lf 3457359)))) (node (node (node (lf 1105927) (lf 107213926793246) (lf 1105927) (lf 1105927)) (node (lf 8707709974640019669132) (lf 3892690974) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 8191291231262545068174) (lf 1080973869248479290) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 9372026984762366017742) (lf 6272631653468280750094) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 13825597574) (lf 900827140072210486) (lf 13825597574) (lf 13825597574)) (node (lf 499733) (lf 7822194198753371848744) (lf 499733) (lf 499733)) (node (lf 6510288981) (lf 9150666034429723279432) (lf 6510288981) (lf 6510288981)) (node (lf 136905641238745) (lf 6936741473815424745508) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 10551960965571011592206) (lf 1117015863829921888) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 69823350956087) (lf 1116987273641410604) (lf 69823350956087) (lf 69823350956087)) (node (lf 1876163) (lf 1044957720103157796) (lf 1876163) (lf 1876163)) (node (lf 3473695) (lf 1044949474168602666) (lf 3473695) (lf 3473695))) (node (node (lf 92919941079177) (lf 864774695634288664) (lf 92919941079177) (lf 92919941079177)) (node (lf 12101532535098123534344) (lf 927853678659469358) (lf 12101532535098123534344) (lf 12101532535098123534344)) (node (lf 136905372803241) (lf 127552476479496) (lf 136905372803241) (lf 136905372803241)) (node (lf 3473761) (lf 134155988795496) (lf 3473761) (lf 3473761)))) (node (node (node (lf 4899282953) (lf 136350381572126) (lf 4899282953) (lf 4899282953)) (node (lf 34637770711055) (lf 105557411708958) (lf 34637770711055) (lf 34637770711055)) (node (lf 1080978823360118984) (lf 1144030862041055290) (lf 1080978823360118984) (lf 1080978823360118984)) (node (lf 132507192107241) (lf 8560145012202737745934) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 7748434236364146507923) (lf 116561319460922) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 105015642742935) (lf 9371765736944066543656) (lf 105015642742935) (lf 105015642742935)) (node (lf 15101272217) (lf 9150539936938691559502) (lf 15101272217) (lf 15101272217)) (node (lf 16846332093) (lf 9002812838871671652388) (lf 16846332093) (lf 16846332093))) (node (node (lf 1368227) (lf 1008889885857398808) (lf 1368227) (lf 1368227)) (node (lf 139650863194294) (lf 7822338316140471222316) (lf 139650863194294) (lf 139650863194294)) (node (lf 7315693605) (lf 1062965522348212272) (lf 7315693605) (lf 7315693605)) (node (lf 3326251) (lf 127555160834096) (lf 3326251) (lf 3326251))) (node (node (lf 90068884478223274941366282) (lf 7527172385566955733016) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 8560226109437932765320) (lf 1144046255204073518) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 16846266603) (lf 6493992581253686394892) (lf 16846266603) (lf 16846266603)) (lf 3342701)))) (node (node (node (node (lf 1204359) (lf 3506559) (lf 1204359) (lf 1204359)) (node (lf 59926672416805) (lf 9150539907251877609496) (lf 59926672416805) (lf 59926672416805)) (node (lf 130306155323595) (lf 7600977392753112088630) (lf 130306155323595) (lf 130306155323595)) (node (lf 15906726061) (lf 936845488911941644) (lf 15906726061) (lf 15906726061))) (node (node (lf 13624254603) (lf 864785697394393132) (lf 13624254603) (lf 13624254603)) (node (lf 91882494649641645491191848) (lf 1117002666804314142) (lf 91882494649641645491191848) (lf 91882494649641645491191848)) (node (lf 1098997070630109332) (lf 7822347334334842257472) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 8121131093) (lf 7010528441314304147476) (lf 8121131093) (lf 8121131093))) (node (node (lf 12282175639) (lf 1116998271643877440) (lf 12282175639) (lf 12282175639)) (node (lf 4362412057) (lf 7822338313941447966760) (lf 4362412057) (lf 4362412057)) (node (lf 2056395) (lf 792710505801580556) (lf 2056395) (lf 2056395)) (node (lf 1148553160883421374) (lf 7010564480006927826982) (lf 1148553160883421374) (lf 1148553160883421374))) (node (node (lf 127005875298439) (lf 7379472332187444281368) (lf 127005875298439) (lf 127005875298439)) (node (lf 97926681115943859833552900) (lf 918834384642424878) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 15638257831) (lf 15839420524) (lf 15638257831) (lf 15638257831)) (node (lf 3375433) (lf 107764756545596) (lf 3375433) (lf 3375433)))) (node (node (node (lf 4630683653) (lf 918841536568459288) (lf 4630683653) (lf 4630683653)) (node (lf 130303739125901) (lf 94561087356958) (lf 130303739125901) (lf 130303739125901)) (node (lf 12322848423038629232654) (lf 900825483422728250) (lf 12322848423038629232654) (lf 12322848423038629232654)) (node (lf 69826438094895) (lf 9002866868873060663308) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 918828891447050372) (lf 109964249595950) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 133052920774802) (lf 1144030862041055262) (lf 133052920774802) (lf 133052920774802)) (node (lf 1777815) (lf 7822338331533634011208) (lf 1777815) (lf 1777815)) (node (lf 16712130803) (lf 107762072190996) (lf 16712130803) (lf 16712130803))) (node (node (lf 1269899) (lf 1117004870861127756) (lf 1269899) (lf 1269899)) (node (lf 4362575917) (lf 819749694074175532) (lf 4362575917) (lf 4362575917)) (node (lf 1585320401457348696) (lf 1062965520469164052) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3440913) (lf 8560090984400371990570) (lf 3440913) (lf 3440913))) (node (node (lf 57727112241161) (lf 1116976278525034520) (lf 57727112241161) (lf 57727112241161)) (node (lf 15503794375) (lf 918839882200645678) (lf 15503794375) (lf 15503794375)) (node (lf 132506789404873) (lf 90169080578056) (lf 132506789404873) (lf 132506789404873)) (node (lf 3391829) (lf 1044949475913433156) (lf 3391829) (lf 3391829)))) (node (node (node (lf 9597689991) (lf 10939219998) (lf 9597689991) (lf 9597689991)) (node (lf 26941189349391) (lf 123151745138718) (lf 26941189349391) (lf 26941189349391)) (node (lf 114912858317001) (lf 1008918473160097850) (lf 114912858317001) (lf 114912858317001)) (node (lf 1144046262788341966) (lf 7010510423617259749390) (lf 1144046262788341966) (lf 1144046262788341966))) (node (node (lf 3288457225) (lf 1008913531129298998) (lf 3288457225) (lf 3288457225)) (node (lf 958485) (lf 9371720700947792756776) (lf 958485) (lf 958485)) (node (lf 6510288969) (lf 9150512914241415659596) (lf 6510288969) (lf 6510288969)) (node (lf 1121531563521933528) (lf 9002776810074652622884) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 86441664369572064459407374) (lf 1144046259834699888) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 34638576148527) (lf 7600923344060025405484) (lf 34638576148527) (lf 34638576148527)) (node (lf 1892547) (lf 1004399485067329574) (lf 1892547) (lf 1892547)) (node (lf 3195173) (lf 134151828045866) (lf 3195173) (lf 3195173))) (node (node (lf 128104447402121) (lf 954846689523875864) (lf 128104447402121) (lf 128104447402121)) (node (lf 110514274869385) (lf 1144026463994478638) (lf 110514274869385) (lf 110514274869385)) (node (lf 9150666052579048063144) (lf 936826797213990924) (lf 9150666052579048063144) (lf 9150666052579048063144)) (lf 3162467))) (node (node (node (lf 110512261111943) (lf 774711505823563816) (lf 110512261111943) (lf 110512261111943)) (node (lf 91277957943850287122169870) (lf 123151745237022) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 696403) (lf 1117024657037197370) (lf 696403) (lf 696403)) (node (lf 132507192074417) (lf 1071971070053826574) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 10182981044251920580612) (lf 136350381572154) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 1107986125593821334) (lf 927833887450021928) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 761931) (lf 9372026966613175435342) (lf 761931) (lf 761931)) (node (lf 16779215036) (lf 8707709969688055742500) (lf 16779215036) (lf 16779215036))) (node (node (lf 3020234789) (lf 6346436649659320827928) (lf 3020234789) (lf 3020234789)) (node (lf 1581121) (lf 7822347323339725979692) (lf 1581121) (lf 1581121)) (node (lf 16443580645) (lf 14966718512) (lf 16443580645) (lf 16443580645)) (node (lf 3326257) (lf 7010609522600271380530) (lf 3326257) (lf 3326257))) (node (node (lf 1053936882281627786) (lf 8855337958876459368472) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 1663051) (lf 927841584031416374) (lf 1663051) (lf 1663051)) (node (lf 16040943819) (lf 8707601870102859120652) (lf 16040943819) (lf 16040943819)) (lf 3375473)))) (node (node (node (node (lf 1335435) (lf 774708756306296856) (lf 1335435) (lf 1335435)) (node (lf 33538124849165) (lf 9371954879332323426328) (lf 33538124849165) (lf 33538124849165)) (node (lf 130305886871693) (lf 9150503894947532996662) (lf 130305886871693) (lf 130305886871693)) (node (lf 132507057823917) (lf 6936777489418304241676) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 11476885643) (lf 954857689941966892) (lf 11476885643) (lf 11476885643)) (node (lf 132504104607913) (lf 1008918473160097822) (lf 132504104607913) (lf 132504104607913)) (node (lf 974937) (lf 9371873836529263165504) (lf 974937) (lf 974937)) (node (lf 16712114405) (lf 6936768486617095995412) (lf 16712114405) (lf 16712114405))) (node (node (lf 1253401) (lf 918844288233209928) (lf 1253401) (lf 1253401)) (node (lf 34638710399027) (lf 9372026945722454507560) (lf 34638710399027) (lf 34638710399027)) (node (lf 6510321749) (lf 1004407179904008204) (lf 6510321749) (lf 6510321749)) (node (lf 3195139) (lf 8560145025396877279270) (lf 3195139) (lf 3195139))) (node (node (lf 8486322021408760414342) (lf 8855211858086892765208) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 117111478853765) (lf 1116992771199516718) (lf 117111478853765) (lf 117111478853765)) (node (lf 16577781927) (lf 16376389748) (lf 16577781927) (lf 16577781927)) (node (lf 3375437) (lf 127555966140476) (lf 3375437) (lf 3375437)))) (node (node (node (lf 11074084997) (lf 1008913529116033048) (lf 11074084997) (lf 11074084997)) (node (lf 103915728511117) (lf 900814488306286622) (lf 103915728511117) (lf 103915728511117)) (node (lf 131405666967755) (lf 1008911876090232890) (lf 131405666967755) (lf 131405666967755)) (node (lf 110621361578709332299202606) (lf 13959790604) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 3154370575) (lf 131954482479150) (lf 3154370575) (lf 3154370575)) (node (lf 958515) (lf 1117024657037197342) (lf 958515) (lf 958515)) (node (lf 1827015) (lf 9150512912042392404040) (lf 1827015) (lf 1827015)) (node (lf 17114783987) (lf 130851816718356) (lf 17114783987) (lf 17114783987))) (node (node (lf 10403094669) (lf 1144027565989544014) (lf 10403094669) (lf 10403094669)) (node (lf 1548461) (lf 8264961094718503436332) (lf 1548461) (lf 1548461)) (node (lf 15101272273) (lf 950356289404665892) (lf 15101272273) (lf 15101272273)) (node (lf 3277079) (lf 7231970447087142141994) (lf 3277079) (lf 3277079))) (node (node (lf 2751766537) (lf 7379517368183718068248) (lf 2751766537) (lf 2751766537)) (node (lf 15503777927) (lf 1080969471201902638) (lf 15503777927) (lf 15503777927)) (node (lf 128108608430249) (lf 8560081958509419560968) (lf 128108608430249) (lf 128108608430249)) (node (lf 3359063) (lf 134153572876356) (lf 3359063) (lf 3359063)))) (node (node (node (lf 11208351879) (lf 109964249595934) (lf 11208351879) (lf 11208351879)) (node (lf 61026184060967) (lf 100059450884126) (lf 61026184060967) (lf 61026184060967)) (node (lf 132505178595529) (lf 954876376337989690) (lf 132505178595529) (lf 132505178595529)) (node (lf 62129856946225) (lf 7010555459613533536270) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 149536802717704) (lf 1144021519950659638) (lf 149536802717704) (lf 149536802717704)) (node (lf 7852040213) (lf 900812289283047464) (lf 7852040213) (lf 7852040213)) (node (lf 5973286937) (lf 9150539935839179931724) (lf 5973286937) (lf 5973286937)) (node (lf 8523833459) (lf 8560081973902582349860) (lf 8523833459) (lf 8523833459))) (node (node (lf 15101075609) (lf 83565970964504) (lf 15101075609) (lf 15101075609)) (node (lf 69823216705583) (lf 9150449846254446313516) (lf 69823216705583) (lf 69823216705583)) (node (lf 1925283) (lf 1004406082405629994) (lf 1925283) (lf 1925283)) (node (lf 3162407) (lf 97868346441776) (lf 3162407) (lf 3162407))) (node (node (lf 128104984289417) (lf 1143997876692008984) (lf 128104984289417) (lf 128104984289417)) (node (lf 128107132035269) (lf 1144027563506122798) (lf 128107132035269) (lf 128107132035269)) (node (lf 9150666052578913616040) (lf 6493920523659648335884) (lf 9150666052578913616040) (lf 9150666052578913616040)) (lf 3211625))) (node (node (node (lf 756688309476966532) (lf 878301994170105896) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 35737416622121) (lf 900825483422728222) (lf 35737416622121) (lf 35737416622121)) (node (lf 1728659) (lf 7600959383852160712768) (lf 1728659) (lf 1728659)) (node (lf 132507057660081) (lf 130851414065166) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 10268876933) (lf 900825489529700416) (lf 10268876933) (lf 10268876933)) (node (lf 450585) (lf 7527136365566029725736) (lf 450585) (lf 450585)) (node (lf 1007699) (lf 9371954912317672259668) (lf 1007699) (lf 1007699)) (node (lf 2089087) (lf 104464611000356) (lf 2089087) (lf 2089087))) (node (node (lf 1026915284316102818) (lf 7379454317788934766616) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 12953559217) (lf 8855392013067104190508) (lf 12953559217) (lf 12953559217)) (node (lf 15906676933) (lf 1062972120223285308) (lf 15906676933) (lf 15906676933)) (node (lf 3506491) (lf 103366038880306) (lf 3506491) (lf 3506491))) (node (node (lf 26941055131685) (lf 7822338305145354944536) (lf 26941055131685) (lf 26941055131685)) (node (lf 15772262603) (lf 1116992771199549494) (lf 15772262603) (lf 15772262603)) (node (lf 9224444023324234301610) (lf 6494019602851450667020) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3252619))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3219847) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 24741897609229) (lf 7822347312344609701912) (lf 24741897609229) (lf 24741897609229)) (node (lf 1679437) (lf 7822284278442500816950) (lf 1679437) (lf 1679437)) (node (lf 110016382146554406048989228) (lf 936842190377009164) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 1138699) (lf 1144021519011135528) (lf 1138699) (lf 1138699)) (node (lf 3288703017) (lf 1080969471201902622) (lf 3288703017) (lf 3288703017)) (node (lf 102762974726248130400632852) (lf 9371846814931498893376) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 1085497268139327664) (lf 7010501419716539875348) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 1237015) (lf 927848738507571264) (lf 1237015) (lf 1237015)) (node (lf 8120623129) (lf 9150449844055423057960) (lf 8120623129) (lf 8120623129)) (node (lf 104576584825608356753915930) (lf 9372063014101892137072) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 115457101795695841518534718) (lf 134151425392676) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 30239724216359) (lf 8855193843688383250456) (lf 30239724216359) (lf 30239724216359)) (node (lf 1630403) (lf 9371954890327439704108) (lf 1630403) (lf 1630403)) (node (lf 1892455) (lf 1062972120357503038) (lf 1892455) (lf 1892455)) (node (lf 3506497) (lf 13960101938) (lf 3506497) (lf 3506497)))) (node (node (node (lf 1089541) (lf 878301993096364056) (lf 1089541) (lf 1089541)) (node (lf 103915728511147) (lf 92362064068638) (lf 103915728511147) (lf 103915728511147)) (node (lf 1062963875027697860) (lf 9371900852629469298742) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 15906676909) (lf 7231970430594467725324) (lf 15906676909) (lf 15906676909))) (node (node (lf 5167751181) (lf 1116987276527599660) (lf 5167751181) (lf 5167751181)) (node (lf 1080969475564863656) (lf 1008919572671741982) (lf 1080969475564863656) (lf 1080969475564863656)) (node (lf 581655) (lf 8855446067257749012544) (lf 581655) (lf 581655)) (node (lf 2023543) (lf 936846588960456724) (lf 2023543) (lf 2023543))) (node (node (lf 10268876937) (lf 1080973874818842696) (lf 10268876937) (lf 10268876937)) (node (lf 94905178124558541550665770) (lf 918828887084220460) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 1040479) (lf 950356287928270862) (lf 1040479) (lf 1040479)) (node (lf 3547567) (lf 7010555475006696325162) (lf 3547567) (lf 3547567))) (node (node (lf 22542605918217) (lf 864774695634190360) (lf 22542605918217) (lf 22542605918217)) (node (lf 8412634141899923931268) (lf 113254932627502) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 66528037642281) (lf 6493893499862860808200) (lf 66528037642281) (lf 66528037642281)) (node (lf 3359055) (lf 107764890763326) (lf 3359055) (lf 3359055)))) (node (node (node (lf 11074183301) (lf 1144003925751349272) (lf 11074183301) (lf 11074183301)) (node (lf 6936768500368374268044) (lf 1116987273641295902) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 131405532717199) (lf 927851479636181050) (lf 131405532717199) (lf 131405532717199)) (node (lf 140203907735759) (lf 6567707501054132387854) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 113259295359110) (lf 107214597996598) (lf 113259295359110) (lf 113259295359110)) (node (lf 7852154917) (lf 774711498777133096) (lf 7852154917) (lf 7852154917)) (node (lf 2023575) (lf 8855446071655795523656) (lf 2023575) (lf 2023575)) (node (lf 2039929) (lf 8560036937906308562980) (lf 2039929) (lf 2039929))) (node (node (lf 1548429) (lf 1144030866671910996) (lf 1548429) (lf 1548429)) (node (lf 69823350956091) (lf 954857684640153644) (lf 69823350956091) (lf 69823350956091)) (node (lf 1892581) (lf 1004407181514620964) (lf 1892581) (lf 1892581)) (node (lf 3359007) (lf 8707718980185845383210) (lf 3359007) (lf 3359007))) (node (node (lf 57727649128457) (lf 8855256894083166552088) (lf 57727649128457) (lf 57727649128457)) (node (lf 57729259970569) (lf 1008916274136809518) (lf 57729259970569) (lf 57729259970569)) (node (lf 136904835899561) (lf 107761266884616) (lf 136904835899561) (lf 136904835899561)) (node (lf 3375457) (lf 16376266868) (lf 3375457) (lf 3375457)))) (node (node (node (lf 1122313) (lf 123158389325854) (lf 1122313) (lf 1122313)) (node (lf 34637770743823) (lf 1080963973643681822) (lf 34637770743823) (lf 34637770743823)) (node (lf 132506252353737) (lf 1008922871206674490) (lf 132506252353737) (lf 132506252353737)) (node (lf 1657386792662171696) (lf 7010609502809062080526) (lf 1657386792662171696) (lf 1657386792662171696))) (node (node (lf 12013707411) (lf 112163272884282) (lf 12013707411) (lf 12013707411)) (node (lf 105015642841239) (lf 1144006672784932904) (lf 105015642841239) (lf 105015642841239)) (node (lf 14564368537) (lf 9150666036628746534988) (lf 14564368537) (lf 14564368537)) (node (lf 17114816755) (lf 7010564478907416199204) (lf 17114816755) (lf 17114816755))) (node (node (lf 352291) (lf 918817891967811608) (lf 352291) (lf 352291)) (node (lf 69823216607263) (lf 8855337969871575646252) (lf 69823216607263) (lf 69823216607263)) (node (lf 7047258181) (lf 1004406082808283184) (lf 7047258181) (lf 7047258181)) (node (lf 3195179) (lf 103365904662576) (lf 3195179) (lf 3195179))) (node (node (lf 1044931881915957384) (lf 8855301930079440338968) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 128107132035209) (lf 1117015860944044078) (lf 128107132035209) (lf 128107132035209)) (node (lf 7449960491) (lf 8781316788803793485836) (lf 7449960491) (lf 7449960491)) (lf 3195245)))) (node (node (node (node (lf 1335429) (lf 3408255) (lf 1335429) (lf 1335429)) (node (lf 59926403964941) (lf 9371873814539030609944) (lf 59926403964941) (lf 59926403964941)) (node (lf 12249124504285601153036) (lf 9371810780636921724982) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 132507057873101) (lf 6567833600744187363340) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 9597722763) (lf 878301994438541356) (lf 9597722763) (lf 9597722763)) (node (lf 4362477609) (lf 954873077803057182) (lf 4362477609) (lf 4362477609)) (node (lf 134704470204565) (lf 8855355995265201438784) (lf 134704470204565) (lf 134704470204565)) (node (lf 9224480056519836713138) (lf 91269397528596) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 84022336846697872777953286) (lf 1008913531800387648) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 335897) (lf 7822320299542938452008) (lf 335897) (lf 335897)) (node (lf 1728715) (lf 14161084424) (lf 1728715) (lf 1728715)) (node (lf 1148555360443678942) (lf 7010555472807673069606) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 88859811120682653817520134) (lf 6715389545532692463640) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 42336097181701) (lf 100059450884142) (lf 42336097181701) (lf 42336097181701)) (node (lf 16040927463) (lf 1827024) (lf 16040927463) (lf 16040927463)) (node (lf 3227973) (lf 8707718990081450033212) (lf 3227973) (lf 3227973)))) (node (node (node (lf 2483134469) (lf 878307490654584856) (lf 2483134469) (lf 2483134469)) (node (lf 95119232770189) (lf 927833887449874462) (lf 95119232770189) (lf 95119232770189)) (node (lf 1062963875027648652) (lf 9150666024534118629430) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 69826572574799) (lf 9002857861673805905932) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 11610988677) (lf 13086703662) (lf 11610988677) (lf 11610988677)) (node (lf 100067571941522) (lf 1008922871206674462) (lf 100067571941522) (lf 100067571941522)) (node (lf 1827033) (lf 9372026958916594040896) (lf 1827033) (lf 1827033)) (node (lf 7986896951) (lf 9002857866071852417044) (lf 7986896951) (lf 7986896951))) (node (node (lf 1269787) (lf 954875284275494988) (lf 1269787) (lf 1269787)) (node (lf 4362575931) (lf 1080958476085477420) (lf 4362575931) (lf 4362575931)) (node (lf 2089183) (lf 950356288330924052) (lf 2089183) (lf 2089183)) (node (lf 3293453) (lf 96768432144426) (lf 3293453) (lf 3293453))) (node (node (lf 57727649128487) (lf 954846689523777560) (lf 57727649128487) (lf 57727649128487)) (node (lf 5302198343) (lf 136347495383086) (lf 5302198343) (lf 5302198343)) (node (lf 108807456308923179341512744) (lf 6125057697579801018376) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3490127) (lf 129755123646526) (lf 3490127) (lf 3490127)))) (node (node (node (lf 2617319431) (lf 13086605342) (lf 2617319431) (lf 2617319431)) (node (lf 8707709976289488437388) (lf 105557411610654) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 8781650092566125297806) (lf 1117002666804314170) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 1144046262788374758) (lf 7010501416418004992014) (lf 1144046262788374758) (lf 1144046262788374758))) (node (node (lf 113259295359110) (lf 918841538581725238) (lf 113259295359110) (lf 113259295359110)) (node (lf 958525) (lf 8264916056523206393896) (lf 958525) (lf 958525)) (node (lf 5973385289) (lf 9372062992111659581512) (lf 5973385289) (lf 5973385289)) (node (lf 1121531563521933528) (lf 7010528450110397169700) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 10551960982613777399830) (lf 1117015865977405536) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 35738356146207) (lf 1144008871808286764) (lf 35738356146207) (lf 35738356146207)) (node (lf 1876131) (lf 1062972118612672548) (lf 1876131) (lf 1876131)) (node (lf 3490079) (lf 1062963872678117418) (lf 3490079) (lf 3490079))) (node (node (lf 128104447402149) (lf 900803493190123544) (lf 128104447402149) (lf 128104447402149)) (node (lf 12101532535098123517960) (lf 954875276826345518) (lf 12101532535098123517960) (lf 12101532535098123517960)) (node (lf 132506789159081) (lf 129751499767816) (lf 132506789159081) (lf 132506789159081)) (node (lf 3490145) (lf 130857722298476) (lf 3490145) (lf 3490145)))) (node (node (node (lf 79791760605869319544422404) (lf 136352529055774) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 61027123585063) (lf 109955995090974) (lf 61027123585063) (lf 61027123585063)) (node (lf 1080987069898670284) (lf 1080987063388209210) (lf 1080987069898670284) (lf 1080987069898670284)) (node (lf 132507192107217) (lf 104463134605326) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 1220629) (lf 123158389325882) (lf 1220629) (lf 1220629)) (node (lf 855784546461073558) (lf 864783491727310888) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 16711885001) (lf 9371900865823608832078) (lf 16711885001) (lf 16711885001)) (node (lf 16846266557) (lf 97867541135396) (lf 16846266557) (lf 16846266557))) (node (node (lf 1400995) (lf 1080947480969068568) (lf 1400995) (lf 1400995)) (node (lf 139650863194294) (lf 8265060173910305767468) (lf 139650863194294) (lf 139650863194294)) (node (lf 7852564549) (lf 1062972119417978928) (lf 7852564549) (lf 7852564549)) (node (lf 3408175) (lf 129754184122416) (lf 3408175) (lf 3408175))) (node (node (lf 129204227498123) (lf 7600959361861928157208) (lf 129204227498123) (lf 129204227498123)) (node (lf 8560262138234951729288) (lf 1144050653250650158) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 15906726091) (lf 6567779557548658819084) (lf 15906726091) (lf 15906726091)) (lf 3162479)))) (node (node (node (node (lf 1335431) (lf 3539327) (lf 1335431) (lf 1335431)) (node (lf 33538393350157) (lf 9371900836136794882072) (lf 33538393350157) (lf 33538393350157)) (node (lf 114912724082829) (lf 7822338321638029361206) (lf 114912724082829) (lf 114912724082829)) (node (lf 130307900154029) (lf 8707655913298387664908) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 10403045515) (lf 878307491996762156) (lf 10403045515) (lf 10403045515)) (node (lf 106114751766697) (lf 1144024264971190302) (lf 106114751766697) (lf 106114751766697)) (node (lf 1098995421161226388) (lf 8265069192104676802624) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 16712114419) (lf 8707628896098669903892) (lf 16712114419) (lf 16712114419))) (node (node (lf 12282159251) (lf 1116999922857476160) (lf 12282159251) (lf 12282159251)) (node (lf 8120705065) (lf 8855364989270316662824) (lf 8120705065) (lf 8120705065)) (node (lf 1663131) (lf 950356287794053132) (lf 1663131) (lf 1663131)) (node (lf 9408965512754617893054) (lf 8560090982201348735014) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 819747502366670982) (lf 7600833261072361553944) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 117111747322053) (lf 954863182198259758) (lf 117111747322053) (lf 117111747322053)) (node (lf 16577847527) (lf 15839518828) (lf 16577847527) (lf 16577847527)) (node (lf 3408201) (lf 1044949475376562236) (lf 3408201) (lf 3408201)))) (node (node (node (lf 4630814725) (lf 927848735823216664) (lf 4630814725) (lf 4630814725)) (node (lf 103915728511141) (lf 819749693805658142) (lf 103915728511141) (lf 103915728511141)) (node (lf 12322920488879339945998) (lf 918839882200645690) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 110621361578709332567834670) (lf 104463000387596) (lf 110621361578709332567834670) (lf 110621361578709332567834670))) (node (node (lf 1171471) (lf 112163272884270) (lf 1171471) (lf 1171471)) (node (lf 499763) (lf 1080987063388209182) (lf 499763) (lf 499763)) (node (lf 1728711) (lf 8265060189303468556360) (lf 1728711) (lf 1728711)) (node (lf 17114800375) (lf 13959856148) (lf 17114800375) (lf 17114800375))) (node (node (lf 1269909) (lf 954876383787122766) (lf 1269909) (lf 1269909)) (node (lf 12953559213) (lf 7084369473998944649260) (lf 12953559213) (lf 12953559213)) (node (lf 1585320401457348696) (lf 14161182740) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3457297) (lf 8707664936990316838954) (lf 3457297) (lf 3457297))) (node (node (lf 3288670245) (lf 1143997876691910680) (lf 3288670245) (lf 3288670245)) (node (lf 13490512007) (lf 927847081589604398) (lf 13490512007) (lf 13490512007)) (node (lf 132506789404841) (lf 6494001586253917896712) (lf 132506789404841) (lf 132506789404841)) (node (lf 3424597) (lf 1062963874422947908) (lf 3424597) (lf 3424597)))) (node (node (node (lf 11208302727) (lf 13086703646) (lf 11208302727) (lf 11208302727)) (node (lf 61026184060971) (lf 131948911902750) (lf 61026184060971) (lf 61026184060971)) (node (lf 123709085573325) (lf 1080976068271767610) (lf 123709085573325) (lf 123709085573325)) (node (lf 1144045712696983758) (lf 91268994875406) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 3288440841) (lf 1080963977066709046) (lf 3288440841) (lf 3288440841)) (node (lf 4093943829) (lf 819747494782418984) (lf 4093943829) (lf 4093943829)) (node (lf 8120967257) (lf 9371873843126332932172) (lf 8120967257) (lf 8120967257)) (node (lf 136905708339416) (lf 93469494558756) (lf 136905708339416) (lf 136905708339416))) (node (node (lf 1581209) (lf 1144050657881211000) (lf 1581209) (lf 1581209)) (node (lf 34638576148511) (lf 7822284272944942678060) (lf 34638576148511) (lf 34638576148511)) (node (lf 1892515) (lf 14966636582) (lf 1892515) (lf 1892515)) (node (lf 3227941) (lf 6936777509209513541680) (lf 3227941) (lf 3227941))) (node (node (lf 97318121808009) (lf 1008889885857628184) (lf 97318121808009) (lf 97318121808009)) (node (lf 114912455614601) (lf 954876376337989678) (lf 114912455614601) (lf 114912455614601)) (node (lf 8855486620552901755048) (lf 78074720927756) (lf 8855486620552901755048) (lf 8855486620552901755048)) (lf 3195235))) (node (node (node (lf 92919001325701) (lf 878296496611885096) (lf 92919001325701) (lf 92919001325701)) (node (lf 1450033) (lf 131948912001054) (lf 1450033) (lf 1450033)) (node (lf 1745107) (lf 1144046255204073530) (lf 1745107) (lf 1745107)) (node (lf 132507191877809) (lf 13959806990) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 10268876947) (lf 136352529055802) (lf 10268876947) (lf 10268876947)) (node (lf 1107989974220062870) (lf 1080956277062320168) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 1007709) (lf 9372062995410194464846) (lf 1007709) (lf 1007709)) (node (lf 16779149500) (lf 9002857874867945439268) (lf 16779149500) (lf 16779149500))) (node (node (lf 88255274378863047984037892) (lf 756688303369289752) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1441187619047702576) (lf 9150512896649229615148) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 15638241477) (lf 950363986925699122) (lf 15638241477) (lf 15638241477)) (node (lf 3359035) (lf 7231970451485188653106) (lf 3359035) (lf 3359035))) (node (node (lf 1053936882281627786) (lf 9150485864056349065240) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 5302231115) (lf 954863182198292534) (lf 5302231115) (lf 5302231115)) (node (lf 16040943787) (lf 9002749775282748817420) (lf 16040943787) (lf 16040943787)) (lf 3457393)))) (node (node (node (node (lf 1597579) (lf 878296495538143256) (lf 1597579) (lf 1597579)) (node (lf 59927477723173) (lf 9150666008041444212760) (lf 59927477723173) (lf 59927477723173)) (node (lf 130306155323589) (lf 9371864823832450269238) (lf 130306155323589) (lf 130306155323589)) (node (lf 16175177933) (lf 7010564465713276665868) (lf 16175177933) (lf 16175177933))) (node (node (lf 13624500363) (lf 954870334929666092) (lf 13624500363) (lf 13624500363)) (node (lf 105564995944616) (lf 1080976068271767582) (lf 105564995944616) (lf 105564995944616)) (node (lf 729111) (lf 8265096213702441074752) (lf 729111) (lf 729111)) (node (lf 16712114389) (lf 8707655917696434176020) (lf 16712114389) (lf 16712114389))) (node (node (lf 1677893641) (lf 927851485340483656) (lf 1677893641) (lf 1677893641)) (node (lf 34638710399019) (lf 9372062974519473537064) (lf 34638710399019) (lf 34638710399019)) (node (lf 6510321741) (lf 1062972117002059788) (lf 6510321741) (lf 6510321741)) (node (lf 3252619) (lf 130853024677926) (lf 3252619) (lf 3252619))) (node (node (lf 1035927981061849222) (lf 9150359763266782461976) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 125908377247941) (lf 1144014369366392878) (lf 125908377247941) (lf 125908377247941)) (node (lf 15503777959) (lf 5460866824533992112136) (lf 15503777959) (lf 15503777959)) (node (lf 3391821) (lf 129754989428796) (lf 3391821) (lf 3391821)))) (node (node (node (lf 13221568645) (lf 1080953530968047640) (lf 13221568645) (lf 13221568645)) (node (lf 130304812916909) (lf 927836086473162782) (lf 130304812916909) (lf 130304812916909)) (node (lf 114912858300559) (lf 1080969471201902650) (lf 114912858300559) (lf 114912858300559)) (node (lf 140203907735787) (lf 127552744914956) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 5301854223) (lf 136350381572142) (lf 5301854223) (lf 5301854223)) (node (lf 4094058533) (lf 1144046255204073502) (lf 4094058533) (lf 4094058533)) (node (lf 2023647) (lf 9371873840927309676616) (lf 2023647) (lf 2023647)) (node (lf 16577880247) (lf 134150351650836) (lf 16577880247) (lf 16577880247))) (node (node (lf 12684845205) (lf 1144027568137027662) (lf 12684845205) (lf 12684845205)) (node (lf 1564735) (lf 9150404810258172526636) (lf 1564735) (lf 1564735)) (node (lf 123709958062288) (lf 1004399484933111844) (lf 123709958062288) (lf 123709958062288)) (node (lf 3375385) (lf 936852087995072554) (lf 3375385) (lf 3375385))) (node (node (lf 7046766629) (lf 7527091320773662916632) (lf 7046766629) (lf 7046766629)) (node (lf 8486430125394151096454) (lf 1116998268757737518) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 136905372803301) (lf 96766150443016) (lf 136905372803301) (lf 136905372803301)) (node (lf 3424599) (lf 1062977069367787624) (lf 3424599) (lf 3424599)))) (node (node (node (lf 13355835527) (lf 112163272884254) (lf 13355835527) (lf 13355835527)) (node (lf 34637904994319) (lf 864791188308672542) (lf 34637904994319) (lf 34637904994319)) (node (lf 132506252353743) (lf 1008919572671742010) (lf 132506252353743) (lf 132506252353743)) (node (lf 62129856913457) (lf 936845489046159374) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 149536802701320) (lf 105564055535674) (lf 149536802701320) (lf 149536802701320)) (node (lf 1499191) (lf 927833887449923624) (lf 1499191) (lf 1499191)) (node (lf 8120901657) (lf 9371900864724097204300) (lf 8120901657) (lf 8120901657)) (node (lf 8523833403) (lf 8707655926492527198244) (lf 8523833403) (lf 8523833403))) (node (node (lf 15033958552) (lf 819738698689265688) (lf 15033958552) (lf 15033958552)) (node (lf 69823216705567) (lf 9371810775139363586092) (lf 69823216705567) (lf 69823216705567)) (node (lf 1990851) (lf 122609506533418) (lf 1990851) (lf 1990851)) (node (lf 3211559) (lf 7231970450385677025328) (lf 3211559) (lf 3211559))) (node (node (lf 792726454291169416) (lf 7379562404179991855128) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 114912455598217) (lf 1008922871206674478) (lf 114912455598217) (lf 114912455598217)) (node (lf 1925227) (lf 6936642381429482881036) (lf 1925227) (lf 1925227)) (lf 3228009))) (node (node (node (lf 900803497552822404) (lf 92369915953192) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 3288719401) (lf 918839882200645662) (lf 3288719401) (lf 3288719401)) (node (lf 1744981) (lf 7822320312737077985344) (lf 1744981) (lf 1744981)) (node (lf 132506789224625) (lf 6272631656766815633428) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 14295441557) (lf 900827140743299136) (lf 14295441557) (lf 14295441557)) (node (lf 991287) (lf 7600923341861002149928) (lf 991287) (lf 991287)) (node (lf 679963) (lf 9150666041026793046100) (lf 679963) (lf 679963)) (node (lf 14093884496544902529118) (lf 1062963872275464228) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 8412490009117514285188) (lf 7527028270378879615000) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 106115624304816) (lf 9150539918246993887276) (lf 106115624304816) (lf 106115624304816)) (node (lf 15906676901) (lf 12617146428) (lf 15906676901) (lf 15906676901)) (node (lf 3522875) (lf 7231979458684443410482) (lf 3522875) (lf 3522875))) (node (node (lf 33538393350187) (lf 8265060162915189489688) (lf 33538393350187) (lf 33538393350187)) (node (lf 15772278987) (lf 1144014369366425654) (lf 15772278987) (lf 15772278987)) (node (lf 1941613) (lf 6567806579146423091212) (lf 1941613) (lf 1941613)) (lf 3408249))))) (node (node (node (node (node (lf 1106053) (lf 3416479) (lf 1106053) (lf 1106053)) (node (lf 59926403964965) (lf 8265069170114444247064) (lf 59926403964965) (lf 59926403964965)) (node (lf 59928551661581) (lf 8265006136212335362102) (lf 59928551661581) (lf 59928551661581)) (node (lf 13429720636300764741676) (lf 8707628891700623392780) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 1006739467) (lf 94568939110444) (lf 1006739467) (lf 1006739467)) (node (lf 4362477613) (lf 1116998268757737502) (lf 4362477613) (lf 4362477613)) (node (lf 102762974708232082422267924) (lf 7600977398250670227520) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 16577896691) (lf 936838892378947604) (lf 16577896691) (lf 16577896691))) (node (node (lf 2080579607) (lf 954868685058244672) (lf 2080579607) (lf 2080579607)) (node (lf 532521) (lf 9371810772940340330536) (lf 532521) (lf 532521)) (node (lf 1827019) (lf 1004392885984198664) (lf 1827019) (lf 1827019)) (node (lf 140204578889919) (lf 6567806593440074252326) (lf 140204578889919) (lf 140204578889919))) (node (node (lf 88858040197222780681601030) (lf 9150341748868272947224) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 1663171) (lf 9150666019036560490540) (lf 1663171) (lf 1663171)) (node (lf 7449944167) (lf 130856850686062) (lf 7449944167) (lf 7449944167)) (node (lf 3522881) (lf 129754318340146) (lf 3522881) (lf 3522881)))) (node (node (node (lf 872488965) (lf 89620398686232) (lf 872488965) (lf 872488965)) (node (lf 97318390292621) (lf 92362869375006) (lf 97318390292621) (lf 97318390292621)) (node (lf 936861435992506508) (lf 8855446061760190873654) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 15906480301) (lf 936852085981806604) (lf 15906480301) (lf 15906480301))) (node (node (lf 9887797121270128132100) (lf 100066497314862) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 1466419) (lf 1080977167783411742) (lf 1466419) (lf 1466419)) (node (lf 974871) (lf 9150593972437638709312) (lf 974871) (lf 974871)) (node (lf 8523817079) (lf 9002812830075578630164) (lf 8523817079) (lf 8523817079))) (node (node (lf 14563877013) (lf 1117002669690388552) (lf 14563877013) (lf 14563877013)) (node (lf 94905178124558541550665754) (lf 927836086473179180) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 778271) (lf 122609506304014) (lf 778271) (lf 778271)) (node (lf 3326217) (lf 7231916403891613597738) (lf 3326217) (lf 3326217))) (node (node (lf 57727112241189) (lf 900803493190025240) (lf 57727112241189) (lf 57727112241189)) (node (lf 8412670170696942895236) (lf 116553870164014) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 62129453998121) (lf 936826796945555464) (lf 62129453998121) (lf 62129453998121)) (node (lf 3408207) (lf 1044949475510779966) (lf 3408207) (lf 3408207)))) (node (node (node (lf 13221666949) (lf 1144021517937393688) (lf 13221666949) (lf 13221666949)) (node (lf 8707709976289488486564) (lf 1144008871808172062) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 131405532684431) (lf 954873077803057210) (lf 131405532684431) (lf 131405532684431)) (node (lf 140203773485263) (lf 6936642382528994508814) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 113259295359110) (lf 864791194952532022) (lf 113259295359110) (lf 113259295359110)) (node (lf 7852154901) (lf 7084324435803647606824) (lf 7852154901) (lf 7852154901)) (node (lf 9076798002143725928598) (lf 9150593976835685220424) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 8121131113) (lf 6494019616045590200356) (lf 8121131113) (lf 8121131113))) (node (node (lf 12684796045) (lf 1080987066810892384) (lf 12684796045) (lf 12684796045)) (node (lf 35738356211759) (lf 1008900880973905964) (lf 35738356211759) (lf 35738356211759)) (node (lf 1925349) (lf 116012436717604) (lf 1925349) (lf 1925349)) (node (lf 3408159) (lf 104465013653546) (lf 3408159) (lf 3408159))) (node (node (lf 7046766601) (lf 9150404799263056248856) (lf 7046766601) (lf 7046766601)) (node (lf 12101532535098123534404) (lf 1117002666804314158) (lf 12101532535098123534404) (lf 12101532535098123534404)) (node (lf 128108474212521) (lf 1062963870396416008) (lf 128108474212521) (lf 128108474212521)) (node (lf 3408225) (lf 129757942218856) (lf 3408225) (lf 3408225)))) (node (node (node (lf 2751668233) (lf 131952334995486) (lf 2751668233) (lf 2751668233)) (node (lf 61027123585067) (lf 1116992771199516702) (lf 61027123585067) (lf 61027123585067)) (node (lf 8855446076609906966728) (lf 1080980466318344250) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 1657386792662138928) (lf 7231970431693979353102) (lf 1657386792662138928) (lf 1657386792662138928))) (node (node (lf 12013723795) (lf 113260637044794) (lf 12013723795) (lf 12013723795)) (node (lf 135802505322675) (lf 819747495050919976) (lf 135802505322675) (lf 135802505322675)) (node (lf 15101272265) (lf 9372062994310682837068) (lf 15101272265) (lf 15101272265)) (node (lf 17114816747) (lf 936846590034198564) (lf 17114816747) (lf 17114816747))) (node (node (lf 417827) (lf 927825091356770328) (lf 417827) (lf 417827)) (node (lf 140200686117047) (lf 9150485875051465343020) (lf 140200686117047) (lf 140200686117047)) (node (lf 7047258149) (lf 1004407182319927344) (lf 7047258149) (lf 7047258149)) (node (lf 3244331) (lf 104465416306736) (lf 3244331) (lf 3244331))) (node (node (lf 1044931881915941000) (lf 9150449835259330035736) (lf 1044931881915941000) (lf 1044931881915941000)) (node (lf 8560262142083443769540) (lf 1144037459110920238) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 7181262891) (lf 81373255860236) (lf 7181262891) (lf 7181262891)) (lf 3244397)))) (node (node (node (node (lf 1597573) (lf 3441023) (lf 1597573) (lf 1597573)) (node (lf 33538393350181) (lf 8265096191712208519192) (lf 33538393350181) (lf 33538393350181)) (node (lf 12249124504285601103884) (lf 9150485880549023481910) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 132507057873069) (lf 6936768482219049484300) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 10403029131) (lf 94568939208748) (lf 10403029131) (lf 10403029131)) (node (lf 7583703081) (lf 1008916274136809502) (lf 7583703081) (lf 7583703081)) (node (lf 1098997070630109380) (lf 9150503900445091135552) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 2007157) (lf 6494019607249497178132) (lf 2007157) (lf 2007157))) (node (node (lf 10268893331) (lf 1080969474624847936) (lf 10268893331) (lf 10268893331)) (node (lf 991273) (lf 8265042157312772997160) (lf 991273) (lf 991273)) (node (lf 2056403) (lf 950340894631034892) (lf 2056403) (lf 2056403)) (node (lf 1148555360443547838) (lf 8560081975002093977638) (lf 1148555360443547838) (lf 1148555360443547838))) (node (node (lf 100616656707719) (lf 774702702684110872) (lf 100616656707719) (lf 100616656707719)) (node (lf 97926681079912863791333380) (lf 864791188308672558) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 16577798375) (lf 15571083368) (lf 16577798375) (lf 16577798375)) (node (lf 3293509) (lf 9002866895261339729980) (lf 3293509) (lf 3293509)))) (node (node (node (lf 4630618117) (lf 900827138058944536) (lf 4630618117) (lf 4630618117)) (node (lf 130303739125925) (lf 1116985074618007582) (lf 130303739125925) (lf 130303739125925)) (node (lf 1695823) (lf 9372026953419035902006) (lf 1695823) (lf 1695823)) (node (lf 69826572574767) (lf 103363488743436) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 13758472325) (lf 105564055535662) (lf 13758472325) (lf 13758472325)) (node (lf 133053122240674) (lf 1080980466318344222) (lf 133053122240674) (lf 133053122240674)) (node (lf 1777863) (lf 9372062987713613070400) (lf 1777863) (lf 1777863)) (node (lf 8523800679) (lf 103364025614356) (lf 8523800679) (lf 8523800679))) (node (node (lf 3959676955) (lf 1008918479804039244) (lf 3959676955) (lf 3959676955)) (node (lf 35738222026797) (lf 1116987273641312300) (lf 35738222026797) (lf 35738222026797)) (node (lf 1843297) (lf 1004399483859370004) (lf 1843297) (lf 1843297)) (node (lf 3326221) (lf 6936777505910978658346) (lf 3326221) (lf 3326221))) (node (node (lf 2751782921) (lf 1008889885857529880) (lf 2751782921) (lf 2751782921)) (node (lf 6912811079) (lf 139646432919598) (lf 6912811079) (lf 6912811079)) (node (lf 108807751456828358694338600) (lf 6493992579054663139336) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3539279) (lf 130854635290686) (lf 3539279) (lf 3539279)))) (node (node (node (lf 2617368583) (lf 100066497314846) (lf 2617368583) (lf 2617368583)) (node (lf 26941189349415) (lf 109955994992670) (lf 26941189349415) (lf 26941189349415)) (node (lf 8781650092566125265038) (lf 1144024264971190330) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 1080995317913796814) (lf 90169483231246) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 1006739465) (lf 927848737836482614) (lf 1006739465) (lf 1006739465)) (node (lf 303125) (lf 8855211866882985787432) (lf 303125) (lf 303125)) (node (lf 8120901717) (lf 7822347340931912024140) (lf 8120901717) (lf 8120901717)) (node (lf 136905708437736) (lf 936842191987621924) (lf 136905708437736) (lf 136905708437736))) (node (node (lf 10551960982613777399822) (lf 1144037463741677664) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 69823350956079) (lf 7379562415175108132908) (lf 69823350956079) (lf 69823350956079)) (node (lf 1925351) (lf 14161313828) (lf 1925351) (lf 1925351)) (node (lf 3522847) (lf 13960036394) (lf 3522847) (lf 3522847))) (node (node (lf 97318121824393) (lf 918817891968040984) (lf 97318121824393) (lf 97318121824393)) (node (lf 114912455614661) (lf 1008918473160097838) (lf 114912455614661) (lf 114912455614661)) (node (lf 136904835670185) (lf 130851011411976) (lf 136904835670185) (lf 136904835670185)) (node (lf 3514795) (lf 134156257230956) (lf 3514795) (lf 3514795)))) (node (node (node (lf 92919001325703) (lf 139648916504606) (lf 92919001325703) (lf 92919001325703)) (node (lf 61026049777679) (lf 112155286781982) (lf 61026049777679) (lf 61026049777679)) (node (lf 1080987069898670280) (lf 1117015860944044090) (lf 1080987069898670280) (lf 1080987069898670280)) (node (lf 132507192107185) (lf 936856484162600974) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 5704425491) (lf 131952334995514) (lf 5704425491) (lf 5704425491)) (node (lf 1107989974220161190) (lf 900812289283145768) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 14564270233) (lf 9150593980134220103758) (lf 14564270233) (lf 14564270233)) (node (lf 16443613373) (lf 7010609514903689986084) (lf 16443613373) (lf 16443613373))) (node (node (lf 1466531) (lf 1116976278524903448) (lf 1466531) (lf 1466531)) (node (lf 17047224511) (lf 9150503889449974857772) (lf 17047224511) (lf 17047224511)) (node (lf 6778560549) (lf 1098994319367241776) (lf 6778560549) (lf 6778560549)) (node (lf 3457327) (lf 130853695766576) (lf 3457327) (lf 3457327))) (node (node (lf 94569476931722) (lf 7822320290746845429784) (lf 94569476931722) (lf 94569476931722)) (node (lf 8560262142083443769480) (lf 864791188308705334) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 15906726059) (lf 6936714439023520940044) (lf 15906726059) (lf 15906726059)) (lf 3285391)))) (node (node (node (node (lf 1597575) (lf 89620398456856) (lf 1597575) (lf 1597575)) (node (lf 59927477755949) (lf 8855446045267516456984) (lf 59927477755949) (lf 59927477755949)) (node (lf 130305886871749) (lf 8265060179407863906358) (lf 130305886871749) (lf 130305886871749)) (node (lf 16175177957) (lf 9002803818478277361676) (lf 16175177957) (lf 16175177957))) (node (node (lf 11476787339) (lf 900814494413422636) (lf 11476787339) (lf 11476787339)) (node (lf 132503030833321) (lf 927853678659469342) (lf 132503030833321) (lf 132503030833321)) (node (lf 729171) (lf 8855365002464456196160) (lf 729171) (lf 729171)) (node (lf 136905641320661) (lf 93468420816916) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 12282159239) (lf 1144019869408149568) (lf 12282159239) (lf 12282159239)) (node (lf 8120705049) (lf 9371873823335123632168) (lf 8120705049) (lf 8120705049)) (node (lf 2056347) (lf 1004406080392364044) (lf 2056347) (lf 2056347)) (node (lf 3162371) (lf 7010609516003201613862) (lf 3162371) (lf 3162371))) (node (node (lf 1035927981128999074) (lf 7822194189957278826520) (lf 1035927981128999074) (lf 1035927981128999074)) (node (lf 125907840344261) (lf 1008906378532012078) (lf 125907840344261) (lf 125907840344261)) (node (lf 16040911047) (lf 15973736558) (lf 16040911047) (lf 16040911047)) (node (lf 3424585) (lf 1062963873886076988) (lf 3424585) (lf 3424585)))) (node (node (node (lf 9463472261) (lf 954870333587488792) (lf 9463472261) (lf 9463472261)) (node (lf 97318390243469) (lf 94561892663326) (lf 97318390243469) (lf 97318390243469)) (node (lf 12322920488879339913230) (lf 927847081589604410) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 110620845065368920025317422) (lf 1062963870664851468) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 5301723147) (lf 116561319460910) (lf 5301723147) (lf 5301723147)) (node (lf 417829) (lf 1117015860944044062) (lf 417829) (lf 417829)) (node (lf 2023635) (lf 7822347338732888768584) (lf 2023635) (lf 2023635)) (node (lf 16712130791) (lf 127553281785876) (lf 16712130791) (lf 16712130791))) (node (node (lf 1269901) (lf 1008919579315667022) (lf 1269901) (lf 1269901)) (node (lf 12953559213) (lf 7527091331768779194412) (lf 12953559213) (lf 12953559213)) (node (lf 193520556818524) (lf 1004393987374891044) (lf 193520556818524) (lf 193520556818524)) (node (lf 3522833) (lf 97867943788586) (lf 3522833) (lf 3522833))) (node (node (lf 26940786647049) (lf 819738698957897752) (lf 26940786647049) (lf 26940786647049)) (node (lf 15503843527) (lf 954868679756480558) (lf 15503843527) (lf 15503843527)) (node (lf 136904835915977) (lf 8560036922513145774088) (lf 136904835915977) (lf 136904835915977)) (node (lf 3473749) (lf 13960249412) (lf 3473749) (lf 3473749)))) (node (node (node (lf 13355786375) (lf 105564055535646) (lf 13355786375) (lf 13355786375)) (node (lf 34637904994343) (lf 136347495284766) (lf 34637904994343) (lf 34637904994343)) (node (lf 132505178595533) (lf 1117004865827602490) (lf 132505178595533) (lf 132505178595533)) (node (lf 1974385) (lf 6494019603950962294798) (lf 1974385) (lf 1974385))) (node (node (lf 149534520999944) (lf 1116992774085738550) (lf 149534520999944) (lf 149534520999944)) (node (lf 7852236837) (lf 92362869424168) (lf 7852236837) (lf 7852236837)) (node (lf 6510288921) (lf 8265096220299510841420) (lf 6510288921) (lf 6510288921)) (node (lf 136905574121688) (lf 6567833613938326896676) (lf 136905574121688) (lf 136905574121688))) (node (node (lf 1843353) (lf 756688302966554648) (lf 1843353) (lf 1843353)) (node (lf 69823216705591) (lf 8265006130714777223212) (lf 69823216705591) (lf 69823216705591)) (node (lf 1990891) (lf 950356289807319082) (lf 1990891) (lf 1990891)) (node (lf 3309861) (lf 7010564485504485965872) (lf 3309861) (lf 3309861))) (node (node (lf 128104984289445) (lf 1080947480969297944) (lf 128104984289445) (lf 128104984289445)) (node (lf 128106595147913) (lf 1080977167783411758) (lf 128106595147913) (lf 128106595147913)) (node (lf 9150634525732254580904) (lf 6051198665889813790732) (lf 9150634525732254580904) (lf 9150634525732254580904)) (lf 3228003))) (node (node (node (lf 110511187370117) (lf 92369915854888) (lf 110511187370117) (lf 110511187370117)) (node (lf 35737416622125) (lf 136347495383070) (lf 35737416622125) (lf 35737416622125)) (node (lf 1728707) (lf 1144050653250650170) (lf 1728707) (lf 1728707)) (node (lf 132507057856721) (lf 127552879132686) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 117108257235091) (lf 139648916504634) (lf 117108257235091) (lf 117108257235091)) (node (lf 9076653868811560468630) (lf 1144006672785031208) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 761883) (lf 8855446078252865290324) (lf 761883) (lf 761883)) (node (lf 137455329968316) (lf 103365099356196) (lf 137455329968316) (lf 137455329968316))) (node (node (lf 95119098552453) (lf 756688304174596120) (lf 95119098552453) (lf 95119098552453)) (node (lf 12953575613) (lf 9371873825534146887724) (lf 12953575613) (lf 12953575613)) (node (lf 15638241445) (lf 122609506680892) (lf 15638241445) (lf 15638241445)) (node (lf 3391803) (lf 8560136024794692288562) (lf 3391803) (lf 3391803))) (node (node (lf 128654337392778) (lf 9371846792941266337816) (lf 128654337392778) (lf 128654337392778)) (node (lf 5167996939) (lf 1008906378532044854) (lf 5167996939) (lf 5167996939)) (node (lf 16846250155) (lf 90169349013516) (lf 16846250155) (lf 16846250155)) (lf 3482023)))) (node (node (node (node (lf 1335443) (lf 89620398587928) (lf 1335443) (lf 1335443)) (node (lf 59926403915789) (lf 9372026936926361485336) (lf 59926403915789) (lf 59926403915789)) (node (lf 114912724033677) (lf 9371873831031705026614) (lf 114912724033677) (lf 114912724033677)) (node (lf 16175177901) (lf 8707664920497642422284) (lf 16175177901) (lf 16175177901))) (node (node (lf 7453250302387237781643) (lf 1008900885470511148) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 131953275011240) (lf 1117004865827602462) (lf 131953275011240) (lf 131953275011240)) (node (lf 680007) (lf 8855392024062220468288) (lf 680007) (lf 680007)) (node (lf 136905641205973) (lf 96766955749396) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 10330573011789929414664) (lf 954873083104755784) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 33539064487979) (lf 819749693805674540) (lf 33539064487979) (lf 33539064487979)) (node (lf 6241820749) (lf 1098994316951322636) (lf 6241820749) (lf 6241820749)) (node (lf 3260675) (lf 134151559610406) (lf 3260675) (lf 3260675))) (node (node (lf 1384489) (lf 9371720692151699734552) (lf 1384489) (lf 1384489)) (node (lf 117111747289221) (lf 105557411708974) (lf 117111747289221) (lf 117111747289221)) (node (lf 9076870068535266164902) (lf 7231754255613330292744) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3457357) (lf 130854501072956) (lf 3457357) (lf 3457357)))) (node (node (node (lf 10000375941) (lf 1080971123154092056) (lf 10000375941) (lf 10000375941)) (node (lf 130304007577741) (lf 954857684640038942) (lf 130304007577741) (lf 130304007577741)) (node (lf 131405666967751) (lf 1116998268757737530) (lf 131405666967751) (lf 131405666967751)) (node (lf 132507192090831) (lf 129751768203276) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 5301985295) (lf 136352529055790) (lf 5301985295) (lf 5301985295)) (node (lf 4094058517) (lf 1144050653250650142) (lf 4094058517) (lf 4094058517)) (node (lf 1826967) (lf 8265096218100487585864) (lf 1826967) (lf 1826967)) (node (lf 17114783975) (lf 6494001601647080685604) (lf 17114783975) (lf 17114783975))) (node (node (lf 12684845197) (lf 1008922877850550356) (lf 12684845197) (lf 12684845197)) (node (lf 35738356244535) (lf 9371765739143089799212) (lf 35738356244535) (lf 35738356244535)) (node (lf 843877) (lf 950362886474530852) (lf 843877) (lf 843877)) (node (lf 3408153) (lf 8707709972986590625834) (lf 3408153) (lf 3408153))) (node (node (lf 57727112224777) (lf 7600878297068635340824) (lf 57727112224777) (lf 57727112224777)) (node (lf 1646665) (lf 1144019866924613678) (lf 1646665) (lf 1646665)) (node (lf 132506789388489) (lf 97865662087176) (lf 132506789388489) (lf 132506789388489)) (node (lf 3359067) (lf 1071984268622545000) (lf 3359067) (lf 3359067)))) (node (node (node (lf 11208417415) (lf 113262784528414) (lf 11208417415) (lf 11208417415)) (node (lf 34637770743847) (lf 900819985864507422) (lf 34637770743847) (lf 34637770743847)) (node (lf 123709085556937) (lf 1080977167783411770) (lf 123709085556937) (lf 123709085556937)) (node (lf 62129722695729) (lf 96766553096206) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 1204243) (lf 107215269134394) (lf 1204243) (lf 1204243)) (node (lf 3691405351) (lf 1008898681950552104) (lf 3691405351) (lf 3691405351)) (node (lf 15101272277) (lf 8855446073854818779212) (lf 15101272277) (lf 15101272277)) (node (lf 2089211) (lf 9002803831672416895012) (lf 2089211) (lf 2089211))) (node (node (lf 1335331) (lf 83566776270872) (lf 1335331) (lf 1335331)) (node (lf 34638307647519) (lf 7527172396562072010796) (lf 34638307647519) (lf 34638307647519)) (node (lf 1990819) (lf 14161362986) (lf 1990819) (lf 1990819)) (node (lf 3227943) (lf 936852088397725744) (lf 3227943) (lf 3227943))) (node (node (lf 1044931881915957412) (lf 7527136356769936703512) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 128107668906181) (lf 1117009263874179118) (lf 128107668906181) (lf 128107668906181)) (node (lf 7449976939) (lf 7010429357724455305228) (lf 7449976939) (lf 7449976939)) (lf 3309929))) (node (node (node (lf 900812293645844612) (lf 878307491728326696) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 4362477615) (lf 927847081589604382) (lf 4362477615) (lf 4362477615)) (node (lf 64327135043605) (lf 8265042170506912530496) (lf 64327135043605) (lf 64327135043605)) (node (lf 1085498367919587504) (lf 6493992585651732906004) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 117108257235077) (lf 918839888039215168) (lf 117108257235077) (lf 117108257235077)) (node (lf 4362526745) (lf 7822284270745919422504) (lf 4362526745) (lf 4362526745)) (node (lf 1007691) (lf 9150666047623862812768) (lf 1007691) (lf 1007691)) (node (lf 14093884496544902398014) (lf 13959987236) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 1026913085091496068) (lf 7600815246673852039192) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 1597507) (lf 9371900847131911159852) (lf 1597507) (lf 1597507)) (node (lf 16443547845) (lf 14161510460) (lf 16443547845) (lf 16443547845)) (node (lf 3350935) (lf 8560145031993947045938) (lf 3350935) (lf 3350935))) (node (node (lf 26941055131661) (lf 8855355973274968883224) (lf 26941055131661) (lf 26941055131661)) (node (lf 13893197963) (lf 7379562420672666271798) (lf 13893197963) (lf 13893197963)) (node (lf 62129722466349) (lf 6936741460621285212172) (lf 62129722466349) (lf 62129722466349)) (lf 3424633))))))
set_option maxRecDepth 524288 in
private def p31320 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1d3a891c3632209448616b8eeca23f20043a0511d8d6e44663598560a20b438c569852510e6446407d88091026202c3e787c50e9a441427b8fdaa21b438c5698ac50dba44347fa80faa2371e043c2880b0f9e1d143e6814d09ee14d288cd0e315a61494439850309ea3f6c8779104a16b42d440451178c8a1122875c521025e14cc3e2880b020e0d6487550efa1de1d1288ac6e70dca1582889c4790dca1a32872c74d21ca0dd2888c4750925443e1ca848ea20b14847f085351596132426b84752209443608590cca2171e1485b814ea21311d424751078f9e1f32882c973220703f4249510181ca0ab2041c107219902060408007010543c627884e309d225cc5658acd0a42146c29850e38dbe438a85ec5bd2179438e35a852d10e61c3437886d10d9e13b43fdc58d0ae21fea868c4f10da12b3e24e853490e743c456986df21e22b4c35a852d0e1a18ac34e8acb21a225cc27890e3158e43c456986b502ae2b347f087cd0f9e1fe44398acf0522199c87fc5a10da943f6239887581e21212439d0f115a621cc43a90f98d6a14b434a869b0dbe43e287dc6df0e1d43e638690f78c7a19042b050f1958a1a748788acaa1eb18bc38050f3899611cc08380f1029a430424250f194461b741ae812f21da2b3428d84cb21d3149487450ef90161f12876c15902ae2b1c1848972a187149486150eb8e8a0532874c5350f8a202c861c7451012430a868d0e321a1439e3e690e58f9e1e12871c15512e61a745658159159a1a3c86750e189da172436a50df8f8a43764058808a1b7187437a50d98a4a1ac41a586fea1af1f147f050d58596047a07dc5250d620d8c37f40f581f603d401150d387620fba868c309158d433e26890c988e6146c86450cd8a4e0d0c097814ca19303c486447b3879a1e563d988070f291ed640087b4a19711cc26590c9890a431e8048fe0a18b201c406473f8f66201c39f50c3829a129c37f50c18f66201c3a350bf8b1a1c3285ec6b50a5a16c42b086e70c7a1c3285dc0bd01b542e634a869b0ac142de3e7874ca16b202c3c04175806a05d2859c4e1092142c61ca8490a15f024482250ad8b3a166c26350358aae156c81a50ab8ab6153c02a8198a15315c42e950a78ae218a2852c48d0d4507d62f78091046607d2851c09b0a3142862c681e2a13f13b4263509d8bde07c23f5c16f0fd5426e2f28269011607aa84cc59303a241ca811c4af0962408a84bc08b04c207aa84ac16f05c6065a849c09703e5424600380c28f8705bc34482b08f1f1f0c3c7508f8eb61d42846c41b0a31422e20c8518a11317843035087844e07d2842c089014d406627084c68ff719ac2ea46d7808e4062367c6cf09621b5a3eec7fb0fb9420e384864ca1031d9c38e90408e2f1c5c002471b8e36001283fc5f70a313f4e3fd87e687530e0c21183a88adb0e042b6847f07251d0e0b48fd2882f105c28c47258e4a1d0a83ec513085105fe0b4857702fd41ee2be907982d205fa83bc383075141d603084c6a0e7016c0cc50718b0205ee0b4817aa08f05a482347eb81ca4142304c6090e431c843f5475b90061d6a3afc1690092160c0bf47198eb61c643f186028e3b1c743af506f8bd617b428c506d8d161bda835c3870a311d963ae88050ec941760e4816920d605f42a2854720b941ae00380090332153c0f950698bde07ca0c0c16900120602833c169030141963b18728a0c70e0c0248583074941861c180490b060e9a82fc1690aee05ea3b1c8030ec541760cc801103e5416e80581488e5b1f0c396505989c2124a82bc72b20ab1fec3c650538026006406150518d120aca827c089041a029a0bcc16902f141360b480490b0605f2825c7e70eab1fec3aa50498bf202740fa50478b021a24159800b03011f5e38e87d70a8541162fa81f2a0871d8c40187e2a08305940278261031540fe398903d90161d1281dc0bb1775032e2bd86f08193032400880caa0731a24351503782de40d609882b2a06701342c4818aa063320c817c30913e940b62e881d70ae2092a815c133013a1462814c4ad0956025404c8518a04f025c2f781f6a04b17a432a50238a5214ec386851308911e663fb87988bb7258c4b685a312dd17662ed85450bb14086148827f1361407e141827916b14076294847509be131a6d8c1ad034236c21efc52908aa0fe422543d187be0f442634d1b8bea193a68ccd191a36131a80dc5f703e50fc6809864a87d70fc425783eaa0330e0c246857f0751405e0b485830301405605d900ca02717cc2f88518a0230ff428c85f108a1403e277812aa01b256c05f8966a01704c40998022a0131f1c3d6c8070f6510261fa84088e0f14b426387070a311c8e39187ac8943129c25086fea00f14ac1d883f908a6112a802c3b10a52116422550038a52117c29e500187f210927ffc68b0565194e2fa81f68ca3194c2a786509ffb1d14405873c9ff71b041b74ff98a4e04bc36e814f1fef1bfc7fac74d0f9e204a7f9c6c30ac13fc604d81f49fdf161c2f286369fdb15cc2e84feb8c22188c2b04fe98c2618942b04fe7898212c47f2c07907d93f8e1a48fda9fc31484265851b0a693f7e28e85369fbb3f7418482fb18153f764f382f9138d3f6e085814c9fb3148426b85389faf14747eac5210a63135c298408f811e024c28c4fd3808a06027e8c16102e9) (ReplayFast.packedGroup 6 0x8a80fd02d0bb1404629191889ff311d48854fdf8a3643ca6d8c5211fbd2b3e290911a901714845674807825e458a402c4d721d5200e28d90ca900314ac80847ff8082405a3fbc35d1ff11fc622d911682eb15bc0ba47ef82da42723f6c16d210d1f960b190968fc306ac6d847d584fe407a3c4c1b32065053e293814e830f058c0c345398a4214e20c5c163031506260b1818883d705940f5438f87020e3a1c8c38107210e4e1c08392890f11cc24344338a4610ca242c473090912062398480891311cc24445378a4214da37fc5250dfd054e29381528297149c0a541518a4e0542380c5250e011bf629286fc8e0b149438244398a4610e221bc523086d10c62918430886b148c21a477d8f121df239dc8050e751c6e402871a8f1720143c54753900a1d4a3e9c8050fc91e7e3fb879e8e6b1fdc39a44a9900212a23e0c8010ffd1c7e403871e8f3b201c3ce4505901614123bac80b0ee91dfe3bf87f08f7f1dfc3f047918efe1e42086c7ef0219150e40185428e2f200c38b47bd90061fb22a1c7d30a851cee3ea85428a0b1efc282471f8f821412254c7bd0951043639d810c800b1c7c002519b8d4e288e36e812f144506362c48163031914ce2908532a333042c0a6c5270299459e00c82b28e0714943814fe38a4e3f8a85fc52d217d44062789166a16705bc880456d88ea42ca019c0330ad9426e0b2909aa12705b4849507382d641ca857c16d215d409e0b69026a073160481c505182de414280dc16d20353ffe0b78ffe8ca705b432943a187060e821d3c383074d1a3623c868c9fe305b47f840eb88f603aa0bec16902f9066e0b5819a833b05ac0ce41ef82da07ba29ec5290a7906660b58198832f05ac0cb419582d6065224ac4750929124623a849088070e1c20143a387060e8a1d2c3830749112e295844a877b0e141de41f782da07da0f8c16d03e107ce0b681f2889b14ac22644498a561122227c52b089d114629584508e2b14b438a470d8a5a1c32388c52d0e210ace0b782b2856305bc15842ad82de0ab2157c16f055d1c3e296870e8e2714b43894ac78dbe2b1a889c6bb222507d60b681f4a13305ac84c504982da412282ec22320b9400e2739002a32f002406251258da21b3c56886b32249123e271848ea32b26448c9c30d05dd464605080dc96470d64591518f827214628c6c3b3098d462e1c583c8a313052c28084328927004c081448f88ea1a74249848f0d9a2b440808575230f45bc56983a4a30b0fe4214516581da03c48b2518389da1724366487589ae1a3c34e8b5508e6146c43a51818dbe1bca566c4750d422b3285fc6bf217d45fe0a186f2a2fb1a8434c90f6a2f7182c89a4fd38a560ec426347cfa26e1d1a3c6cfd30f191e863e787a0a25314a489451798aee17528bbc113025514d62908534a2eb1b3437885a10bfa198a8b9c527020e05328b8c78106e945be37186e10ac145b628b86f68f2f20043cb516b8c2e182c2b048099016149440486fea18b1b7429283570d621bfa3bbd0c50eed43a68749169893a126c3a051678d721b528b2c49316a9458e26a86dd06ba43a28b0c32b0bfa1bd28a1c7a50f25120e2398482a217123c88583990c511d168a18744a2bf01ac6de515d8bd244d28adc38b1f7145663d28730a2af138c24951558cd618a28a9c6d50b22131a8a8c6b50da1453e1c583c68a63149c298504582da4112898c47522613f6e29383631fb545360e38db2a29702ec591514982262cd28a3c52706be3f6a88bc3b1222d1cde3c487368f4b202c3d2514580ce01ac4c9514390161fca834c16d20d1443e230842c892711d4249510b88ea443a858c475216143b62d484d900d60eb41e547f58fee1fd27fbc4b3098a1b42569c61d0de12b4635b85b10d992b361cc848e958f14b435a870e89271a742494ac38c2e182c88e476f8fee1dba560c52704fe02ec885837485df43b41774a2386ba1d062928ff685df0bbc561874115a625ce1b3913c8e832b343a08ad109aa0bbc3538a2302aa25cc0838ac10e9b14841b280bb158e0544405874d0f8a1f3c29a881309ea1bfa8a0c3f90a3144fe07b80228f9b1f3c3e68fd8958f1d14404814d0a061bfa177cac70e820c2c56842ed85da13141774ff79fee053289ec6c121f714b487d513b8886032289cd0b506e9416623a9058a26f201c3bb510588e60e2c2404ac3a20a1d045688ac302aa0c144b947bb90161eec25451358d761afc2b040fb8a0603ea899c47501fa44c62728492a20b2b1c5618741220944be294846509ce14f2896c0ed2247146c34990ca8f0f1e243c3510d90221eae3fb87aaa20b0c04568510381e2047a87ac52506ca43d2878c2d3023d438e297815c9597164c2ea4ac988ea440a562c08f004521ce03483ca8e8321cc36785a1158a05645668155144625cc26b810721c62b0c35c86d109c613b48788acb159202043e48069100237443cb8741079a11fc08f50e3958a288c0ac8acd21c6448c56950c38dc21bca562c873158e2b1456684e90da21ae4561910d14452b165638ac521c62b4c43986dd068a288c882812f1586430c35c880b0da21f142718fe1159544ae35c86d0a253118c29e51258b7a44942b0512780d2047a892c60b0dc61bc2299c4d30a652b3e3c0878510161f3c3a287cd159e0532298c531020e1f440a6874f8f12)) (q (ReplayFast.packedGroup 6 0x2d1a934c807131d499e1ac814ea4b3291459e8b4b025e0d548b9474d891e49643a68999170a29045a38ac30dba42dc40990f5165503ee40780fa8e9b123c92c92450e9a49964cb899f12b2146c4c790e9825e0d7436e90e8a4c70104833474d8e9a3f643e2903d21922dfc51f91a795862d123a6c48f06721a3c7ec87cb0fea469c9318b7f147e2df435381070e9a2ca2931c48f06721a3c7ec87cb0fea469c3e2903d0d262e2a930c6ff06b628ca92fc6a715861d345904b8b971629145618b4aa4bb16ec2e38560a34f1b3c8d386f8a4b349144b9925924b7266417d8b3aa4b325cc92c8997131a3f848a3c7c512b2262c8a3898ea4b349644b990c9167228fc7ec87c516522d148a3d03d025e451a8aed25706721b7c37a857921f6457438852598d1e495e36f925586721bca929c5790d4549463d690fca49f02ec4c5524d8b9e1b52925c0d7029602840968148a49302f406b5247817a052a561c12f15854916922899709ae2de2922c4d109962662921c7910eb148862e586cea42719243238560a3c315ec1d24b598e1a1c3c315833d16b210da8dbc3bd098d452608591b6a22f02f48e54b5b89021e7c20744098a3e10243cf848096b31ebc3a7814e96af12a44074a39871210aa247ca3902ae123a5a9d21302952d3e81e814e966b15fc1d04b23a20e14d251cc48f164613945ab80fd22ae12448888a3916b615fc26a922105de452429c87c50f9240f43cb8b35169e0e242478b2301fa2d64272812b00ca01d41e483a507560eb45a9845723c2445a8a4d22105de2c8c24780fd22ae45245ad52219646123c07e915724412cd608982fd16692d662478b2301fa2d628d2c3b108912d662478b2316b213945ab9157092244445ad83890d1e13549218b4f0b4648fc8d252439646455c5ad848f061e0bbc8a4c079091e0bf48a4900ea4834444248868f07121ce291fc7c10f2e1ce291ec6450e1945ee30b917aa477010c1d15239817a053a91bc3ad22c948d627892338b961b52918c51b09960e2c8de522f874e15ec214522d80b6067290cc3ad243148ae90686f6a003115c8005229a1f21bc28a5c6b50da9445e25283ad02962d4c05a911696ab1b7c5a0c6b50e19130e25784c302552c8e51c8b5716aa132c28d85350f8a40f48a58b41025e2c8a913c5c50ac12c8e591814ea44b13c409552238b0641da910c30f16b548763d587caa427129421951ff86aa04bc8cc51a78bfa469a8fec62d23c710dc21a84a50a02052a8f0c12f1681469e2d085cf0cd20a3c17751958bd218a2865c05503bd1ece1c5851f0f66120a5a8c0bd0fed2b0e1ae91729323010c1d24895820e02f408f911f23c1224e078889290eb0eb405e887523c1224e8d3848490eb1e5c1e5448f932247f48658b511126225443a8b5523b62b0c247487596a221d45ab8b51232a172c239899121962d3c26d91ff0a76117436a8b5314721a9429183ad017a041c8f1520d8a2610aa865cb5123fe11940ae459f83221b0c2cf4b5d807a01f25a8c99123fa432c8ff815d0a762d445aa91570d3a050c884920d0de52d464c88a39020e432c5a8815d0a3e484c5a7838b243a1a9435c86b5166a2d745a091b7825e46da90ec99100d213448ff853b0daa16848f3868f0da1484e8658b511322041c8ff815d0a762d648ca84590b9e2d4c36a83f5017a1ae435a8b3516ba0d8c3169212a19747fc0ae8b591322117c22a8b4f16a601a426d83ad21962d6c2d1921ca19747fc0ae845f169e11545a983ad1322136c034853b1472041c05e91e1223e432a90fc05300f948761e58793207a1e9451c921b820e486605e9010a42f02fc72f52158e1e1c3419e862b2427054421a92118f561d2a907d16f0a31483637186f90af618a2905c4210165458e26b80f122c548263d686930901481e3178700a40b121408f868f094a1b3c901c5a10795480626086d4a3ff05744c891c523fb0c445ad51fb8a2610a42128043074d47e627f86fca3ef140c37f51f5811e02ca7edd03d21ba03ee07d8fdaa3e7137c29e51f18ac247be1fe863f08911f4e2ef85630b5a18143e987daa3db1a9c37e51eb81760d940a88ff50dfd47a601c807ca3cf0f343cac7950901479604b9044a3c712a48f0c7490f5240428efc4d1220547760839102a3b7455c34e81430df121d68ca85cb10e9476627191570d3a03b4884811f0712475e25283c8a3ab00dc059801100f9474e2fe8664a3a31b748e7c6a70dfd47368098445080521d64c884d70a3614d436787c70f5a21d28e5c3ad08651cee2d5873b0fb5472601e83a2a05b045c81651c7a16e05428e2c4e90a79470e81e87c50a6940268048480a3831bb428c51bfa1be14d23cfc79f0f6d458e28d9162a37b120c3d687c70a6946ee39187f8a37315fc1d251b78dba0d543a051b587ea10ca8d9c501086546c62b38fd0a2c714d43e387ad22c546be29a9009090946b6809864ea3571b7c38851a98aea0e928d3c73f023d1ce68d386c88e2f1c5c39c50178092405a8d3c4a3078d46963e48538a34740f48d0c7c50a71467e322919d8dbe1c328c4d17d0e1945961fa8430a2c71a4c242511b808e0e9288bc3f90895442e31783610e05104e2098518a1e71a7488450eb867a2b1a865d165023d427688f9102a12f0ec41f35087807200f42485033822e015c263502d822a) (ReplayFast.packedGroup 6 0x14641c3915d05fa230a986d0fb096225cc248815507064574413830511854c2e19c86df0dea2b1c92990fb096e12c42968423211a04ec24853098bd207e429686290cde4be48fa92a89f1b2d842e94e2383f20c84711820d040a3e349808eeea60f07a47a15305843e3b2a981cac712e64c0c46b88d922b94c0e56382a911e623d48ae53018bd215f49779066a5ff3d6c15d82b9056e3dc474f92a11dc1032e35080cb22114bf67708df704323c0a97dcf6703f608040ff8efb1f5a4a0471a52f98bea07c27abc1b31d7d3c4e0ea81789e173c4c128825f1e153c4e7ab824f1e254bde2be8742a5eb4bd477582d31d014bd616882cf1d4d4bce8e68518a5e315f40bd52ef801a003c89a522d8b3248b28c4d1890de94bb621a92eb89e614d2974c3390df14b9e38887130d7e4452972c51d0a694b8e34284430cfd4b86022804909214b7e2a985590c9d4b7608586a909aa0d8c92f9251a4a214d296dc6f523121bca96cc7f50cc913e63a587ab0e92149c05e83ad095213e421952d79fd21bd2858c4e121614b560758022a5a700fc0218490a3131b7c8bd9188a5a344d4389528180824a02967c08d018d4b362d692cb8f7e1d62964c6dd10114b1e8d39198a58b155c351528980824a228d7c51b235d4b0e921838ea583189c37a52bf8c4e10aa95ec44308d94aee1fa8434a573187c37a52b78c561c3295ac5570c514ace09884030a31224e449815296b7147c1c58b5a912b0eb444a4f2b9c2e081479552b19c863dc41088f04a55f1d543955027848a409c12652a9a5524ac49578f23043637ea958c1fb0422083c6ff52af8406081470752a9a5523b646f582091d8d4aa69548de9042a3b2a956c1fb0426083c79f52ab8406081c7b052a983fe07f46f752a783f6084470452a58aa21a8a951cf631c2e08247954493800e124a950c045253f1604833529da53a0d941ad8a5aa53b29241ae8b8ca5374a6c1ab836314954a6e1af835306c229e294cc0090032040a94bc33924a7495c36f90fb0dea1a1c929529189aa4a4294ac04720ed22560348894a52713d429a5291899e1374507528f8a3e1212946c5910b1e131a945c51b090933e650984d719f14a2694086f50df21b842c086a28f3f147c206879f09092d862b98b6082cb05940fd8174a50f080c1078f2ca243496c94391211ef54a1e16082c51ded496e782925b1f4120264048534a50315f41219066a4f714b41b8526b8716120a934c6a70d522722932c6a70d5230aa930c00903e5497e27b84f50e81496e15e8f8a9eeb3a8423f8f74a4b30ec422d83eea49f12bc29e52458102368a864d0c907cd48163908604a3f744bc231861d23f6436a8c9c61d2001427635c90e0901320243e24fdf8c3a10925c5c4ed0b920f9a5c4c28306b23d9a5b5c00900f92d96317870296c70a0c317866696c315c437c4a438506036a3a6c48f02b21d32449d211086d1d363a68893091d227636e835b0dfd224e922889312e62274521899914822e145c181070d4e49aa521c9731486265c4ac899f133a146c9344a4392e6290c51f8b7f16fa041c8cd8b44948725cc5218a45148e28dc35386dd1fc21f1486e92609487290c8d3810712e6497c5c54a43a34e25cc5a6812f22e60d64598489d912625cc92286b9113a2e044cc8b7914822e148708107213a2d8a44ec8930d7225cc44e8997133625644cf851b21c2264c4c78533025e0d743e2903d249e053a44ec8930d7225cc922889d147e2dfc5bd810721c22d845a28069158604bc1ae86dd0e8e1d2489b911f1477047c86a82b9064d227635c83390a3622748708a43147601a429980f10f8e1f243d68797223e4812521cb6b24f64a0c8c9489d8a36148435c897314862e245a48ac3025e0d7481e87c50a662d9427686d10d1e3f7a449d245113a496c449899712b22634932899e91274a044498fe10f8a40f41889258a50b02440f952659fc249467ed87c4912749dc1b88892a28f115c2264893a28e041c28d833911261be41be86790d9d224e347837d05360bbc0338892a28f2e245a48b6b15852276922889d132e451c4cc4b6ba07a1f14932489d913a2dac59d82fd17052dae36f833924a228fc5bd8b4521b62dac59492798a3a2012928c89d24ae0ce436f86f50af21a3c92286a30abe15748ae833d24a229141828a34a4a3146c93c92510e8d49e60839278a19300f483b489da4ae0ce436f86f50af21a3c92286b50d2a1c3444e92852192206c40e90f713354a164508b81113e43e244ec89d113643e45bd528385360df293ac389084d49c61b2926ca4cb146c29a51dd8c8a11228d3d0ef1fc11d3624781590e992d0e7fa87028e9b49143a68b4313322de45b18a4105f6123c59d8973170a041c84ec069168e2b0c84e87489687123c93a897324ca123c93a8973248a2d0c51f8b7f0a721f1481e91a69687123c3a6927512e649147f087c50f92437488f8b4300d247745238a370dba49c25a1c7c5207a25cc5a18a3aa4eb491493a8997228f263428d91470a69440e0349102a4eb49d4940c2fb167149fe141927d8176036a93dc107067a49e68b98151025e02ec5904b4396d22b0c5a152759fc21f1481e851b24ea49de17d8a34a4eb041c93a8b33100a2c7a93ad26f23fe2c82939d03d23fd49c6519920786b6481a937c35f24db02ec0a8526b9446))) (q (q (ReplayFast.packedGroup 6 0x5b40f98559004535060fd8d409af735ec6b282131a814d4628e90e891ab010446a4d85812207ba6a2c577008205f268ccd45097612f425f84ad1b0a34629a7c12f22e54d362bb81d9007605f29a4d349043e086c6bd534b8a9e18a29a4cd41044235326c2c21f1b094d1e1f2807ea68b2a041c58a7aa6874c8c5444d5386ba2fba69bcd371a7a068c6a94d37835206d469b53418bc207aa99fcd07267e0d941ad8a6aa67f14b4544835918814cf62cc8196a633016c0ca4d07a632341a99dc36518814ce62958a55017a2f5a99bc0bd1769352e2ef86049a170d441b18b8e9a0f14b46838baf06a2292a683c52d06860d1452c41c79a0e071c0dd8d4a9a0f342c0de8d069a134cdc0da81a30376342299bcd69033e34f40d481c11a6e2c6c6834d09833e35a46a98b1b1a114cbe02a8198a40f01540ca4b1b80aa2c562c9819895bb14ac2968add162a2b92516ca2d240d2c56295852d265d2b76317862d15b92b86295852d16362b843198b14a65f18c49974a2d8a5602fc05d8a2ca2931ac48a453358cba0a4a999c4d318f94cc61a8834b068a296a997c62f162d4cb60cc80170ac14cae28d90e8a6530d8c1ab8a6aa64f14b45cf8a4d06ba2efa992c36f05e14b3602692cca6470d5462053218a8e07da98fc1cf263b01542cc8198a63714b41b753198a5a0d3c1a6834114f14c5e29580c8a62b14ac2968650a62317940f5530d8cba4c2e2c385aca613013c13792cc944b2b5c572835d14494b362c5818aa4a7025c329523f89461bfa903c52b144a02f456e515d8b5a45563df8760a1e7016c06650a986b204bc7834fe789e21b527c6c2cb059e3bd26b4cf8d1ad206f469e4f8d836a070c6a54f8180523f427bfc5ef0452424a7bec56b1e66412c3024f778b0e159c9668f33805a3f4278ac3dd20c514fe29f85410c093c2e044824f03d53c1e05e91a3029d3ba631987009dcf18c421a4ed7898a1c34387859905d60672752c2cf05723b5a743ce871d4a0b3c7734e87856e0ae47434ec99d6a0b3c77f4ec189c643ca742c643076e11226f6c62b08a136d61f08575007a0e9a5adc4cd16b522f62b885790d99229e2698538914b1b7490348a38932129429a90ef029922660588148911713642d1923e910f18b444386fd0936128c29a921d0861221e40888130f56441c21884990a6921f67078ed9043e3d8243cc1f103ee0244126487785fa0c444e1425d81fa12420afc339158e494c296815f22ba0e1c87d84b70dbe14641c184b11d09061626a81850a71095e3fa87ca830b4b643e5415f830a0ce436f816f02d205b40af825704ba37b4443425d801a006c05984230de9095e0c28ac710ee095c12e88bc90ef0ce487d86bf158e0a5414c8f8d10ed09760c2897304ae0bf4453425782da05ac0b78f0b1e623c1c12b8f2082bf0ce487d86bf0dbe1c44563825d02be42a437a415f84ba05b419c816f0ab605a40af854d030a43ec35f86df0e222b1c0cf887d111637b444788791dca3df47b98e1d006a15bc0ba87570f1e228c44c840722aa3e02451c40521b60e3c44bc3bf0ba1222e006801b261602ca443c16f030a3e0c43cc88f12e6222c1a9888684bb05b419c816f02d2061443b825d10fa21e47748f771efe3ccc101831d111d21f619c829506f921e62ad854d06721b7c43c86290de921e643b816d02d205bc0c2833921f62b1c4b9930b1bda229444588a30b46225c7f38305103521de19c818502da05bc0b4816b10ee36d47648ee31dca3b0412f92f3115521de4b9887910fa21dc0b781851f0521de1a988769b6b06f40b6816f02d63c547bb8f7f1e660c7412f88aa9b5f15ec2bf86f89b5b36bc0dc81ad038a36b26d7cdaf037e069c6da4f57a6124c347b24daf9eae36ba986cee104363862984d3091dee08447175309841e08546fb4e1b8c461bd26f6cded1c363cbc10d8dfc9c37080c1028e1a9bdb3b2477182091bd94c169828ed51c16086c7a15305a60a08241018df6a60b4c4477b5303a6064c146ff82071bdd4c161069304a60738ac77982051e7d4c06980820904363b42980ce07040637ca979cee5063a3b227c0cf81063a3cd2977c20d1f2d42a633590a89e8f02540614f1b8dbe1bd2761c1550e9939ae4a685a31245388e210846c91af005400b913491ab15f40be45a5863e3d1a12ec3392505094639b87d0830b0ce487d84b709621b7c563852d24a606140b68ec322b906162968973158e1b7c87d84b1096e0ce471192531d86457400d80150dea1afc12e861f030a235c46188d5109e0df414a80c3114e42a443c80bb06b21694735418586721b7c37a89731c4614b456390fb096212dc9298ec322ba0974313861f02d2006c0b586bf0e220aa49868853030a091409b814125e60944455418591e605ac14a88ab215221f40c2835f0b4a3c6a761c38707061464742c1350921097644582a9111d094612e82bf057a39fc73e82511d09097612e82c31dde3b0c12b8ed884bb391c755825d1d35388e87d86df0e220ce498181f9096e1bd42588ac724a6032c98085e925de4c2498593151c463d0c36f871106721bd42f4816d03e600748ae531583f20c6c18f931504364be4700531583f24be4766531388aa14f2988ce2f040a3d0a987c5a31f354c3647788f122b94c0e19c8ac724a64c0c98686df21f612dc4b9852d026a) (ReplayFast.packedGroup 6 0x4fba9fec091016505ce14281731db14fb69f689d49ffb3ff49a753f98b0241e294bd29706ba0d945d45297a52e31c29f8c35314a515b69f8856d27f1125682c849481f71d2407d53fb9e863cb41078ed4a7f30b7443b5189a312495a9f8c56d27e24fd29fbc2470dc621e29fac31112d54fce7898ef6a7e315b49f7c311138627544b98a1b27db1a9c3fb80bb135d4fae35393b2a03314ac1d89018a7bb0d647c853d9831e008a94bc35917cd15b617e856c913b49bc4d1456d8ada0c444ae84d50a3a14d43e290dd12e625c4353889ca4d30b5477f456da4e615b4188929724d1432e86581e6a4d326ec9e889c109aa14749ec9257139249a49ee53d9867220949ec53d189aa14749e853e986b24d3a9f3c06917e115b62b6831112ba0ce44b989710d4e135428e895f0dba202419e9283061e255a2b6c56d27cb0c4494b53e38f8a40f49df53b986ca268a94bc51d09aa14d43e2903d252e1a9c87493b8a52f25cc9df456d8a3a4a5c82c856d07060c4419c93d9904626dc40389c923131b7c8c4529789aa14741888823104a0ce44db812f100e272494b93d9067a3c1c4df53e185320df29efc35b1011432e865807ca77f276c9df83591369227644e895ea7bb14749de89b6a3a30d748e8489d913a256a9dfc9db277e26d29dcd3b913454f6e7cc8f4f04163f0a9ecc6450dbe1c348bd86f4a4db041c93653d18d264022939d273194a2a149e893d927ba4f7c34793db24e632949e88a8527b24f7434993df89aa14746408113080a40249eb8c9ea7bb4f449398ca5150a4f6408993df01fa4f729efd273193e1a4c9e89273194a2a149ec811309aa147429a87c70f5a4a3c07693dd89de0c3c095807916054f6e8998c9ea7b3302426a851d0a6a1f1481e926f17754f5e27280fd27324f56843812aa7a702f45ac53d1a4e605729e7c57b25294f361c58fb6a0130e2c8048534a78f49bc5d553c1889a11441d88470892b418c24a527382aa49ca9dfc12f278549ce9e093c7277e285c28e8a1709aa271429a87c524e6275a9dfd3c7277d4f2e08380ed023a492a9e4c1e906514f1e1888a170a3a25cc50f86a709aa14d43e2903d21ba4f1c4d84ff989c23fe29e3c3650dfe4f1628193c38176053a9e0c31112d94efe9df8305184d4efe28e8fd70f8a40f49e093c302be0cf49df53c398ea47fc61753c1900e4b745fc53bf8f8a40f49a7830517f14ef61ae92c8a7771a4c88253b986ca02ec4048503029d4ede3fa8782a76b0a04144898aa767041c511533186920d0c5fe4a69a66229a453c53b18c624ebc8dd8664a75f18c495d53ad800e002406150d389ce116486952b78d4a4ada9d5c28d050e0bba9d4c3f5017a052c9d3d21108654e9607c810100454e8e8e7850322e54e8681e90dd029e140c8e747f9825e0d0c19793868f4302942ff840f0cd21e843fc45c18b6a170488a539f9dba4a4479446a98d521a9c606539d83e6151c833539b870a11dc26352b3803211ec959539984ba13948dc8ac89c2f385c23f8ddaa72f043c0755395a5e205ec2c086f0a72705bc0b582f2a67f12dc23c8f6385660bca7aecf5d1ec611fc74d4a69868629a2996c3ef07d24ca62ba9076a64f014c01b807e90a33d3c7c2831f1f311e56239851f0e3d0f1e3ca83c6909f213c4288022a58b151c962526b8a3e49aa534c33f068a29a2955c16b26593df610f8f7ca52f2b1c94b47b3899a1eca560c34d158135962f78d6495c30d2c9944add95ba2b82685c3651a154a7699f93269e1707fc785510b8d62442a7c6c2d31f194a460fd92aa99f34a4467c526f821649ba94dd29d0df64a6a9bdc52d26f50c962bf83249daf017c76b4f1380763c4a9c8c09703dd4e3e27491508fe314b43f8417582c205d29c6c2290fdd4e2e07884d70a3612143d8903d22e546f6265851b23794e2626f8490959b1384566536b8dba0d148e7477b864e1dec89b90b7101a4daa9c3d0e5029d4e1629987cb0fea19a29c1c6bf0d76445487b8710a03311d480c4431875a10c29c0c519239b02648e6537f80ae0f4c1de4a4380d2290a9bec3f523954dee23b838509e21ad426348878dba221a9bcc35506b222a29bbc4df22114dd62789150a6e71a9c9645371a5ea0adc744536f8c9a1142735c1d502f936ee42185a3105d36de318862d118136b673589488fc336b46dd87e11d8a06dc6db536d87060e1427783eca6d704bc9b4c35d26cf1bfc9b2c4a702994d8e14d85cb03c905c60b89303043a4c029b0c879048d4d7e2778383070a17347f2535d8a5a11dc1c28f758d823dd291cc35d24714d6e22b8fdf87060e1c7ef425d89ca09729acc383070e18742155357870e0e148ee4dbb9b5a36ec76d81a51e1d2e2e1c1838517154d560eb8d44a44f04bc6b651a789c6124284bc4f108ee0e1435c8f758226131a6bdc2cd05763dd26b6d1a70299359611486288fdb02443f64d5b88b6425a6acd19120b50c9624683a686470c9428183229a8316e491345f18b1a17c42b04b27817a02ec593453189ea140c2984d399ab235046ad820f1a7135060fe8d409ab3359469e82031ab135366bd8d4d041e08746b64d4d9a7a085c6a643a9808615ec1d453499aa2360c1078d729c4735841018d829a3b14ac2948e229a2f14ac2948d8d1b2a388c6914d11a692345c688821d1a391e260b18788a6a7)) (q (ReplayFast.packedGroup 6 0x51947f686f0a9b710ac192c04706495366197828906e94ed69da89b104ee266aa6bc77f0ec1535624891b92221534e9bf84c696472c8c3c254d1808a05e2a5bc349296d4cc61a89330a99f0d0c1a88c4ea99b032c4f541ab83564b32a65c04527f153260788b44a98f269c06089eca98b1b7c56954c3875a0f228ddc631237553063d7874f029552fe1fe8448a97b32141b28bb08b53168c2d48b0295ff0c3c57f4271986a466c64841838e8e1d2c89b876f064609c4153818305e548be9178426a97740fc06d5471a8e2053aa5cc54b004552de1a68b8ca96b1e1c1ba54b385220dd2a58c12f247152be1438374a95b02f43fc54ab852202f41a19386a953023c20154a780b6030a872d0e5029952963e2949f0e81528e1ca825ca9430a4405e9386a4fb09fc93e549f89ee14d2a4ec77f0eb146ee33391bb086d526e21f84c690ef04bc1a18f068197032c0ab88769aa70d8c6a95499a3a230caa4bc30f15f952561878b068e73147c1c585a30e7121de1858876a8af0cac5605449865a2b02a22ce191b7a033c72f518d8d8646323fec0bd07ea1ff29ddc4790d7a131a574c31506022ba2603c22d27f92d3e13f828d15bd2b260fc91f490ef21dc5648c9d28ae032c07e8c0710ee5122564c87728ae133c43b80cb180e13bc5648c3b025e4eeca3480ed288a2ee494780bb169e1ec29ddc87727752b26347869315923272a24d46927770c3c5804c0790ee4eec36f8c7f09b2512464e851f07161a4c39c84810b461ec465287a505fa445c6038c950d8248f2a24c87701961014a459456a74302ec1b293a0a77721dc6548c7f09b2032c2028c3b28921b748e7880d0f5a0bf4603948b27763272a45c4e501fa4e648439176a8f315ec1d0473989b21ce2a2ac33b28a951ce36f83690e1d51a60898079201d51467c18eb105863bea065c87701965142904c0bb017a26aa8bfc4df22fe44428adc3f52809032e18580ca96a31a9c5a8480f958226c23d0c45d23e5032e188880f13d21b7c06589dd09ce44bca39853c81970c4406589e30a3e133c40789e907161e84a37920913c11e864f1838b077e147c36f84050d8a27942d187a1091e0cec37986f5285a15e4a34915a81970c4440789e90dbe47cc06589dd225e51ce22c89e513c251e4a4540cb8622203c4f486df0196278405e83ad139604bc17e8b590d8226e2065c3bf0622203c4f486c528e627942d180cb28fb0bf44dc5469a17e1742065c6df09be032c8f986c1134a1c3405d86490886174473b5209a412445a407c311101e278405e86a70fee272a407c31128d2278c239851f101e27744e586a70a4e04bc1ae86dd0fee473c05a880d200a0fcc38f54698622137c407946913b9203e188947313ca13642d189cb0d4e04bc1ae86dd239e203440791370f821b2416682bb064d51ce202912f08ba27748f989e307163edca16923b067651f471d53bb8a3e4eea3d1c0a50f4651caa49c4e728d14e9e27b84f5029e3fd48e747fda74e054239cc4810f6e1eb43cc87fd0e7152361a8948ca92317e4201548f84fe0362a46c34d1369522e05e93b11349445e1fa9116a913137c888548789ce0ec422c83e8a90b0a1c5985483814a0a1c06e548180d22f223d1c0d90e6e1e8aa3fc73101b54ec614193b0a8fb0294247547b875a486aa26d16f2899432622c83b109ce432486954798bfa17fc37a833b091d51de1a8834d175d51d605e8da8a8e702942ff840ca8e340fc06c546f8c8a1174811853c893f149c24f546d8d821c3224fc3f5017a4ea40a5849f0e3e1d1aa35c359177d51a622c853ca8cf07ec77b54658ae21742a31c3f50f295186a30828105122caaa30cbe304ee2e02a2fc0bd0296517690892baa8b714540a454598d42189437b53a3a07a43749d1545785fa301aa2ac6df2571514e06093aea8a321dc0ae544f8182054c90893aea89b1bd437986991fd1512e329941b02661462a24d44918760d44638544986860d7465454478a2e0522a22d445069a0d0c5d4544598760d645dc544380824fe2a20c54b0aa617429b7c553070a15641c3936e90ef055443b543f811a50daa1ec38b189150ee08982f4a87308dc789543780a6030aa1ac06b13011e8614587a0a8670f741ed81e724470124911515b8b46456aa18c3a30742418c01e857503cd50be336870ca41348243d3542d9b5e0e82a15c04520f150a61418ba8a84f0a0c5f3542587ca1762072c0e50565508e9a7815101762ea2a10c1490a2e1bca43bc15910ed47ae08391eaa83f0f7484383a4827704ec28c541d8bfe0a2c0528e14a83702740fb52b58a924ad2a0cd0490a31505e1078f02a82b2b746cb440f82d205b4122440b881613cc20753ed85fa30aa43bc87727d9504e19c8f1a90ef25cc43b54118292145c37a540f87fa14629f6c31127da286aa06c5a31f81502e25884b305e507760f381dd0b263fb28d4c3db2351502605d828301b1501e2f781f6a7b312cc25882f327264f62039c3b500e60fb2a02c0bd0865500e029807aa80328541c589f6a7ff0b2c7d0411585da0bd408a82b2a7df089c9fe52478afe010c83b42e7820e491a172c2e705ca131a9f2c283135d46262568518997f133c26c8cbe8adb0bf42b648238afa419a2b6c56d24e64fbc18893e506722094411851d01da26dc40389c92312448c4e053e5a7ca) (q (ReplayFast.packedGroup 6 0x543c31193ff20a21a8c35e8d16897b15b43e290dd073a52bc34984d50f8e1eb494586c5028a4a2416782cb1ded0e762b687c521ba35340bd90e30f921e5c35484d508ea44cc272825d01fa0e7c347838307120c3c7af917707a201941ce905b20160cec37586ef091e12f4691888b07921294a704d23a2ee0e0c0899001221e3fcc6918d95043235ca7f9c519098e10449bf85b50d0912f61c18475097a130428c83fb1fe5353648b91d111b90e7612e839f073a02c483380b1091e097420f84230156051409b80fd09ca35345c686e303e64f6a6a6c4bd1a9a443e0899177039e0dbc17a4f5f95da47445834d1782264c925a9c5fd0142106c2108d171b161462242c54b0aba1a8a1e8c06f22ed05ee87187c70f5a1f1481e86a90ada4ef42428f5f07a2472c0bd85058d2635c20bdd03d09aa443c57f928b01da135481e910f15fe463c1c4851b08e64e84097852702f60cec24782a5256210ac1f983f90a0a2d4ca4b52b18dde4bc4958417b89aa052428a813315fe463c1c4842b0c46184431381f3091e0a940bd92a8a21f51a4076928b1ae335c461c43d18d8214b408994e30c3a050c19d91cb28d21184887829d08521a1428683d09ebf121436f86a90ada1f1481e90e3028204dc0a280b1015e538c24791cb28d205ce0bc82a50a5a4e8419881730516358ca8a8f5e82e705cc58144858ada1aa43e2903d21ba438c9de87c70f5a1354a4c94af0a361a4c24294e581da5392887c61d221d5396a349495a7424744a4a54b78c3a118421254af9946474461c5499a93232129dec25d072a472e8e58c32a7430c3c57650e38ada438a920c7970f82139492051cba4ce2ec2783d267177535c69338bb6980701c480746a985fa0c2c297856d02ba1aa426a8c090a721f1c3e487ad23964e84602851b0d2612041c48c030676189ca878898980713542b686a9181214e43e387ad0a5e05743e491cb2742301428d869309020e243e587f50f8a437446388c9091e0a2c5f7812f23a2303436f8c031e0e543a601c4d5181214e43e287c70f924e8460284730a362fbc0978c0321ba474460686df0a5a123c1458d709807149c1f983f90e3e2d4c60153a184ba44cc85883890d1e222c5ff51cb81da03f4a72518f8a361202845c343296d3c1e2fe86230c2219949c291350c562ffc38a9501067a3c1c6014d718a320a846b846bb865e52ba354c30b05fa15b435d86a528e61aa235dc56d17de1874202908b2742303429686df298a51cca7984b70d761afc8e5918f29c54e863fb80bb171d422e5f7812f0282051405894e3091e30341b6833106ba1b7475582b90ef52e3623a908b04b9207e9338b8e8adb14bc1b98155171a195c2b693bd0d4e0c4440f89cf0fee02ec4d4481fa77a13549d08b8d06224ef40aa84d5103e268c410812f06ba400478389aaaa2f268c99589aca773441c29c45cd8b9a0f9a8a3c3f9228d4506295914096a702f43d2903d0a0613fc5a953a7817a492a5c6c15509aa2e349dc8311143e26c49d0c0bb06ca4e843e293a70a694d5e1fc845326ad47f605e91fca7734ef45c6831102aa135429c87c521ba47449dc89a309ea43d29dec4d50a721f1481e8311171a05549df53b989aa14e43e290dd207a4efc9de90e92771545620a8518aa27189c8b68898aa2318ac332550f8a2a04dc215527581da050493a8482aa1b1e2c3ed550b850602ec72e49a1817a478a1b3d1ff24ce057c1b389a0aa1340f4a83c7c51fb122764b9889c937f25cc4df51d387f2114ca8084290c56474a9e5d3cb023d54165d0926f17e1540e05d8a42a4cf04bc933550187f2114c8d253c7aa024f1c5fc5501a9f647fc1ac8b98971b055426a897302be0cf429c87c5207a53ec5c6889d913a26da5c6c107060a054405d8b8c9aaf30f436f852d07f2540409c833b0a32123c25b870d25f22eec15087d503d2355aa80c12f0dbe243c48886f51c36536c308848f226a1c34387862b067a2eec05d87d529ff07a4a8054db87f2189c05886f50df210a422994daa00318741fc845720023a14214814521b636bc8b752eb8e9640f43d587c525d610ca976c35925d953f6289842908c2536e28b851329b60522a79c12f0dbe53cc19d848f29fa53fc386862b0c8a2ed405d827903d20d64a80c14f04e61dbc3a554ff89821b048ee82fd180553f6643864528da53a2a79c6df21b653cc91e8c86a9f704bc8ff934f029e02ec4d054f98e1a1c3c315833d0c32053c27b85010a6a487421a54f7a4de2e7aa78c51d0a6a1f1481e87a529ed472e1c383f3017a0fec17e88c70ac21a842bf94f1085a3f8423087c517fe1e948e554f787ea53d605e8b52a6af0e548588141084d4bb613c81e904e517068ee84c10b8248f230cc74b207a1eac3e292ec8b83115c2898645089a477474287f126ae1c4c02e837901861a04341801b0c3217042eb51dd87f2115c8ee52678176499aa79c6df21b61bd448088ff22f5516e2408485071203b4a2d8426a77b13543538703277a18bc4d14ff3822613941ce84c70d7a3fca9c2c5a3270953c617e8c04a9df1a4c39c54ed8972044456254eb876e131aa74c2fd1801539e7fa8152a9cb448c6025113a22643daa71c6df21b54e0e9c1870ea9c332b48cd8c3ca9bf15ec83b53239aa64c8c60654dd995a4fac61e546586220c3c4bc4feda17e) (ReplayFast.packedGroup 6 0x229c29c84d713993f163d2903d13b6313ca3d8c6299f3041c3d2903d103e48648a3833d25062bba057c52f015e3f143e28fe119f214e2057c173015e3f143e288a7295e4d5ca6093a70e9e20547ec8a2114162874958c35d017a18b495854c19fb22762a57cfd913e94e9ea5794da9f8b40f40b98fc524ce2fb49b4c12f21ba40f436e93689f8b05cc81e89d918ee041c9388bac815f14bc0ae833902e6436c30e86f929fa050485880af207a1f144538929199a3134493835d20024f0c65d40af8a5e057419c90db0c3a1be4a7e80af016205040b994c1114e1f4439b93a7295e3f14a6dccf51586282a9d3c52f02ba0ce486d861d0df253f40a0817313b223cc47a9409020e40049d38c60a98333344fa8ac3189952d64ec9409020e135c08f54af817a04bc91c814b020e2882a04cc4d00d227628e9c0bd01762f625dbc7310f8a1fcc7f088a7193e2edc63e8283281202848e951cb8216472a8d7c4cb17ae0a448d753c5a07a4f149de54a5a94632ea9e1c0bd278614e427b84f30932053c9089404a9331274a45549781fa455aa4acfe1114e3284a518c82a91f13dc29b548b817a530421a46ed8bfa1bb28f1c62b23c551f6387833d017a53e424e8499242a140444951afa35e0dd2a2dc4cb235f0b2c16691aea7ff52d43e853db875a4baa9ebc621085536d66da803d074e15fc369525f893a126c92f53cb829e054428184a0a78714dc40f87c4a6cb0304a7c5011817a134c29983ad0f8a4bac3d29010a52740f486e87010e06140c9b24acf86a21e043c28acf21ba441c94984a0a0f7092483d8244a77b437481e8365094249c26f7c2191bdd4ee635b86d4a7471f1429b53a1a4de43bc29b53858042003c0814b0d80d22c329bfc5b70da94b761678eaea4d31e9481e80c1029614047734e5d870e0e0c2154dd39ba6035472e4fc588ae3ad47cc926905b24a7c7e25269a4d23e62958c7010e06140c25384a31125471e77488130182471a90ed21d08654a262e783eea4830e248c751d1818218c430c81508e83441c85b8fd509ee45ca298c4d7020e0d8c35892510a6213dc3a051cb8d621d028d9c11f01da052444c80a101ba0a3c14582eea2fb041c3e887370f92447c3e2903d2795451e05e8f5ea1c715fc2124f5f89ae041c3e887370f92447c3e2903d00ce4f2a6b8c3651dd12e3600b801d070a030c22545bd8b7a1b3a40fc7a5207a02f4282c151029e12948d943d3820e05420b9c30b0b7e05cc2b684d521c6207c1e98b8d0a3a14d43e287c7207a1eb46b8850527a24a3c8e580ed28d24e84187926715b12e365c683d382261b04296847509ca097407e84c727ae0f4c807481f8ada05cc26a881f29d13656188947c96a7439c29c45bf861605cc2b684d521c636545a985bf0a3a14d47af87c50f8e43743d694af0d2653949474b539b2a135407e8b530a3a14d47af87c528d24374a4a4b53a28e2d4a6cad17d0b7e365428e90e918664f4461c517da2fa1474a458f5ea2fb522c5a95147a8d20c3c57d4d959b2a3212887c531020e135435393a3294941ae05d948e9fe713bc9ae481f8a3a14d43e2903d103d2e366448fe10f8a40f45c64f5f89aa14d43e2903d1ebe4b748748bee8b7f30d4648932b191116ce2df85b29ebf31048ff8c0c9e0f01046034e29819e370a6cdc35917dd366628e91c324cd36569e88ca29a4709f406d481f9a4647fc40f4d23a9ee2fba5c6cbb324ce30d22d9c5b30ac12d4e64892dd18012bfe08390e491170d349e147c18c4e092a364c32f0bb11aa623b906a8cc3082479645d984ee0dd22d4c2771345130e322914688630a449c24413850e03621ced3b91025077609281e482e70c2c0b9417b8676536a0b9c4d50a721aa42b684d50f8a1f1c3e4903d0f4a1eb4871817b073a05cc0ee81390862130c28283bf09aa14bc20986ed0712463c4458c9e898704e40a186df0d8214b4089847509ca490428c84c70b46355c38683fb0b2e193a218c6df0d820efc089840509aa18749ac94c50d1e1c343158645097a35c48c7838908560fcc21894f3186d12f636f870d0c8a1904296847509ca45f42638015077907760b9839d02f6438c3e2903d0f921aa42b684d529c6077428284d50ada1aa43e490e302f60e740b994e303ba0efc3cb87c10f8e1eb43e2903d0d8a12f42d485d90d922bfc9d084a709464a2c097814b07960b2c0678e28897b13542b686a90f92438c0bd839d02e6538c0ee83bf0f961fd43e387ad0f8a40f42978d710a36463c945945b071203b4237814907f204cca8785fd0c4e1fbc24782a12552208c00380750186130c228862b097a3c1c61e44bd8b4619820eec4e504ba03f41cf924126ba05242d185a9026604c448784bc82e70e7436f852d02f60efc87186a90ada050409b8145015602c40578b8d091e538c36f86c502e6538c36f86c10a5a044c9c982a116a61bdc2428ad30a320fe420a929f03ba3a1c094806f0d12131c351854507792b4e255847b097b0f44011439d82f60efc87187c70f5a1f1486e86a90ada1354297839d295e1a4c8c7928b071212f4691813906762b4c20986ed885610b41fc846e88271bb43778d991f8a366c2094ad3891e0e2430e842b0a2641245698d951a2e411c1678d4c9b2b1b1435e86a3059e16046a6ced51e0608346fb4d2381da0e2436281490262))))) (q (q (q (ReplayFast.packedGroup 6 0x4cc46a98c4091af12c405786b50a5e057419a8c610dbe25cc563833924ae436c4df8b41067a0de437a869d021617a446b4c61815e1ad436f8b410c5651f230cc74b0c321eac24c843697b314dc29c84f329312eae05e903d0f4a207c19e91e30e2512c6258817319d22f647f08baa97b331840b987c5207a499c5ec4ce9923e3184258815502e60d0c1ac8bbc81af01ac06d80d707920a14050838927ae123a630c4b102aa05cc61f8c61017a33a440f87c51fc231a4a518c4d0a66047c27b814e99d30d345d64bab99d6229ca52491f903e23863e293c289630cd40b9852f02ba02bc420884314161b7c19c8e1b0dea436c30889b3143a44d4318947c866b14bc08d810702ba02bc19a86b50dbe25cc56383390de6436c5a086f5067a0de434e862b0bd251f446b864909620fe48038453171a42e400a801b018512c626b91a30236041c19a80af0d6a14bc0ae897306721b7c86d8b41158e0cf41bc86f30d3a1bd42f4862b28fa235c34a84d722e653ec27b84b10a69235e29780c90c9e163436a84ed08de235c81e87c51fc22f54a858ce891af0544a7d80bb17491c1e05d92ec8963046c05783351682247c35a810709ae1f143e487d1207a447c39b91732a0a4f1c5d588e1025a01a49099141236612ac2e286d4866b046c05786df0a5e05740af83391c361bd43088f6907f212c4386862b0c4e0cf41b9810702e60cd48039357016a1d340a8874b207a1dbc3e28fe118d24bb45ef4335823602bc297815d02be0cf426b833523464d3a19ac11b015e3da436f852f02ba057c19c8e1b0dea18441fc84b10e1a1924379817311ea23cc19a85610a361a6463444b18962131425b84c111ae1c2c3838f4708a13da60b9811b015e14bc0ae810702be0cf48e9950902a129a69988a689ebf14548e64d0789964a2a67cc4cb231d32fe26a8cbe97d713349354bdb9a0e4a722fcc5f9283523be26691e691c323bc470950311552eae47888e32a0622b248fc6b523ba130c91e84af070a0ee437280c3003642f436a45c180d228ea19ac107015e14bc0ae8173189a502429990110f8a1f243e88c61207a447c39b94b501da1704639891f2496036c19a828b1695247e05d8bac86f70d7409780bd06f5228e2db86cc86f748e445192ea823f134c08f414b89461c1208fc0bd27b502be057837b023e247c0a58cf9142a4f8c7f0414b815e0dec08f891f025e041c7ec87c5207a052c05e80b5200e499c5ed491f8a5e05741b990e906ba4da428d87c527863f6467c8a050672114c0bd8f9906621d3208fc37b015e2eac08f89f727c6229a08fc91f0a5e0574057837b175604bc08384d70a721f143e487d10f9640f488f87370fea499c9a7814b067a02d45f583392902047c076837d04ea03740508149288e145409981310dea1bcc2fe86110c4e4144332866903e618ac2d0885108de3f142284beb89ae2eac29c87c5207a499c5f54baba29243a49b4851b0f8a229c5d589ef13762fc627191a697574da4a83437b923e02bc297815d17e213b41bd89db18ea041c26b8fd90f8a1f1c3e8903d0f5a1cdc5d58c6b0a360ce47b48c6307f2401c1d8845324ea02d49258f5f00ca4a2457b4f698f8a041c9348bae97571f2488f87c50f4a40f426b810709da4d5c1ca90b118c603b40a1921b228e047c1d58af700ca173c1f6437b99f20dec4e98fe121e21f121bdc4d719f214bc0ae83730a721f1486a8bab200e114c881837b066a05143a693911c763da40ff8f4ea207401c05a84530762135c276917d1ebe01941f785cf15ad33e61ca8ec09757135c29c87c5207a1e9486a8bab23fa2e925f8d2830f92447c5f88cf913b631ac627810709ae440a67cd2830f8a33e4878c9a321ab0d949e24cf9923e4a0c3e287c9223e40f4297815d020e135c9388cf9174a0ce40bd8ba100d2047c87890d5059e0ae47bd8fa1208e3bda5f8d2830f92447c3cb80af17e2276c62784d700d247625f8c4e325061f147ed8bf1234e26da5f8d2830f8a3f6c81e810724e244645f851a78d3a44aa88cc6b909ae041c3e4911f0f2e138c36a85a1174201a41e6811f071203b48d34bf189ae1f2488f879717e24f9c8ec4cf98f4a40f48fe92191895247e0578cf90f8a3f8488c891f295e14e424e849b09ae288c50a491fa23233e43e288a71fc214bc0ae80af274e330c48f892106ba4f0c8008cb6a23333e43e28fe1015e14bc0ae9119295e427463589d30a622fd288cd3a7277933e6057903d298233e49b4926723fe446484e8b9ca23344647f088a719854466933812f0f921e5c9df810709ae44640a583f908ae02d42258bc9095e13041d5806924061b5288cd267025e041c0a580bd17b533e6a6080af19f211842e48b8b09da48041fc8e85200e54046ad92590c7e0e5ca1b801b22324382900d2011fc23f644e9520188c248044e89241817a032473a5201a07a48047ed926f175d480626b87c70f5a13b42e490e10d9e130435c868f07ce49045fa4cf9a98214bc0ae80af19f20fe422b93bd06724d6c900882720014ef67f088a7188d480626b947b00d245f46e480b50102112c2e58fc5895e480267ccfc525060ce486d861d0df21b6434793bd2a2e33e48678c5aa98314bc0ae93a7015d52be27184610b920e5490083e6a8f740f44e68c4f020e49c45d053a78672187434e86f8a507) (ReplayFast.packedGroup 6 0xd04524433f867e0d1c5255057a0ae029a7bac52d1ee949ae42c88572015025604a80c4a4d308347634b8f973e29341aa8b8ea4b3044c1b4524b821e53b2595cb2b2496055c4c5524b9656427e0ac8ef38612123a76cc71725f21c322e9c5d50ba61ae484f4ecb9d964ab49488f229d973b6477982011d9548f677b81a31e3142f633990bca4733e843638f9aa45b075c82f5229871623ba913c63f2349224e1d680bd1125486e7f3857326e908d611a8f12a43315ac10f8f32a407096c31b52018d720bc28fec11305e147ee7c882c905963beca158eb08ef71b74097835d0ef51d063a08813114947e619b93e0a3ef004c8284b2396460dd28f3c8bd0c51478e8e691c4a3b301840cc51cd8dbe1ad4a179228a34f041c8d350bda17a1b945a051bf85020d041ba50e388f2484a840c4d5237e4daa567c781159e202c86e849b23ed3de637986cf0da2163c8b74ef59f3a3bdc1038f42927724ec9b487c49dd71b7c8ce87110d820da2771d13523393a9e231861d0dea1be48fd851321c53a862b886ce9d0342043f247138d6a1c4a586ce8100ce2c32740d43513dd0b5e1ed83a085ab07e431442c185820b5475082d7057a3a9a160c2c11d023bd41638ee29d030afc16c8eea85833a0474182c11d113a8616a8ea1058a3ab216ac2db05aa0b0c7bc51c3a6064c04110820b1bd146de32d8d4a8ed71d843b580038316000c0f551b389ce14f28d7c7c521ba22928d3c12f21c942261039088a31f0b3c15b8ea8a2eb45d48bed17d1d160afc776517d85aa0af475451759dee3abc1618f7aa2e737041e28f92a2d30ecc1f6514787fa114288cc65d0cbe3f32886c4071ef941e63af90790aee0fb2881cdb104a3094406c50f182d252e483c50eba26e0c8a849c689055d4046097810b06aa054a800c5650f120e3c3c5875c9aa7025c0fb420f841e354a7e2c49d094a0f2a7b4c10b244d3cbe0f4833105523cba7a3ce1b21be4daa70dc4d50a7137be3d290dd086916f635b86b30ac242e42de4db58c8a2d52226c449089a0ee40614d598456235c15980192739355e01d817e90fb06e47994259809e09640c5420f9aae21f410782111c5521f66ab8e15043621f26abc21d043e084c7074d539aa6355c6f5822110f9355e10b8dee9aa73b746f982151de533ce85691b699d70dcc1858fdc8e2f17dc0f840f38e2e03ca631c7a5207a53d2630c6df0de1317ea008a0298b73af41678f0497b3470c93747158d821c5221ac437086a128c8fc4bd58d8207dc2fb870c976f26843e2948f17b12e960a8814f094a129c2808503087244343824b77903e1864473c7c519d1235e0058009045607cc2ab82b2913b009c2b184070fe30f141c742e385c648b2261c22f104512c635a923487a317bc84943ab80aa073c0cc4367825e0d0c0a740d786a233aa057c173073e035c057836702aa229c7f083ab07a24da48a487f1292e22745db43d1990a528c65143ab9866528c61c436782aa525206bc39f0f8a40f41e880d7025e12c4261836702aa47fc3f8926709e21f2c3fa8d5711620eaa261c6b50c8a130c38980b5067a053a44ed35b20011fc6463869782261ae49c944b18f8a40f406b926706ce05549b48bbe81af0d9c1e884f102aa1f2c3fa839f11be237425880d7187a0eae35a86df02f62d04247862b0c8e192414590b922e9035e35a83f923ba130c3f89235075602d461984d301ad12c61b3815518821a5c3e243d186ce05543e2903d02e630fc9338bbc86cf1f1481e83350a5e05740578367015e14bc0ae87c5207a0cd444e439f91ae12c41cf83d116ee239c5d28fe1068614e424e90cd207a1e0435d86df292e2dcc313833b0de92e965bb88e706860f441cf84b111ae1f143e8903d0f0e499c866810502aa525c5d291af17a92fce1b48ac6974b4dec35a94c528e64e4c87c48e796ee0f4446b815509622e943e28fe111cd2e9681e926717692dde1e888d709622ddc7f0949718b52dde5bb83d111ae055461b84b1073e1ad43e887cb0f0e1fd436f8b410c56354c62f829106ea45843324b7787a2235c0aa8c37069a2e92376c343123d0f4648f84b121d60e7e46b815509620e7c63083d11fc21bb449d949719d924ee09786dd22d214e2473d49719251bb662d94a3114e31121e8c8d702aa0e7c63084b10f8a1f443c383d10dda4da449e893b09e21aec5bb80b10c4e0cec4738cf305220cb41ba48e7a24a53f486d46eda6d2326a1e8c7cb0fea1f4439b87870f8a235c0aa839f18c212c4278852f186e318c47488e71fb62fcc08986b9292e316c6a98c5f05220dd41958d5902560f440328af301ba02840a486ed00ee01c480546ed98be31146da85a70dda19a26acc0ed059a200a1e8c11302560f4403280751ab1354e91a830715e533ae86e903d27953186630835d0686326a630cc3706a2318a4dfcc410c5a30f21cfc8d702aa12c46308fe1137e4f0c1ae834306aa328c1cf8c0c937f31847f088d702aa12c44df93c3073e31ac1a88c38937f05544df93c299d305440a7849d293d318646b81550f8a40f440f8c6124ce52c41a18bbe98c3235c0aa87c518c2207a4d0c7a5207a2682630d47718821a5e86a8b9e81af1f4439b87c90f2e035c576439f8d720cf408982f505e213c423a825d2266528c07e839f0d2e0acc095801300fe06445ed94d2937f)) (q (ReplayFast.packedGroup 6 0x18ee35c939a895b18ec41a84ad0612241242fc4631fbd18ee31d8157126d18ee31d893902e6217a31dc85f09e20e0c12e89351fc21f1481e863b127a4da4474463b895a241423b83850a5a3dd436f86a910be233c0968fe2895b23a46bd89352402233c4b9893d070618ec25689390d4e4ecc42f5201895a0bf449c4d7b804215741598d7aa0974bd415c93709af712b423e848512721a4c19c86f924b61bcc94094a5288d12b67f689352096233c4b9893d10be12b40898ff7106a1a3c474812f06ba4e2ca4f44ad91d2412c4678d7b095a44ac3478fed126a1ae49cd893710be25cc49e812f06ba4e2c0aa88349af73fb449a904b119e1ae49cd893710be52bc4b9893d070615740109097106a23a4159812f06ba48049c583771af54e6e29484e9273552be7f694a582aa4e126abc1d91aad412e825949f82b224da825d04b05f620d2825d04b127a23a47f6893526f6217c082812f06aa35b2825cfed126a146c265925110bd18ee12e88348c73143c28484c68c07177c2b5860320963e022a0c6390a8218ea9f1c267175d4e761a18c7490eb041c43a422b84564e729dbc2231cd53c2e2f08f0aa42f034473451cd847248b28a1d3f90d99427e1d6838b07ea530c8a1843295b7427c4ba806915b5427e033806b134d3fb61c18ec09ecf20443d592369de70bfc180899c9c934edc332427b82b209ec0ab848f05f20c244c64a3d958e291a40ec32b0de9206e36f8fec84f709ec40e8157227a0cf436f946d12e6123c40d852f16563bcca3780c9147a09d433a866f23e61bd4195814306ea1e0481e8f67164e0d9c72494c9131d3d9e13d881d12e6123c1848958947b03247b38a3d04fe485a7b3cb2704fe397a779c157091e0a84779831713353bce0ab852f16560a047798f6709ce14f489d845927c6397a7b3c31713253bce36f86c5077e168c7f68f6a903b527c40d8157062e267a40dcf6712e6055c247881b0612267240dc6df28da25cc24781570a5e2cac8e2913b1de6207440d8959239a02ec81082a11cbd3bce4b98ef29ecf055c0ac8ef3133d09ee84f827a8fab3fd45fc427ba94a1f540ab899d238a0564a4c827b091d1f560ab852f1656266c0ac87d5091e0d3c7b354a58a5e2cac0ab86a712b202ec3fb898e84f70a7413d4f678df6195c150836f1ecd527e0ac848ea9331ae4a4c52338d7248ca86bd2b721ad52662749232a2e34da48b85495a1aa2c82a47c351086b18b421a80bd1749520689c8700a11f423c7c0547b8d1e102227cc0bd09f1449e26d9126912b136c44a4a43820e02ec5218152a8ef4b8494f487589b601a443a50758a3204e437a4cf3a0ea33ca1e3c4cd07160eb41e3522980d248a2a1ac3e508e150ae0e98b1aa837044c3f582f291cf02f408f881f11cd502635b85b10da9500615982f0948740fc52153e78a3a2f623f8c02b0fe1349615080c91a4a404a08cc017004204649cd4da580d20eb405f80db22b210da13dc2ef0a5e2cac13d845d019236949f1cb27017e28f28c3c4e31d821a748ab8ad10d9a15d48c18101230d469622d91a4a453147c9145071a5e241c437c5145817a2684a3f4da585de44bc04091451b494f8623191f2a5b71b7c96d53cb9dd60dba9e4c5e90cde18a29e3c44d019146a620f91a8a78b112c32a50418b1241028aac5870b5a1f643ad82630f1141062d6915520814f0e3de8636a3eb1394884478d8dd647d420a878ca2bb06cc2c483c5005615a480087890bfe45729dfc041277b07e40bc53a783f2405a9c3c57724c52b2e0fc8f128f1b04fc28c472783a22b2a300c78d0c0101b63c8872700d9429e33c90a69cd700ec7355331807a4782981c4c10d994c062be8743092942261df807c811f18a4371808e8b7f2a842df9300a08715ac82190888b7f16fc0ab8ce2a6030c5c50152ed865e4f2295bc35125254a769cc83a2886b1d3c40a874b0f5602f43168434a1eb2fe47fa90f4894320343a386dd09424332282c7a70e8e1412921c4ed0d7249328b2c56f0722490c0ba5081866e4ae27e2d27f01761cc4399903d0f2e3f140a8506ba1aa1cc493f4c2f81fa139409544f982161ac41b184f8985b0eb421b4c2786760a72610c27f06e9306628d9080882f11d48ab869d1d821bc4023841723c114862909165256e12a25fcc0bb17330d940a7425184a214da532c88b207e41aa4e2cb9917f21ad461689c502ae309c0b98a6498131a848884bf9985e299460c8c091842146c8748bf8983330646134b9994ca30646138b991842302694e89c59812271294ed49725392e6660c8c2717322fe428d90e928e630ba604cb990612302260ccb991812055c18489c48be717cc2014b9982b2309c5328155138a2e6419e8bf9269e40f43e28fd7066a30625cccb9902be30ba5ccca6502aa27140ac8c27066a30647eb87c521aa2e62975c5750d993f4e2768fd2a53b05cc616522b8c4e48aa518d29d06b20d6c518529d944e0d9457b529182de05ac17647f18aca1fc2001c58b0bca098c00147e58eb61d8c82085410fc93d261a881070ff9369e6d383c51cdd36e67a483c51b714a2e0b980caa5130e5421252839f3e3d0c1318f18a4eb02c4a7e46c986821b228ddc12f270d422e42c80cb12012c0e05f91ba89f313e40a94a49991a2a141a3c0cb19550a16142828b16050cfe845833f14b6) (ReplayFast.packedGroup 6 0x1b2435d86fd8686213232ac4ad09a62224854884a88673d0c7b282011f390f1e1e3843289b30d049764433925e047c45c8865025e195453243c783362534256840508d20f1c21983c50dfa0e0c00e8017018e39ba219c4ad033625342028469078e0e0c007801d002e10cc03e88b9018e02fc6d34433875a10cc26c83830f521e5c1e4838b04ba24fa219c3f5075a10ca1e3c3f509b20eb41e383cb0f261e94219c4330dfb02fc45c43c7870601a441d825d127e147c34983c6863301ec1f4411f823e21fc0cd8915095a216418c882d0dfa055c48646fd863220b423b8385123e1bf41ae83550f92246446487971eea43b427788fc8dfb0e0c7f0825d121118ee36e86a70c661bf221bc17310b1047e08f84370c761b7c21b852d070e11dc28c852f1222066c48a84ad001e154c2a580170f1a49ac04a8713017a240473b90030ba11e36296838708ee146429785a311fa400c4808713801e005c065926a8c77047c48884ad0c7618c4458463b895a24345db8858886f2444256819b122a246431686dd23da20443d58813216e10dc2528859025e0d7405e8152886f1c4c21b411f83362454256811f12322d4442c45cd87060e1c05893d6898b0e0c1c285cc823f047c262890c8b9b139c23285cc893f04bc24f44c58a5a12b4007838708ee005c89786df10be146447e8901025a0eb40ab926b105a127e08393a8823f12b424f935f11fa1b7c1d6852d070e11dc28c8859025a02f408f8b5920221b04464449f893e14b400784770a3a2404a2a94e31fbe4d643c694c4893f20b4458880510b10c0e05f8d22835f13b4926419b835e1ad4296819b093e18ec2568ac716aa0cf43158303121a20ec4b988d310ca0464084812f09da224c4914303835e2d5431586df0d6a14b40cd863b095a003c2a98017098a1474423897325be067408c84c909da01f49b18303104a20845ec88188607003c010801d002e51f442783031091211e5aa862b105a3f5c3e287a525761c4e05f88b0898b12b45aa862b0dbe1ad4262947d10b119560509358898b12b436f8b550d6a14b44b992df02321324262885d26ca22d2262c33929c5125e2659008829702f436e814a85cf136c2e041af80421574159849f0336003c0d788cf08fa040c0cd849f107603c431d890d095a007400b8339018a219405e8e45056a391a0d7c63b093e066c17384ad03360e0c76081af106e132c28d837b103106be26b819b0042003c1c18ec1020612b431d81af10c204bc1ae810729e224e20d7c4d70a360dec86781af0d1e495442c41af80421574159800f0a96433c34784970676419c0d744978042157415986f9288e4a0416042e78706003c2ae80211232211c4a782b311d23b0419c90cf02061a3c16086f90de64a04a234269825e0b9a0d7d04b05764bd20b8c1712385066e0aa819b093e18ec2568859121a0d5448f419b89e2127c256855908ee0e1400e8553002e066c0d784971eea425c35c9235018a07dc32a84c508de09a2262c0790b9e4db2134cd871a4e35746db82692671125e19e84ad001e008400e8017126a234a0d7c4ad093e06bc469800f0042007400b8712835f157401081ae833715740108497033606be08986b92801066e2a9801710f6066c256800f0042007400b80c5109e4de405e8e53103e06bc0d4947e892f238424f84ad001e008400e8017067a25144698497098a438442788e71195125e4708945093e234c19e84ad001e008400e801726f6236c36e8d7b00fe2e2c23088cd109e14741fa8523025e02f428294f1092e1c7a6bdc00f0042007400b884f11ce232c2e4936c928b13c40078553002e044c35c909d225601fc0cc941b02552386278849f095a11dc1c288e11292234c7ba8945129e219419e843491c312b40078021003a005c47089450e27213c48f8bb706ba18ac38988da928b15642ae85530a96044c35c92ab05e92386256855d0042154c00b833d11c2003c010801d002e24d648f884e91c3044c35c81991ec51bfe1c18ec110c1127e0ab863b093e056442c449f8c7612b437f8159105a0e0c76089090a3e041c1fa812f093e522c36c86dd0c562d0448c449f820e127a37fc63b095a007400b80c50dfe056448046ff801e005c801807d0dfe02f40ac88fd00d236a20a5c74f102a1d2c3d5862d06ba052c21b46ff82b220b231dc4ad07060c244708343025e1bfc49a8945104a3b0435c863b106e0414866832d0e8e02f46bd883310be528441f4d7b825e148c1fa87950db21b7490a8846928b055c37f49358dfe2384184815705ba13a429481190d6a452442346ff8dfe0c2441d893505f2234a49ac4f106e6157423b8021070a3dd46bd48e18dfe2194184815710311bfe256894509e20e0c007847700420e1400e801711c23b044308fe10f8a437437f8869126a21c47ba82f9109d24d61a289348dff0dcc48288710dba0d1437f86a5246a0c1c424490589e211dc1c286b51eea51ca470c343095a251449d890526f60414866903d11c124ee1a1893a920b04bc1a1852f06e60e0c2ae80211d8224146bdc6b90566345a4a2c30910320d0c25683831d8224ec41b884709961ad436f9365104124f61c1825c92730e0c760839f1ada24b249bc4e9225124d636e862d0e0124164a78945258e236a474c3831d822512467c3831d8224fa41ac0cf1b81))) (q (q (ReplayFast.packedGroup 6 0xe4a282c2010a0908ae46b822a87fb0ff491346ed870e1bb2444d36f000921ee2868f5e90ef08dc9aa485f8486235204ec09d2921212e9ad8004908f09fc13c848e904b17d4a25480988ee2b4a3d1c28b0f451f3605f93b08f1b50cca18471389724cfa376cb8d0009195619d95128c970c2ca324393806a0e4a31dc6b70b263f9a2e6c29121ca0dd424e8b528adb15bc96181748a4315ac7e8450584a6022c9a040e981d24142262c4c5034606a40d88eda898b13140da81bd1e1d131675f81c31d8912b62b58f8086f738ec7e1821f1dfd03362f28700817303041a6814e81070d948e34005800a02e4066808311da237c0ab8317105102e60418173017103360ac8005010623b42b680b9800a2152041c00510aa020c05c800502b2237a041c083017203340028529212e0c2441440cd800a231400288ad002e154c0ce801d019a0d241b984ad0aba008406082b106d2398416f8e52817302e400288ec833737bc9d1411f914e4adc3e240b98336020c1bd8017003a03142978005095a0e0c1c284c508d213b42e483ed00ca047c42a83831d8223944758fe10f8a1f444d087370c56492406d80a504ea02e444844c587063b045c58855017a39bc47288eb0716238a1bdc52f08da005c00e80c5095a001432a8854863313b41f6411f817a047a0cdc005073e21520adc0c11731020e47a80058336020c436819b010600144a884ad0ab200742a980170c9e131445f40058106066c25680050a0a056c4218339063225341bd895529c624cc93c88be86f7135c1c1838706ba2b0c81e87c525ca24cca5b88e71251056e1c1815b129a148446c897312aa09744a1851b09960dea290c15b129a04bc1c18355021635b412e89428a0b020c0cd886c898b033431880c11cf510c635384d50dba4f7a05cc61f0cfd020e18c80b9010600140b9883b084b041c8cd894f12e60c14469431982b2001218ac7950a09020e002831501061094438408381060c64002442587060974430815910ca146c26786dd0d4e20241ad884c871b15742a586a324ad0c560418005062a0c662ac855d0042007419c897328aa0c6415881f7109a3cbc4254315800a12b4438881909ba056443285390f8a437431d884c810700140ac8082823f02fc42640838172020c40c40b982aa0012041c4ad10ca21a404188710dba18b48f687cd1025020e0028973095a21a400785590aba008400e8553002e0ac442782a90c9e21343188f88800b0c5405c8005023e12b4041838d017a0d9c3a7881526d610940ae8ff3129d10960ab80cb062e400c419438d871a02e408f8157062e20621c6c31510c9020e18a80830172047c2568425071a0bf44e2438d817a0d9c81e8781025e0d0c065829129b251c418080a1071910960078021003a005c427811f060202e218ac0b9023e12b40078021003a005c26a83150a721f142128301109d10961a1881e8633003c010801d002e213a18ac0b9000a047c256831509de4d747a386ed10e10c5608f84250959020e05c8005023e11dc1c28083063210c42778f7526be3d1c18a8884886312b408f8319084b10943768818884b047c18b80b886330014212831902b9109605c8005023e055c9af83151105020e05c8005023e020c212815726be2ba2212c31907060e1ca5b8094810702e408f800f0042007400b84d5084a0c0441285390f8a40f4041884e884b02e4002811f26be0c0418a887a86330e0c0078385002e139c262846506310e361c18387119a4afc44640b98336047c21284ad01720e32212c19b084a055c4214425823e066c002912f12a212b4801893310da0d0c0978107289e22fa1e3c6dd068a18b4a4040b9870602de12e83091085001608f819b0172001405b894d1252134c49e88430a721f1481e808310d902de185811e812b2194065892e800b02e40028095023e0f1c05b8925129225049e88930816f02e4002809508ce047c1e3819b288212b405b863111660e0c2d18fb3116a0e2c45b40b78336119ca2080b70b464b7c7df40b79246248448d8fe10f8a1e9425688b328a6216a04ac11f01720f1c04a893f02e6218204ac11f01720f1c05b80950a36047c00280b9078e12b404a8cbf07060e1c23784250bfa21dc2188868812b02e40cd8005288236b4290852d0dbe219435484ad002e025423780bd1ce114862ac8553129212b44a7864b0c5a3f221e3c19b095a0e364a689431fc21f1481e886d06ce030445f40b9823e055c05c8309105d02e600280b8821b3c0c71f82051ea102e60ab8017033612b400e80c5001e005c03e94410172206441f80bd1b7639da05cc0b900d251d205cc86d10d201a42d18dca800b047c002810d01710dfe1d6849e821b217c0cd810d02ae14bc419884301962062086c19b095a0c5c1d68933093e21b205cc0b90009038e1a1812f017a029414394708173066c494852f10b6032c42f891a800b066c0028929016f248c0b9885a800b0f1c2e684ad080a047c0cd846909a64b943e287a526fa001405f88be800b134c97287c521ba4dac3d2937d07060dfc2ae8021017e230426992e50f8a1e949be80b9016e0eb41fa9405246e18ac3e486df1b123edca368521071a0ac47c2816701c60014180831702191736256801d002e1734234885d018a195605e8e748b9b0f1c269811f0b9a195429c87d10f0e) (ReplayFast.packedGroup 6 0x35ec6c38ecd041a37c26c3c21f040e38026bdce311df208147a2493f927e3bcc59e4d6da6ee446ca444d4b80a6110c67b4d278cb2352a691c569005e0e3a3e9c6590fa533de04b80c699e733cc1a78351149d33ce5e4834d1529331665e80bd152932fe2b381bf1fa1098e2f2826303d52f662a2934a973302240d282050ec92e3e662838b19ed1a3634a868c971b15dc0eb85d49717162474046e780ba039489043219f220c847bd46e58dca1b9c87b92d086430c847a14b7785723bb25a9c2a9055e3dea59ac19105e92c6e0898cf305ed19161c2800511ca19142284ad395a644aa574c00b00fd2b4e2b986d4959f0ae475749a18da6355c02e4945808a05fa118c2310fdd062612d818885af15d416b494187ba472249fc3171de626320d4c25b035124f632d85df080e181212cc1ad04b113160ef84c505dd0b7e0e5932e835306a416f81898b16062249cc1c3266924d612a93108a7f1e3c3f487df0a7e16b247ec47508f600ec47e42598b120962498c03d29bd24be2b381a70b1216b2494c6712579248e2b886770ba906ae12d81aa919f0f1446749218cde246e2f4864e9233073c58d4039807223f6092810291d311e423d82b291cf12ac8c448c18b164c24a6b8636917f07f471548bb83f208043a18dd8917322e445d8dfb0416383a45dc221041a3c8a45cce151e5208247b048b7916e084410c81ff1da122de45a8df303f6381a45ac201042637a2459c1bd1ef922261288c90901315142a3864c888f40fc93f444588ea14621d5cf1f1f9606cc6e84059916e0162171c4cd2209049ea5381e280b30de44548889233a032429593ad088a222438483790c8a0a8c459815d06d249643859393024e111c32483ab24a60a8402c85fd20ea12ac389812b0392050c1254127811a050409b88090a3101661bc88b302ba222406484470c920da432282a307560a8402c8fc30472078c1718d8b1eea049c74343ab82520eac3898f7491670de406488890c8a0a8c15087090dda016482993ad23e6471429e9029286e529c1b481e327b240e411c86f091130de41b742518b7e339a02cc0c906f2094402c453b8282017602e8f8d1d060b44756425186de22a48cf405986f20a8419d837901920164128836906de14ec289946c8a770dbc1b481350a76143ca36453b8a5622e2128d13b0dda03242228059026a05041bc82a303ae0a84295836906de22a492988bb0e12092c9c985190ae2438a02cc3790546076c02c84ab0972143c095815d06d222cc1b7405986f2016429d825106dd14ee1bc82a303b6057492c922484a30de402c815d0546076c1289259201d094629d93ad06f20a8c02c815d03b6496461780c9067a02d445f88b5054209d444c814908e2028411f844d0a261bdc347888904a2314c54d88ad825e51c2128c8ad1532146c12848ad82e62f4462b88ad191d2226881888917ca2adc6538c6f115b04bc5324889a5162a3c5568739156914ee1bc82a1019214ac2c692530e12407c0588137270101661bc82a1275a032445f80590a7613a4273836f2046194c222858d1112407a02ecf8d05920b347444059a75a22fc061805900ba0de4064852b115922fe008801b003a023482d48b3916651b245dc4b3022614f40ae48b7a27622da45cc5190dbe0dba45bc379279522d61bc8517116122ce89d853c911304dc44448b186d251b41b748ad898e22a67fd8368911314ac226858d0a32404c84147658bca098c966876503d5213670b8e10900f0e8459a92ea8ba309fc86a80bb28fd14ce9098b54890314cc45f85d11172001424086ed08ae22d428e8387070a007400b884d0186114432288c1100e22b2299c5d11172001424086ed08ae22d428e845b11660e0c1c38385003a005c76088b70716222445885330f8e1eb467c868f0186114433692e8911300142408db511821bb422d88b30ba222e445387c5109a00141c38385003a005c95b80c31bd92086002866788ba47122e8c005090211741c18fdf0f4244bc45a88b7279a22ca240c0050cce120445a84550dd9120640e8667000a14ac1c186df0d5204b42e886b5238a3b04563939b08b2213445b833d020a22cc28f84cd029a0e2c3a387ad09021a3c9c745d18cce22ec2a9854b117e222445b88210a7a139c2e84821917e222445b8667117600142a9854b08b2174645985d10b460e2c4104889800a14ac333881d0dbe1aa41c18135271120861c18fb8903b005c00e80c311111bf61e28dc68ccf22e4333881d1166229c3e2903d003a005c06186fd1111207600e8017018622e433380051112401c45a8db10f8a40f437ec973115a21348ff88a88ccf22b445c83830dfa22fc40e86671fb23f84410825d116d199e471801d002e030c3e587f509da22ec0028387070a1144444862b0cce16848a5481d8dfa22fc45c88b111c622ec0028387070a22cc45387d10f961e1c3fa88e508a2222431586df158e199419e85fd103a0dd2472c01d002e030a37ec8b91162386c3e8878711c60cb445886fd06e9238e4718911050622c2471c29104fe22ea470c08d088643ca46dc675257923561a88ace8e830d643a048d3867e2e3a467c02b200123360b98b2a8adb00d42b648cb812e50da462c03522c9224e3608ed891231ad490d487d842221f2446c0bd16ed125e28e84968e2711ec38943938ade)) (q (ReplayFast.packedGroup 6 0x1e9e03484db0f2e447c867471f8a4e1c7c3a387a729e9432e0fc82a09a1300dc86545d59a1217525a1c36502b618cc5a14b19850609f458c436386c6472a873cc39117e324a872cab91f21438e67f828317c92be6034806715f126fe4df8c36a1bf0fe494450cfa3ae449a774c35b1dd1130622d84c12031433605f937ca153355c6e04b358d862cd284fcbcf03d2314a841d1e104992cb6148827f165910fe21f864ea0eb0da47c850538c263fa492e9168a0973b5c0f14b038b462c0a7fdcffb0e9540a626f931300092626034806b1311408e034806b12ed18863109274a03f162c9014e7f86e639fa693c5631a4d22d610c88b495a71ae45694cbf805232fa691c4071a451a36359868c90fb159c43e487b808646a21fec45b07f91906283887a8c7b2d5431e86411b6a001485c408f8152023a80dc1b322a9404e25f924a89430d7425047d38b0e1f4a808c95b1606259a804c0bd28e140064ed834312e1130626086bd23e13fee3d5937c9b5303446d44ff794ae02fc5544edd89a63b727f9c52b0d8653aa7f8c2911ec127ee1c2838713f53f8e8a091ac9fbf0d0c8724fd783d22e0a7e1c28d1ec13efe66b869709e24d7487c4b1180ce01a4588949918213d9e33a8f989dd318cc7b38ee89f73133484f4fb3861225ba7c7c61f25720a5c9fb4f8d87163e4a7c4c34506a229da7b9c32904aa1c027b1c34d04ee2c8a7b0c35122e13d7e1a7834514953d562ea82f49e8b0d3c6104f4184fe52122e4c5c91ab53cfe3478b5a9e5345246364f238d7247f2787d14708d5175626390ad23b115d62ba85d49e0b0a045914e578542224c0f48e569df318ac96c4ef384fe0a1c5974eef88aa4612773d19d0c2644d2754c2471d520922771c2472886092276ec0c127b602e2322c3870c893b6e45e8ed98d361bc2768c5511da13b4e05f8ee69da3155c32747d586ca1f52581c3ad16053b3688b921129612e9e6d887c521aa2e9a586cb0d24893b2e2aa855b0c9d3afe28986f2917f052ca58445788ae464c6d788be96cb163436a47d58faa2d92756d3ad243d1b96372938299bb3d941bc8f9096070a0c58144a7894e1fda66dceaf159e0b4c8288fa0893b4da43e28539093a126c5114cd98682308266bc6b921a1333e87391be99673b4429b4c89a3fe07a4875874698a30cdc60ac6271e352f368d1926e96273d5c54cc1f51d3127ee2288004925b107c126492ba35e3f62446c88d1d9a3222446ca9902aa31444468cdd06ba04bc36e8ead19ae27ec26b8ac3221e041c3a3874919b644dc88f82fb182a28ec03380691626490c659489186ca18bc949488d98a22a640978ecb191225cc60a815f067a46640858bcd1d5a335c496892b111a27ec26b8ed319b63afc5aa8cd923a2333c32486472172495a446ca991d9632240af833d1d5a335c496892b1da6336c5aa9375112218ac34a853311193b4e54c8ecb191225cc17e8c149d5b3ab40ac8c889da30a449ff4ecd95323b2e6288bcd1d8f0cb4762c12f15813afe5aa8db50c56333c5e680c10c3122364468cce9d5b055c18489fa930326044bd4ea9808205fa0dfcdc11dee06fc7cd4ea59c5e3e741068f429d3b42e437c4e7f8c960c2418389868d53001429586a89bdf444c7714d879b0e3bb41688f8a9baf375c6f78e7e959f3a7415a8ace9d3b3dec1658ea88c2f185c30e8ec1223a011c8c191e09d37208c94f86f88cc3381c7b286611c31381e7038f43042a382a74cd3fb1d32519c7b24e99a50e07f47704e8b9d963a2c74c81fd042e3b4274ccedd04163b1a745cecb255a08749cf4e89812207d480d86f49d0712bc9814e7da4c205f2171c51f05c539ee3f787170de9394e37086990de52ae6729929714a60d6c55c45238a46518a704d2a31c1238b40ff8f409c1308540fe8e089ce339c416582b91ea939c674d82b51d31381e0ff8dff83fa38ba45fc5131d0a45ba45cc8b91bfe381c0ff88be9c0f37fc79f82151c0d37fe10b8219040237fa737c6ef116d16f62789409217216f48684e53a52e29ca723c4e51c01362688e86d0916f22dc6c44e01a02e3802722c2191e4138ae71581ff041a3a72715cddb0402378a3a1c7430a9203920c0c1f103de151c0c04e01a8ee44226fdc6b91fee0bd2108c1fb0422382a6f5ce011dc136266c48deb043e49a26f5cdeb040e37ea6facdf503fe3b4a5bbd18f16ee3a2a70bc6e122ce406a5fccbf91759385670a82cf056e3a6270acea51cfd380679682051c3137ce7b6821f1c3137c66fb8ee103fe3b52074c8e901d116c62d890b89bdf07fc73e4c5b98b637b616882d31d1537a68b381f29b8f16049314dbba09207c40f792c5013611126dbc1cd20bd03a607485189b5b4a0475c4da784ea034c6e94aeb84ea4bf410982111c7d053e1ac814e945701a45154ae78c560612572d0df221528c60978a3095af145c9604ad58fe61992518c6dd21e928967778a2505a20b3c7c787eb1d55053e05d812f029e43bc70d4a259dde0adc7b94361946228921a9c35315aa2b5c1ab8ae486a70d841ad835315d50d86573836115ed26064be838b1301300e0888c028e13144c38484508efb1df43dc47058892112c31580b529ce1c126cdc7c51b61362645b8edd1e52081470a4d87856e0aec78248d39fe2506219fc33f11a6361c1a9835f14d5361e6cd8a5c9af7) (q (ReplayFast.packedGroup 6 0x2046e0878d131201ac811897f1d9a25f23c6c9f7139a3f0c4bd42d782ce392435785c105ae09c23c1d3b309463d2216bc36f1f2231641a8834d01962fb2140d4cd13e909c6897815704e2526404082811b822774035897884e344bc0ab8b53020e09c461f82d708ba3e622e0c1570b811aae355896300d6255a39dc31715251706897909f1f3211742e046af9c92059c897815728de0324734837f0b821abca4c80811b8202ec56d46af817602f48e980cb179517060648e69201a1704a4c80811b821aae0338a2a8b830324734900d062e3fda1bfc37f01764cda1bfca7f017e29321a3c9d90196273a16bcc8f19060dfc64c428181022be46e0416782ce43940ae8d8309620a047248697212e44045a790bd1ec90a060ae84b10d6a242c4868b0128e644045dc90bd04fa3d920b3d0e510c6059a0e0cc17019630a20b3ce490d82467c14040cd85ae06bc2e0834702b21b1432b8ab91f220dc484e815519ba0de40e0819f244248cc2e5868f09c63e6ca188f9302ce03348814167979e32d405d91731d5a39a2066c12f0aca0e043c1877b26d21b740b387b10f1a2b0c9d987470e9e1aac3579137102a1cec06683288f1b27c41718a0e8f0733ec1c58cc8868f056454d8ab91f220dc484e8a8f02aa33741bc81c124663e64271878d068d17060ac82d7157217045c7812f02aa33744fe911b269e340c5f287470e9e1b7489b88151ee5170655b815527e90b5e0ac81af05ae17046da84691f3107060408dc10382260c0348b0e8b831ad487043479f1a2ab216bc159035e0b5ca2a8fd71cf6032c5b68f4285af51548898f1a8503294c55280c90f0506be14081af02ba0d1c16b87cd0b820c2440789db06a243da407c34321ed17062e0830913ae04bc40745c196aa3c6c31585c1158d1f3616b87cd10362af464689e5195a30f49a7810727664da436e812f0e8e126c251873d226e127c51d8c9700d2524c640481b85ae1f344338a5509d2206c5539493248630dc4df8aed00ce0a3c8a24aa78d7235fc6c18c3300d2370481991e900fa002c66d481b85ae1f3440d8aa6963307e492182a4954f0dbc9ee8bbe94ab0db49918f9090cf27a44e5881b86ba43da3e6c2d709d2471436f86b516aa460476d8695227639a481d8ac716aa337c05e8481115e484c5da42d785ae1f34184895f221e25c23e6c2d709d21b7c35a8ac716aa3c6c8c08edb0c561a542e0886710d214cc52a80c9154e1e0e05f8e688b830cf43c142d789d247144b08a850b822c6435c86d50da20c3434e8a2905ae490c87c45c190ae216453e84e90dbe1ad478d91811db617f434a8a4d0a661f3453f4347850206bc0ae881b1f120d1c18485c0944704bc7ef45c18b82276450e8ff1144117060658251062e27fc7f889ce868f2d4c1a3810704e232bc61f936906ba1b740978a2315861cf421a849b0e8e326489b94930b82320a138c0cb04e13e2684f8f89206a25b27c4d0b5157e3e2487b50b5862e257c4b8834526d642d4a5950e394fe524c53d509f951229ac1b78a4d06b63e4258cca8906da29745708f9090370a040d7815d10362c6484f90e3062e31cc0978ac117d1438e36f86f51c9244f4a36833d0c561e0a84fc281035e057440d83471c92427c66f913c868f0d1c646509f9766032c5de4cdf81760a0c66f4b1982ba206c5a98e491632408489e80bb19bf3d9402c8e6896a7277c06589e690372d4c40d86df1c9244f4a36862b19be40d618b8aba99bf0cf436f86f50f0752cc3c187f50bfa0a44332481b8dbe1bd42fe8a8514fa206ca498a7f0f9a293240dca85150e206c9878a7a96a71b7c37a85fd12c225b4148895f12c239244ad8b5328d92f7607884d1251d2e3e62980cb18dd27f687589fc835f05640d74b199352032c4d94adf95422acc1c58a94835f40d414090e315723e4466e8371213e337c5f886b915be2f8c58c81af285a2e3c7c94adfa7ca509ca148107269e1d243a78797102a1b7451188a50e02126c2518bdd0cba0a3c8a78adf035e2f12894d31f1e31446e9458ce318a64fac4fe50e39572337484f8cdf0196438a66fccdf05062f3a84fcab50506294a81ac159206941d62fc90a303ed40d6140815f067a25cc66e9035142e0bec4e2503585064f9417d8b968503055c140443fa06a1462140c28102aa4392140c1550dbe0a04275853d0dea35fc724946d1eea165c21f4e49867e41d25a9d1bf0c563922140c155050213c45aa8ac70d6a1b7c6bf8d830dea1bcc45e8695232a49641b4937b098e1a5c2cb8fe88503055436f8d7f1b061bd4379857905024ad4314919520de51b45a981371c5e427c67080a51705427e9458c8b0602305a140c28110c7218c9458c8b18a63b145e74863994e31bc7628be485031b7c37a86f30af217f4541886510c629cc55a8ee70c56294c1408e49237d3f5e73d8fd71e852d4e5398b5314c52db684f8b6c9faf31bc7eb8be4a227294c5398a410fde4c1a887c34521ed10fe2f4843ea20b25944b4838b12c5440ea1e8c64a1f3433c7c950f381aa370238fc3f50e3d2af655e90f9273a32b262cd0f319220d0c62c4abd950a2af41a28a74a1f30d441ae8c3ca1ef0dbc7c850f386a20d7461a50ef9dee48f40dd931f1b8141968328934a1db27f44b590eb81962862872c36f21c9433e9a28a7c901b1b74291880d2561) (ReplayFast.packedGroup 6 0x15140cc46a585de07245c58f1882ff028c34880411b8203347b286a5033e07140bf8f9a8d4b1a940fc8e8908651a9629787191f323d946e0872f077e1a943c8cf9d1f36158c7b2865f00820234059822d1e8617843c88f1911c23e7c33f930d0b0e095423687d9085e4f0a3c8c24f0b1216b43df876a8e5f3d943978dc08e333e747cc8f651b821a942978dc110f63e4c2b489291f3e1e442ef865b0e3206aa3c8cf190b260734839472f88e211a497186a581a639a2348cef70146050496e45e3812206a60fc81ee822f196498540a38146045c7c985e30351099e3958755037a3f420d4ce2f1b821f3408b8f930352099c11c9016835338bc6e082670f9a3bdc7178dc10d2206a47cc46919dee37041028f431efe18060678e6884cf045c7c980a304ce178e1ee8f988883069c49792cb2431099e7ce8e2f1b821f3408b8f931c5e028c1338dc1077e03342978f9907b63e6c2b183d51cd2236c7cf8659080e3d0c80d8f1903921d7a203c22327210f560678e2e84cf37043e68ef7043e37041df80cd0a5e3e641ed8f9b037e033c73488db1f3e19647bb4117814638bc08b826700760f547b283cb1f3a03840518117077e099c1ea8e2f1eca0f2c7ce8f9907ca3e6c2b280cd0a5e101c7a1808901a239a41758f9f126a1d9c3ee81c32619101e01d84c287970efc4fe85691a4608643c7844101a21fa47cc80891cd20f2c7a143d584ce045c1ea8f9d07c715f411c8e6a87ab099c08b80a3077e38bc4fe8f9907ca3e6c5658d230f1e1fa42b480cd0a5e110469380871f3e236c7344267822e38bc05183bf019a14bc77b856f080e3e741338f651f320f947cd887d03721d643df80d107234c347348f9f05d719b495e42679c5e028c08b84071f3a3bdc1338205271a3d0a133ce2f0146045c2038f9d05ae3bdc1df80cd0a5e3e6433d83d507ca0f8c2368f9b271a3d0c2a08f9f0b0e0e440de85e51afe360c0ba87510eb61d8c00181eb1e32099c0e7907326323e4417590ac87233e7c2f2856f02c238bc01783811cd2114484d85150ece052482a87d701da0e4434888028a83236c98f8e691e32069c3f2875102e911060179057071d101e77b802f077e27f4691821f0f221cbc0538085010e50dc73443cb87ca352c7cd8d271f3d045e7178dc1022e1f3213ed0731cd1045e0518d7f1b06045c13e82390afa0f2c33d86290bd641bc3798135208e2b3a1e5c239079509f608b8dc11c5e00bc05183bf1f3a15a42038d230f1e1e443ef872f04fa07e41068f4320ba3c641e584411f3606cc2c480cf0b5a39a432c91e51f3d110633e81d7053d0f2e1c4922d07d509f6066852f019e029c73480891f323d0c46d805920ba088c7cf8f911e3209b459241179b8238bc05183bf1dee045c7ce8f99035207e410287ef1e8506a616b80cd0a5e06a47cd8cbf0ea21d8c0678e6911b63dfc7cf8f4300b217947c8826703d506a633d80cd0a5e15c46b28f43019e11b473484432132260a08bcef71b82101c10f856d037e069478c80f3819e426473440a39c5e045c7b2860101463e4c8e4803d2732034490f8e688147180408b8f651c5e09f451583cb0076028c070c1f91045028e32b83891f3219dc3368f9b1f3e1594051872b0fba1c747cd8587007603447348053243e01fc12e819f039616ac78c81a90d8a48e481c8f7a814700ec066852f01a239a4029921f00fe11a40cf81cb085e110478c825b023600bc0688e6900a615940668d7f1afa36046c181250252048c75784c70d4a294c0518db10f8a4374070930d0fb21efc3ad87bd0ee6062480f85411272178c86c40e182c60e0426983c107161eec02880e101e5294e0688e69014e021406143cb945609f47178601022e3d947ab81b50ea21d5c3b1872d1f3219b47cf80d11cd2294c05189350795294e017893d81a239a405380890797232c7a141b59dee06d40ba427d9c5e180408b8f99145609f47b280cd0a5e11a490b83af8076014c97181d900fd09f65158e2f022e180403280cd1dee09347ce84071eca08645af84d30cae3e642b4852f08d20344453842f1cd21f2422192e30f2e3e7c2d085df127a0f2c7be87e3075e09f49e1493f83964c7244ec58d03b245e2407c0d51c5d1f3606a8f648c03045c7b290f31c5d045e51587cd1456195c3008e2f019a14bc7ce8f990cfa19d42348f9b1f3e177c44e8ef7043e203c7c9803d253a46e4040921f16ba0a5c14d8117091e488449f489d83aa00ec040807f00ae014c2288515024a0522407ce2f037a4432300ce2f1456203c32b8f990cfa19d47cf8f9b1b8218047c990631dee06fc10f86028c03177c2b184070c02227216bc089010e0b5c7a14a2b819a14bc2388f98932315ec4c84a0f8c5217bc74c49fd880e3e644f8c3dd1f25260e7cf8b991e3123067cf8d4b1cd1219e7b28f9d08660864431c1ef012238ba40dc08d1cd1203e7ce87cd8cf63e623c6cf190bbe23023c1c30b1f65063ea5e8a7a831b0c2c818411785ba067c003804b022e063c1dc8f1900c6076c0ea8f9b1dee06343ae875302ea3e4c16891b91f410a0614089628d5f0efc23445c184b23c6216bcf7f1cd109c65e780cb17c906be0fc80b282cf17dc6a940cd835e03340b38157225e392416e86af0b8209c416b91c5293211740408dc10f1a01a40338b1116122c2c3c18aee8f1b)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x42647349043213500d62b58029044e00d478c81a51f021d443ad9309272239a201ac029044e07440dd82ee80533e6401a803f084238bc7b29217006a00a40fc803f084205947b24029806a0144014803f084238bc20e8f93005e3d9420280d11f3e028c7cd81631e860224053872b0e3a24fc78c8259031344ec7344163805203447cf8035007e108471781631ec9034601a8051007e1084717841d1f2600bc7b2840501a23d0c1179391242d03460449065014d014601a803f08423d5c717841d1f2600bc0148f65080a06d43ab872d127900d601a8f9880971d7c7c940359f3a06c47cd85631eca197c01a8029007e10140288e2f0432012c7cf893f1e3206b42c480d11e86058e6a5921680973e7401f8029006a06c40288e2f02c63d9410c8f9b0cbe10142ef85871a4e1f8c3ad87630f7a062478c81ad04b60964001901f031639a47a1842f009633da0c4c03b00aa072c03f416380523d941e589f080a33e747cd8405083e01440b181f9215e10ca0b1c5631eca197c202893f1e3206b42c480d11e8608b485740519f263e747cd8f651afa36047cf81c31e3201440fc886680a3096c0d681630b0e177c1c085630cbe1f4c69383c307821f8c3f387210eb61ef42a187dd0ee606240c586350d5a1b6c2d58293069601445ab91ce838700ec7ce8f6500aa072c03f83bf277a070c3e941b1806a355c01440a387ca028a01ac0351f3103462f0824f240a1daa01acf9d1eca3bdc109803f080a00d4717824d005a034478c81b11f36197c0dc887d1efa1d5c2ef85e10e5a3e7c7a180a7010a4112068c02d1eca084c2b58029007e10140d085210ea21d643b187211e1603420d8d42b0051034606891b711823d0a01acf9d1eca3bdc109856b005200fc202841f1f2600d40d88f9b0cbe06e4304852083633bdc01a8f9d1eca084c2b581ab1e32068429087590e4246dc7cf81c503623d0a0e2c0910ca506ae02a81d30d4900a60148dc11eca3e6401f8421101d00a66e08f65101e3e740148f65035607e421990af1f3e405c7c985691b8200fc20293871f3607140dbd1730fe2543408b41ab9f323e740148dc11eca00fc202841f1f2615a40d58f9b0cbe07148b9853f0fe106ae7b28f9d03563e7c0b485770ce2163420a841f1afe360c0698e6908860014a878519222a0fc20d8c5e10ad21d6439086068357107c7c98569080a46dc3f187e70eb61d8c82a81ab0fe23c647cd8593039a35141168f430a0a09f2014cdc11eca00fc014880f02ff10847cc40299b823d944078f99007e10147b28f9d1dee15ac1098dc1005206dc29087590e4246dc7cf87570f1e1d443b1841f1f260e3c3f883bf1f3605fc0d882531cd214148578f4284a73bdc7b2821323ca110c4708f4308de3c64297824f165506c6058803e82ff195c33886050bbe3e7a0b2c3d11c0d033603f805503623c62051c671113900fe06680a302fe0b6c0b2803f1dee075442f403f9f3200fc0b2c2db02ca090c9a68f9b10be072c78c819f0afa3d9401b852f1afe360c60380b31e860234047824f1cd2195c12c87610efe3e649a68f9b0afa3c541c88f931f3e15947f79041085e1aba0b2c2db02ca3e62000c5670b1224bc3ec87db0eb61d4c0c580011fa1059677b8f65006e17f4050852f05d63e6c0dc83af27fa02cc7a18e99010a023412a8e691f3e094c336919508e236bc1df8164875f14bc1758f9b037217f405081f904663d0c12a8f9f0cda4af42388e69077e0f74129808b02cb3e4c0b288c50ada1d4428d8fe10ec61f1c0f5879d0bce103212ac2eb1f36159c0dc8255077e0f749868f930fb61d4c0b2425584aa0bac7cd865d037211a4998842f1f263fbca4e816485d719dca1a42db9afe360c17582db008215f47cc823f0cf6023c05942db9f323bdc175803f847e14bc33d846d17b200fc2f493c90af21bcc36f864c807f08fc1d785791f421bcc28993c1011a02cc01f82db1d5d0ebe11f8d7f1b0618a409b906e85d74a0417543918cda4652175cf991b823d9477b852f05d63e6c1d783bf07222a6465f43918ace06dc3ac87bf01a60e421d7cef70ace37047b281b708e219b47cf89911f2645cc98687db0ea605d406981f91d320f4473442eb9dee3d942b8867705d607e450742eb90f63e4c2b7852f0cee11c41df81b70bfa02847c088c50ada1d4428d8fe10ec61f1c069879d1cd2103417583f71f3e24d40fa8f4282ff028c066817f075e50e477b85410a5e3bdc7cc85c1037a3e6a2a0cf9d0a5e3e6401b93ef1e86081c2b585e10b823e6c34883bf07ba3e4c2a081751f3e1d643df81168d2317047cd803727de3d0c23886751f3e161c348932700fe39a402a8e811e311a4601b93ef1e86073c14b8f1901663a0440d45c18cfa50d21d7c0a302fe03347b28691075e355c0e18f9a875f14bc7cc8f65006e3e7478a8f930ad2301c7a18433075e0efc1f287911f3639a432f850520821d9c78c87dd0b5a161416f43af806e301c7a18f651f3a11c4234842f075e39a438c85051f3619fc3b386430e3a0b7c2e047198cae07649a686a50ce208b402a8f9f25061e32352c037268d1826304875882ff028c348804102fe08dc3528179833e05e2352cdc11f3a21dc7cd823700824fbc0598f43011a178473486a50e323c64130915d0ffe3e4a38cc237008202cc00881c902fa) (ReplayFast.packedGroup 6 0x19bc9168f9b00723c649c68f4304ea3e4c467825f19ba0a82016c031005243bc77b8027006200a401f8405006637040178f4302fe38bc016820501221cac3aa8fd102ea159c7c98f9b03b60f843fd40339f323bdc013803f080a10742108f931c5e15bc0178f43040a02449578f80805f009c9c68028804f3e6401880290096370498f8f19006a00ec02c819f007e3e740138f9b006638bc2028675227601447348f43010e098410693410ed21cb4827802f13e2033202cc035007e00a40188f9d004e3e6c0198e2f0096370498f8f190b123e6498f8f1903aa19d489d8e6900a23d0c2f0820d1d010146111829e80973e640138f9b007e00a40188f9d006638bc300913b006100d60138f9b006200a477b8035037e069c8944035807e00a40188f9d004e3e6c0198e2f005a087c20292190eae1cb405380871cd244ec7cc403380663bdc11b80351e26370201ac0331dee08dc01c8f191f3200d47a18405083e3e4c4678261031100e60e48f67053d00ce01a8f43040e00cc6e0931f1e32069c98f8f190b1200d47a182070bc23a047348053259e110c7cc4033880a32fc3ab878f0fe202247c940279f3a00c4014803f0ce616340198f19007238bc0288059171a02140148031033e15dc0308f430b1a19cc5c683bf007e1014013904f0e564154691804a80b3014401490ef0061014601f8029006200cc78c80391c5e16343398f9d00a23bdc2bb81d7171a01847a18059010b370405183e10859016601f8405004e0164395904e80c3088c2fa8e7c80b30efc82a8d231f260f6c7cc4051807e00a401880331e3200e4717858d0ce63e74202821f005a48643ab872d0122029c7a180871a3639a4221918480733e7443b90ef10ee3bdc01a8f43040e15ac2c68673007239a43f28751095a05d46e08f9303b60f842ba4039806a3d0c43b8ef7007250fc6e040399f021d443ad804d00b23e4412f82e1030d00d62fa87ec806700c42c680290ce600fc6bf8d8303a24cf40cc801100c2017c2e985770ca60a7c058824a806300a401f8405006200cc1f18dc1006a3e6c01c8f1902fe38bc0678e691efe4a0c4678f93009f10747cc4039805200c401982390392034201ac02900624734019c031005200fc77b8035006639a47bf805080673bdc0428f9b00663c640d3816100623e7c014803f080a013c984875d0f1605fc71782d7005a20d47cc841d1f260e041c9871b08fa037c07780391d5d00ce77b8035006200fc0288ef7006600c40148f7f1cd207d47178835039e03467cc867b053d021601a8ef7006200fc028802900623dfc73480851c5e19e46bf8d83019e37047cc81db07ca248c04094250252048c2c79152810b07d401840519e8608140bf8e2e806b3bdc018803f080a00d47cd856700a23d0c0428f19034e05fc7178091255e3cca042c031010a37040198029039e06f41774085807e101465f87570e5a1e3c04887f10109014677b80350066014401840859f26108c71740519dee3e6c2b3803f080a07d48348e2f010a00b413380a6806b3bdc0198031005200fc33c803500a2067c14f40519e863e7c17781db03a2370478c928317324b34717875d08461d4c0ba8f92806b00a477b8033006a24640ed923d05dd00d601880291efe39a46e083d5006205fc01f403380623e7c014803f080a07e411f82291c5e3d0c16b85e501221cac39487550ec607ac84d92831cd242647cd8567037a3cca018c0291f3a00c40fc8033006a3d0c10393f2806b07e478981f91f3a3bdc10f8862806700c40fc8f9f1f3a00a401f8405006a01447a1820d1c5e010443b8f9b0ac602240bc80328113107c7cc40519b8236147178601080e00a201acef71f3a00c41038f43043e178c71740339b8206dc7c940319f3e3e742ef8029007e101401a8f9b0b0e196469387e30fce1d8c3de9055006201446e080d11e3200cc7a192832136098c31b8e69011210bc02992cf1c5d00ce0ea93b7044616042c18fa11f2600cca688eae81a300ec0ea8d7f1b06417402a8f43213639a4839940300fe481c08984ef215901460188f9f007e101469387e90e5a1f9c82a87e30eb600a43f88f9300a23c640d9878926124a0c2038e6880a300a401f8405039241748268f43046e38bc0448027014d00c67cf803f080a349c3f4872d0fce1d543f187630eb600a477b8cbf1b8200c47a1909b1cd2024471780511e32069c0014091805a4212028c1cf00a64b3ca809326806300fc2028d270fce1d5477b8cbf1b821f743f1875b0cb2177c0b680511e32069c49792190a424c240ba83bf1c5e00c47348f9301223abc029838301ea2d72028cef7197e3704014803f080a073c85587ed116638ba01acf9d006a42a401488771c5e3e7c01f8405004e03cc0eb822320bd00d67ce8f9f005200fc2028ef7006a37040288e2f005a0344079cf430112029c394876321364d0473490992505034677b803f00523e7c7ce80351b820144717802d080a24644658e69010e029c3958755247a4862028c1db0bbe01447a180d11e32162c0798e69247a3a02079c0530d4a3e62068c1ab1f3101461138d84806b3bdc2b58f9f006a38bc06880511e31034601481a51f021d443ad92cd261209b473480591f2101460798028806b15ac7cf8029007e00d47a180511e324a0c02681a50b16423c0c54051880a)) (q (ReplayFast.packedGroup 6 0x5140ab831514d2095218ac27b014a070c27480c506561ae418a85ff1c7e1bbc368431584f60a1c0529157238a0ebc18a83c3157a0f021e1d49916190c5627486b9100e0a1c0528315061225b44eb812f14ca26c218ac6b909d21174a4c808106120c54266838b1c22367c33e806b0d9a51ec4bf43158a4a27b44e6896307ea02f41a286dd025e0c521d7c27b050e02948ab91c5225e11649218abd054a344c6ed83af0783284455791a718cd0ebe28f80f112da275c504837b8dba04bc38f4347817a207c3988346869702f425387fc868f0294209432985a60b8a175c36d1f490b86146915e85b701a41d680bd093e3ee461c42d7989e331454a94cf115909966d48da284ab0db471a41b5818a0cac12a81570676277c5018965139e06d413d425583864714062814322ae22341328255061229f463c8c35020e01a41d7425584ca44bc22c825484cb0c246484255861229f46468c8718b210d20e5c6b91839070e19c8157038609544f38caf187e1b740e58c8300d2099426d8143150e4e24561835d07121d243a78797102a48fc1e44265838609544f381cb190601a40628c8f194213441c580f117d61edc3dc87990e4a0f2425291de839744bca498cab0396326212ac1c3018a14bc18881ac83e344bca498c8d187a2af45428c97014a04bc80441cf8f4e1ccc0f841c38656070c18489d914420cec4ce8287039d07c603480dc83d7136c034918a838703141958317067609ec29781c30b7e032c4b841c3850e14bc0e181d1868e257a062c1570189072e61f8caf117e2a1a062c3392006095406289dd0396471449b845513c2258405e83ad03a21ad436f89cb025e2d620e8c96113c202f44f289e90c5a30b43d7874f03e22e920e5c255018a072c17589e1200627740f589e68397031412a89e508c60bac4f0924112c1031612a832b04ca195c148833b05d609ec0e581d1158e2d5419e862b05ae03144e8812f05b626aa062cb550c561ad4274833b04f60bac1488657017a2eac39887f301b2452c2d08663041a087c1708015003605a40b680c51c950b865aa84e92296163435a86df1db604e41758005067614a4692817e85af2b1c19d827b05d6257c0648369201a395c4ad41d1852207444b88967078e257a0e5c26520060954175833b04f60cac19481cb05ae0a4405e82e10ff22762194c65712c6176c80841d1865207444e841cb93da072c4e643298522523c05e90012376276a170cb030396268a16dd01529fd099619d827b050e0bac132825505b628244eb94ad12d90b6e19d827b0dbe0d2c80184630c3a0514216906106f50b5e1858a0a84cb0954195833b05d609ec1438265126e287c4eb8f6112d909961438265052607461438f6103a10a4e18589d884cb25bc4b881c312bd095618482e120060b5c8e284e908aa04e40a1833b22ae123c145826500d2095435a8ac7067a0ca40838393186e324c7fe91de84ab01a4149810704aa0b6c64d8c37075f4da439e91de85b7195c16d429389d2195c2948a7f15122a0431680f11d7634d41498b6507e10996247828b0cae099463e432994fe0ca452642d78a520b5c1fc93130956051409c91c11ddd0b5e17083090676123c14583af00d2096c18882d6875f400c1c7426581e209921a5c52923e6137c09c8143088a104424842e1a0060b841a5830919022a141758c97062221d465585a109d2452a1d2c3df275a48ba1c9d0ff10e90e3e1888c8285c30b8449b838f061232b21c7c2e1238a115449b900306560c246408c3d150a325c3bd82b911290b861a5830905c10e0653482268697051419d846304f61874216901706f50ca614186311b490bae98984af07be11548f983f920064eb40a2922e85af30fc16b8c9885c332aca6e8a8485b70b5c4df914485af09a481f90ba85871b74194429f9a6235d41618d42852712dc35b83f084fb0d447af426d85425072135c12f1019099e1888c8e84cb0a8474f426393d20bec606425984b2279212fcd951fb9096e1888a8684b30c446554255a1ce328a129c6dd1dd106c60d88cae849f03c46f14229899a04bc27c422783ce4d0c60641b786ba06da102ca8106ba30e20f3cd0b03cd07c64e5835d12c107ae58189a483cf2b8452e41db868229620e8d4ad1419073e7b0896e839704bca5541c5820e288a0e1c345036506fe1cc84c0836f0d6c52641b5850e3d820d9d13926d506c654480cb192106b65a98960835743543c08f44834b39cc0678e3881df0324a5380990891028e997859b00aa2c5407780a2831702a4805814125a906262108470830f04c428c417fa17236220bcc01116d505d6121808d241505966ee8e2508fe38b20b1c00d003e040a0b0c5791d4104a63128ee681e7087c71740efa20218ec0ce40df9e7a4bbc71340d1877e11c2066c03b27f1029e90686f481471b542768080812302440518e5104be3962051c26b04ca3c22048ce651e2e098479c4085810a3e5a044c64b1cfe0c344f340878e2e1c42042cf3d040e3bc2030c6e116c217c202cc0bb0d5501466468c3d150a325c097945e809f07e40f8404ba95200a201fc58d0aee175a01cd2530bea17e49e240359a12079a019c4cf081100c6143891080071d8c001402f877e11aa016c3bf074900a609b8518804f009c01f804f007e10140148031004e00b411c83e31b82) (ReplayFast.packedGroup 6 0x176e5f391491751174e1b891f88b83114c86f45b9946231ba2d5c9af27662ea22d2cf291a01166e8f585030fa9163ea5d83d288c702bc231458b815a0504a6a44439faa1f1481e844321d24fa45f6444782aa133c4d984ad14010996223926e81a7511413280d301aa375216bc2d718dd129e2538ce685af0b5c55b405da24242cc02e45758b724ee22b7c38507060f9a075c0f701d515b639f91268a671adc276937e86bf14cc539853317520d7c5fb456b8bfa19a20ddcf010376372a0d1ce550346393a18fcf5b063e3cb22b4c51d0a3622322a1c6131fd24474451446b89ae11aa16bc2d71a0515064ec817312bd14fe6378a730196314a299c53314c60d645cb453386aa4fc2290d1071c3514162d28f82834f011c0d344f989ce4cb226ec41d1259133e4b8817314411306058889920f6011412244ada1aa366a253d3e717d9127e5e9835f183911ce3f59051085a04aa235cbad18ae4f9c5fd44639b32339a22bd03d26d22fe2221cbad21aa31da204c40912e110be5988973163d10b60098ae88843257c4ad8971114a25b20cdca57157e066c554440992da2574885895a86071df4683428f851e1022035c06b0605066e05f819a882713c4206c63d22a1036e14180bf01b510261418ad8880f3a647448f5687ef13b4393419b8c66066a0d3d063210502260cf80888003069c00043c7878e436a1e1c21907850fcea0f894084bf33ac12f418788f6061a08bc563022d0fc60198ea687cb00cc95c43e1884626421efc6e10d190f56019918087a3185c8ab43cb8e2e36ea1e4c0331f1d0f1e4258456878722ec45a43c18d6e454a047c0ab011d0ebe0198f90872313a476d437fa54e37d2043c89306d2021a127c351049d08a61a8822886f70fcc38243158a363d8a16dc7cf05850b5e8a48c2884db2a240b98cae84ab2bac6f992fc842337ac1088df0836f0d140db421f9c16087c76a424f86ea08a63c088d5207a437427b84f526cd060e44580bb0305073e27b84f509b1070e1a68f04836b146c65940e389964cca06cc4f709ea1dd426c40c583f23bca028c287164500ce19c8157036a14a436f833b04f600cc02891f309be45fc7008139028a1bbc34e8445209222dc071825e80a300cc19d827b036a1b7c0ab80c50a52070c06c84e90d6a2d5476d8139028605148ca86a90de21a5415081cf00a20c544f2405184f6036415086df16aa13a435a8edb232a1bc434a86a90c5614a40e780a50452041c18a890f0a660142114ca85150217fc12741cf96aa18ac563833d191a23fc53e8c35051614cc097837f29fe2eca06cc157039e277c4b089e713ca278c34985ff02ae02945ad89dd292603644f041cf84ce02941148255062232846418cab01e20e2c14581ce84ab524c1888c991956036614580a5017a0fd406c87a30e6213dc6314229814a2a145438a810bfe137407886930f3e2d6c1fa90e2838700cc19d827b036a03140ab946f225e00140e1822913be279c4ee89e113c60294267838b04a908a613380a504520c4464c82db190508a61338a7f14f62a1c54090cf09b60952019c33b04f606d436f81570a5200cc8f984df22fe380409c81450dde1a742229049116e33ac071d46d0cea0a82019c309067609ec0da86df02ae031429482870066038c27486b5238a2b1c5aa8edb0272051419e83910d521bc434a8229014a0b5c1a3826d087614641508d1484db09ec1368a0885af09ec136896c84532d543158ac7067a259441889cf0a6604bc4fc89a9017a53fa071c33b04f603140ab852f01c608a405282d7031a04bc0658a6513650b5e4b7896912c653bc4b640e3867609ec06281570a5e524c0a28229014a038c0c68343068e0a160658a0a831b032c4ec40e392de25a44b686930bfe390c3778e3e80670c2419d827b036a03140ab946f225e00140e18229014a00cc0c68285140a038c4e94285814a13341c58285068604bc1a38a6513550a164ec89d104ab1a4c204403392de259c4b491050d2600ca114c30b1401070e8e2814516aa09ec8f1867502d2070a113c0bf14a107c626890fc838b15149524087a5f2021a0e1c66d25f222da0dac159038606d40ab833b0272050c0a2827b22ae08a40e289e91946029407881f106da089c6ef41f184f602940e19157194627a4062837b195a07c4a4c8081050907160e1814322ae0cec13d814502ae0cac0528287038a0954534836d1bbe03c417c89c884ab0cac0e181570286455c19d827b050e071405281450272031412a82d6838b285455981c518d50b5e0e186b904f602940ab84e9018a14a41848a1f0bfe0c54152924313ee3cfc36842558d724714274912f08ba526440382d7131202046cf8c5f15be0e2c1c98cec84530cec13d81c3028a050c09c8157036a031405282550452195c2ff837b03ce0db46ef8e310dde4ad471982af058e38721bdc27b0cae13a406285290d720a8418ac28b0cae0294a0e8d1520de479a114c0a522ae471418a81e706da377c1bd912f08ba08a44f182fb180908a60788961139627744f0822913710dee64f80f113c90c560529157238a13a435c81f1100e0c546408c9f13ca0e2c0788de0862b1174a4c8081062a278c5408c7d05b6324a18ac4730a3e0a144b089cb06f62782142c0f115f236720f8d12f24860a140f84255867609ec0da80a50286))) (q (q (ReplayFast.packedGroup 6 0x3a404f809d0dde11d42728113231a142c07e8149294608fc5ec40e988ea1394089809f231a142404e86f5067603f4a3482a4813f154414c809f01d603a41598013034103a604e815501d20a72075c15501d2309c04e409f82aa03a404e84e508ea044c7f986c30aaa154c14c80f716360bdc283850b03260324075829d0046069c11d8225013d069e074809d02aa044c36180f705ee0a740c98299034103de0aa80e9013a044c36185550aa6153c2a282a306de12f46f740e9813a044c59a8379053203a407b806f0676068207bc113185d03a604e82a10d86044c0c88b350aa603a489884bd06dd03a6361855101ca0bca04ec09d0226139423a80e9215a16640c88593060a35a489986ef0cfe5052074c09d02261b0c17a83772636027436181130aa20bcc07291310dd6139424884750a9e0a648c6928d01d2535420c833b08ea391c46982110989027636185510a9e0a6408984e508ea027472381a705e606e48c6928d098e13141dd8de90aaa154c272847525523a2c1f091f509221ba407b8ac48373044c23a84e5034e3fcc2948d3726920bbc26285b50b7611bc6c641a78d8642b40c885d526920bba04ec1a7013a142437a41a7853211d42728113231a1b0c26383bb034315542a980fd2732402c44c409d89ca11d408986c30532189c04e8305048606440d382f30342463494681dd29a9068628587eb0291027604e86270c3e0a6408984e508ea06848c69398834308cc0fc85851aa235cc6b093151b2e17940dc85931aaa068474093171a5506e66cb84bb0b3e363c0dc8adc813b189c122809d034f189c08984e508ea44c48fa81a7231a1424379409d85321ba404e850b01fa052204ec4e508ea044c7f9809d0d8615542a9918d098e1464a6a83bb013644fa19bca7d02e6323a14cc11301fd0a560fe8dd908fe380a0e0c21504123a3c23f8f268347086c1048ed481ff139407f4195841a3cb207fc0ff27a9059e50380c1135d046684990c3055d045635b8b6481df3aac15a8ea28147052c9a7405d8162189c9608ad71132483437c86e11b5e429202cd3e107e1007e00f829906f2057c40e829502aa059c0ac833700ba1ae494881190d2a1a6c08a819b014616642ce8533081211c46e480ef00b104663678dfb22562d841fb405d803e0de40af829502aa059c0ac833700ba1a7434d90930d1e47ec567835f25360d4c07694cb2532124c40180c3032a2acc5f080bb0345017637c823900b9016656d80591ce9007e0b3833706fa007c35c8bf102aa056408c84b327260edc34a86cb073a187c84086210d0a0704010938505662b3a1cec16702320edc34a84ed066e05641ce84098162189c960817b08de41f21dbc167023213b419b81590df21bcc30f86270dc20e7208cc167066e0df400f912b0232187c919940921023b8c371816d03ee007474e411982ce0cdc1be801f22561a54569897317e2055440e83b7066e046456743b782824a64249840f0186066c06985330aea020208cc01f12e620740b3912b0d2a2b4c0ac833702de039481b819b113214cc1ce401f82aa059c0ac833706e249ec628945524ae3c6c34a869d2126007c08c84ed0739046635a86df2296046485f8fe8803f003400f816902062dda1cec4711f320ad41658f8501ca3ad216bc50f0a124a348b741c18d361b8c8b785b10a6619fc321846882cf05640b3419ba2de4b5a0b3c39d02ce2f941ce8167156e055450c8107038225cc681836521aa49c43c9874f102a16e46378cff27661b7414c861f2102126c25180830e02144c677862b0cfe469416b8cc682cf0e740e0897302ce0a6414a8155033625bc1868a2e83370dcc2048421015e111a0b3c39d02aa07044b98337088625bc52b8abf10da21ac53b892b1576187c84086f90a261b8c370862126c22a7c2c0851d0ac2066c32183b708a219fc0b385b51d51110e1ce81c112e60dcc20484d708c6110c27b84572341118e5f6846318ed111e2238be9095a3392223c4d70a721f14448830d15c510861868b1c88130dcc0578446873b0e740aa81c112e60cdc210861f21021be431084088843108435393f50b5602ec3fb89d50b3631b2210c3111435102618890ec873b05540e08973081247e4840833d0db20e748e78521102510260aa8173038225cc26a85390f8a43741888420873b0c44267430589ca1d7c97093f923e9070618281c114ce0c140e0815506222572182c15908d607041ce85d3060a2aec55b8abf14ae135c2044305860a0e72204cae50a710e7623581c102aa25bc4b584d50ba60e74204446b82b231440e08155066e515478d85fd08d60c1455d8ab710da21ac52b84d70a7204a41418ef90f9511ae2fe945512b62064876896f102e25b41418ae702510b5e2d088728383129c235815503820dc48fc89c502b22e5c61582d7138649942cd41c1894e11ac628815903811506510914913b1129e2358155094e15040ac82d68a83042c0ac815f067a0cdc4a6894b14322f94a1194550e963c6c67f87f50bfa04a41419510894f11ac253837123f205642ed85a524de1d3c40a910b27d9129e235815518a2056418290ec88d705540b9846b138e0cd460d8db10f8a40f45cd93e917f511ae0aa8173094e314423591ff207a1f146d882fb140111ae0b9846b0a81129e0b98373015e111c26b8531094d) (ReplayFast.packedGroup 6 0x20a41a183831d8220dc13d883a80fb038c03d83831d8220dc018833b105e0e2c071819d105a20a440c83830902239405d832d1ccd01ee0028383070e0e14108803309d201eca43807d103a1ad49cd9313020a062447284510c560f5478d8ac70dbe1a3c2fe833d0d52452c09685a10cc61fcc81e814d10b6217491486fe847702ec2c7407d87060014108807b290e2494034819d122212040c4886901760d342c7407b89d2038c002800f002e01ec03e84590b9e15ba112c0b11cb908460ce80e302b900c6071819d010600c47f693850a96003c833855d00420acc1508e1483e7087477041ef8dda2394228866d0cea007c041800f0a96419c45b419d86720e0c760801f01c6003c2ae80210a964e14159906722e9047e14d881c81c705540ab838304ba038c002852b212e0e1c2ac8385003a154c00b848101861bb40fb8369067e1144563819d0c9a19d4336811f03b609dc0efc33b010507762ac801d03e605c20edc8b90492020a018c28b006103ae07584331e5a082c7b6419d921a216446489091ed2237a0c9c5690a6d047e2a98017033a12042ac801d03ee0cfc7928f0d04c2396a071c0e3023e04fe002935b1039047e09f811e83131204471801f04f2020a09fc0e30dda001400b801d0186401c1c291dd09e24c4c0c480b128260a8208fc0e30dda001400b801d0186401c1c291dd09e24c4c0c4838708a20e1400291dd0a56003c23b801d0aa6152c05881ef0106419c745813f0dbe3f8a071c00f003a02cc00f890501c6047c37640e3800a13c41c1801d001e02cc40e85c902ae097400f855d0a56425c01082b10aa6005c0ce84810b960a5c0ef81e50482038c092827f1ce1038e48688591192240407193e6823f00142788383003a003c059881d0b92055c00f8553002e14ac84b819d004243c400b800f00fe00141c38385003a030c228862b0cea19c43f0887f11062124442811f110105c61258171010505fe0bf8a4b175e0d445cf417f82fe0d3499d417f94f20d3c53540f78686076a041c17f063e08ec10880f701060cf41a18a3c810705fc07b822503260774a4b80830996146c1958b23054a3efc59642a584763d02112c37301ee08ec17c8bf3167d03de0bf821106560c2c522812f158203da108c1dd0422020c28d822502fe0cac11d8b4d054a2d2c563833d05ee2c8a152c1dd02e628da108c2f9032608eca4b8b4d04222cca112c1dd0996020c26a8193292e2d2a0c9c225091e0c24112848f03260c2c4ce4225867205fa0c9c17f063e0c244ac817f065608ec0ee8309133e263c097830705f20bbc4c692431326262c76e89951b6a266c66788a682ff05fc1bb81dd032628dc5228225146a25cc247832d054a14843c242a599b228ca112c17f0449064e0bf8193054a07741ce8b3d23fe0d547b4903d123e020c3e28b751b62229c5b7935716cd064e0bf8377032608465a589730421064e1bb81dd025e0ab44b9848f0686064a156c17f06ee25cc24782ad06162e1a156c973091e1b048cf80c9164e0cb4734417f86fa05fc156834905f226321a4c37d069205fc17c8a3486930df40bf837703ba0d7c1db80831666223c1a4827b08262d221dbc0fd226613c4700909322e90d7e1af834303ba146c2658f69065a09ec59189c509624eaa1bec48f02aa0ab41bb817f03ba25644c7898d06aa3da41af417f86ee0ab40138973091e14b45aa8f1b02c217a41be8697212e13c408a817e86fb0cb44c743778476291c11d82ad133e0df43e2903d04760dda1cec17303b90df611d81dd1fc236c4453808316e2528c5b44377969a499c59842ad855a0c24247897304760c242478b4d03ba135c29c823b055a291c16e87c5207a4fa4217435f81060d4e34e918085ef0dcc17b433582360572156c1dd09ae49dc1568b33066a2cdc6cc8b1e855b077426b85390f8a40f48ff926f164108ee156835312b208ec1888a4486a70ab40aa848f04760c2c52242ad83ba05cc11d82ad091e24ec5a542ad83ba05cc11d86fb06e602bc1a9423b8476020c27191570d3a380407c814317e20ab4890435396de12b407b431f8672123a17bc847164108f626a937284770bdc0ee84cb0a3614d43e887870476123c11e8a3285ef0774265851b0a6a1f148749494854b07740b98b4a84f7146ca2d8cb2847b516c7a2423b88fa0dcc761422585fa29120eec27b03ba123c5a38a41065a2d1c0ee848f025e2b0459541dd968e05544cc8a41044a2e149f591491706077459d422582aa0dcc3a68b47113e228419c92db02be25cc5c08b2b06f2046473d8283063e3d92108c30b091d07765f883730e9906e66b881a19fea2e92041c08304f62de2041ca3f03422dfc0418b3922922d12041c17316fa1ae40d08b7f168a020c0aa848f065a069e3bd82a71a2d020e5a28997061206845bf899721d215a408386dd1136123c19c8b290e82020c5bd83c716e506860d0874d0342055424741a182e62df45a2812f0686247c5b98db516f6064e19685cc81ef233459740eb886607f410b8f5081d302c43e0409f9dea027c781820b1da9027e101821d1ea102760aa809f08ea1394089918d0d86154404e80e526360bc204ec0e9013e11d42728113231a0274a3480eb0c3e0a72075c509184e1bd2074c47509ca044c04f918d0a1202742a780e901d61bcc11e8ff881d7)) (q (ReplayFast.packedGroup 6 0xe1e1858cfe8307060c1c2c9c505f232920c1cca517c62ad41a686b9194a07e4a308be3066631b40f48ab50612285c089812f03050e0e244925f090d0dfe1a6945b18410df61a6827f0996146c1bb40e981d2020a1bbd45b164507ee6af837703fa07ec69f43779ac6080c69d435f852a0afc74782091bb50d5615f8dd8852b0a5470681fd1bf90a5610a82091e41070619c801f20e1059670481c11eba05940ff8e9108fe3cea0e0c1c1052a213216bc7ef0e2e1bc2001c75b0005001600282d686930014a26419b800a066a197c0050a8506fe00281be831700140c54061800a018218fc00525cd0c0e00290528253001409442f7800a16f2177c00507a10b2600286e4857b00148b542b5800a461a158c00520250ab600285b2854b00149d242a1800a40b213cc0051a810986002920e8497001492e4249800a45ea123c005242509060029124844b00148b740f5800a03d210fc005217108460029134840f001488a41ef800a416a0eec005201506f60028fea837700147f441b3800a1582011c005004504360868d4d040e087a0cec1bb037a45320c7c1b728d62a220c2c4711d9105f63258e7f160905ee27886d282c723a421f414f8b3224820a6ccf3031d008645b86ef00420b441698dd681e703cc77b8df704423c0a079c14d01e63e720a6c21d043638fa09fc13f029a0ae41e18e8e829b39146fe413f9c56080410682b91c1904b609f82b9025904fe7ac8e1f03fe3cd209eceb905723e1a096ce2b1d29047e6a38d490a31025601986f280430dfc7958ede802b008404a801510ad02ce30f8082802b0254010812d118e02cc4898015023e241ca4b82fb1055047e46e811f025e231c154816902de04f409f8bf3122e0db436e8ee5064e0b44181413f918e2374154816d02d205bc5f9836d05924bca09ec0ed11ba047c0b4816f17e60db4a28412d8042025446e80950042215c00a8095004202cc4898697105605ac0b7812f023e502c09691510d1e1a749c58906825b0dbc948411f867a0d7456389168167008404a80b310ad035ea2a8082816705cc00a4095812a01f40a1816902de2dda04ac30b061223cc413869705f2230a03ec32d004d00c60f4832f1e8500768ab8353027a007200ac07d02ae0054018830906162102018c0310066055c1a981630165006e56b8082802b008448580330062055c4158091002a1ad48e2801b11fe2b1c1ea835311ba0cf43478907269e43045ee401b89d2117c22a88fb0726240a00ac0211226055c41580910066157c2ad801b0aaa153400a86df07aa3c6c46e86a3025e0bf48f988c7227a1b04a36833d285e22bc061864f0876243c521900511f50246010885680630084018807d012a024205bc67b02e10246019836f115e215c0b68169003605ac0b78015018602ec0488e4d057a3982018c03100fa025405b811f01ae055c40b40d7806609d40b4816f0236214c06b886b22ea448434e8162823f0c24018807d016e055c13a882701c70cb47b040d7865a06ca05bc021012a01f4018886f11ee245c13a832d025e2bfc0ab8844812b008404a891711ee0d0c43740958042025446e835b115d02561a78345115501f6010890b05f20252018c031006601f40a080b382d205bc8ba403180620084485809591a20c2c184894b0d2e20e2018c03105ba00841b6407d82da05a420792a9010501ee1238e8b010500c6010803105f205bc0b488dd122e0aa41ab8a2505923b92018c03305f2242a010c33902d205bc01082c9056a3bb2010c16902de3bdc15b8f7a803b14b436f847506a61a74630841720de0cec7fc40178fd641b4072400f800a1be40b084e91ef100160078021003a005c002801f06724d4c03e854b001e001400f90670672020c0af8379080d0016002807b086e00c2002c07b000a0e0c12e8031012a20ec4768865084a243204ac07b006200148148159211501ee1858031800a00c41c1807b129a056405b891480f70014018838304ba210c03d8309122901ee01888f5001e1574010801d002e007c041833926a601ec4aa8973090223641588f2e80f700c4002838304ba210c26b88f510da4da48d04005800a01ec04a845d0dd90256071881c80f702cc071803100f621b442c886110aa21c460c886480f7038c018807b12aa253c0a688f880f702cc03d890911be4cac486407b81c600141c1807b232604b40a78083012a23b41978ff0812b00c449d830b11e901ee04a8569016643a446f88eb0326435c3e2862b00f6035a059c0e3001e008400e8017003e0ce49a9807d827e007c0078559003a152c059811f00fa18a208fc01f001e152c0ed81dd023e05f20a7c03112a223c44a48f4712a505360a7848081c71b7c002852b08ee0e1c28c80e30706003c010801d002e05348c9817b01064d4c15080050a560e1c23b8139005219820a6c14d012a06743228184833b00c4499894311ea21b42658d99090106160a6809501c61b7c0078021003a005c0ce885910d20a440c987d10f0e0c04427946d090206243158c2122c206120cec14d02e602520c4c33d0e1e1b0419f4095806202544a6414d806212141ea40e380620e3203ec005070e0e140f7403181c606740ae8821006101ee05a89fa806301ec071803100fa20cc096c627044901f6071807b033a20b440c883f000a04b4a49807c825b) (q (ReplayFast.packedGroup 6 0x70c1a183730066060c14481df1e4623a408986b905ea13c48658d67215a077c79188e902261ae417a8145028604e491282df00410a4e35c8cd7220248d48fb8b1483870c2c0e1424185861ddc45241538182054c13984a50ee21c8c21c4021804238541f084930a3234f41678d2e838700cc5f28087025e515a0dac4cb0629021e17c8087048206d40b98bfa836b0be412081c3010e0a4c00a832b292e2b1c2098bf5067a06d44e242418482070c149837304ab3efc12a4241810e05cc0ef81c30dbe04e40a2852d05262eb41be8c6908ea44cc26284330dde04320e1c1df010e0cac143824f0616021c14982f906562ff463b84f1292e31ac265851b060e2bdc9198c7503862eba043c033010e0c2c6374087810e00cc14982f917ee044c1b9801509e20e5484e9233048211cc27b439585f200cc5fb829306e60952043c033028a050c14981df05f22fdc0898373061631bc7df84f12202335c865812b010e355c737427784ee26ba1c8d48d0bb226d2149c033072a0a4c19583c10612077c047828906ea1e14114910713b63f844e9801d07210f0619e83fb158e0d340b98bac85270a4c1e083fb86a20c2480043c187820a4c195830903be276c11485a906e90f06019839586122752149c35706120a4a1c8c17313b10d5e00a83318dbe2d5431e86f10cd61b3a16dc6f10b0205146bd42b589e2050c09542a986ba04bc0f482db24cd051e0ef801509c6121434e9157056a0b5c56881470d660af408642a19b4e374c0678e1284c3153c1fd8260834f38846f382c71c8505de1c490c719f1023e4b6808f143e05dc4e281a713ca007c0af89d713620cf419882a91911069e2998177811e287c4b989e513ae05dc50e81a7030626c45aa812f0dbe20f41838985248627cc76e8a090c92191c10f91510de61bc425581df027205848a082d4834f023c50f8b550d821b7c41e803307aa0e442748f1b0d2a17a408a81b282ef023c50f897306162792047c9d706ae27944b683510df620f48a49369138a1e043e2808f034e1ae423e8fe1030600cc35d832d1ec21dec14682a7056e2b3c4c28ef725324c940bb82a086af0ce44eb801f066226c424d9306854b02c41c38eee834f287415289e502e6069a047c6fb00fa284404786fb034e060c03e89e5107a0cbc152c30b1439023e37d807d12da11d437d807d002a275c874936906ba14743e2891f13fe229c50489f30a56114c1fc83b109c22b3485885c1072a401c21383e9011e014c152407d82aa01f4656815703062a1461e90e90a3614749b48c9f191a1f14a5188a71901061635986b7044a06ec37b40518996146c028407d82ae01f40c2830b157506160ab807d030a0c2c682418582ae06141a88157030608a41ba828703be009a0c2c07d030606141998357065a31ca1abc173065a29d2199cc8d24e632aa0c2c32b0666017203ec18309e2005403e818519ae044c88086950d36001412a84b306ae0cce199833118790956880811319ae13c40ef86ef028a050c0958d57219609521abcd7f1b061bd41e081bc830b271417c949706ad01f60c1949700fa06142908357995a0d5c64f452180fa14cc0c2c01509e2335c08991010d36001437a81df028a050c0958d57030a2c6412a407d8306148403e8cd70a670be44e2407d83061484377853300fa31d2299c183292e15a42998a9d21d23152299c6ef0d1e060c29094970ad214cc6338a750996125c6259251138a490c1838af48a67060c03e8521a92e15a46568c3d21d22a1227bc36f1e450d5e61e89c506ae3da454241f983f24a1216bc1f905ad020ea2c808286930d2404144ed8b16020a02ec05d0105137681380828983130404144d789ba020a00fc01f0105021e0fc80868317062c04144cf982a020a262c1f91c8d0c0e1818082897b07e47a043c98792020a094c129010512ee0fc906889674b0404144b183f23a6a253c1f91d11126e0fc8e7a892707e470b448f83f2371a244c1f90e8506060fc8180890f07e46db448583f238021e5c1f9079512060fc905e88ff07e4980447783f2429a238c1f9232911be0fc93c888d748ac041446983f248b2231c1f924c5115e0fc8892888f07e438b444383f24a7a21fc1f9276910de32a808287cb0f94041443383f25062217c1f925ed10960fc87ee884307e49ca441983f24be220bc8990105103e0fc9044881307e497f440783f24bc21fbc1f925410fc60fc91d487c307e482443d183f2411a0ddc1bb01050f1e30a80828787184c04142438486020a11cc239010505de0bb8082877707e4833422d845a020a11bc237010508fe11f8082846708cc04140b18162020a056c0ad010508be11780828447088c04141ed83da020a054c0a901050a760fc829c876f183c0414297852e020a126c24d01050e763128082871b186c0414245848a020a1c3c62701050cbe8f984df0066455c34e8ec11ca60e1404a86f9008e1b8c20e91e1065e3fe20cdc19b01050e160198daf0d424dda19dc0330d3a3b046d78d6c834f05640c1c1830672007c0418c6d0662009a0c1c1a71a021b7c0c18083067632944a38385070e33fc35a86950d36066c18490bf1fce285a1c3c30b19490e160d38d010dbe060c041833b0de5069e0d38a17061232920d3c385194a0e1c6528c6d065a1ae46368ab50df6069a0c1cca50306) (ReplayFast.packedGroup 6 0x9c17081af00320b7a170c29b0382050400582dfa0a245f208fcd5f0406353a055c50b0a0e34746bb811f04063572036c0ab004500ae1e287f1005601b2031c4b9096a11ec0314085810a0b7c105821d1d9d0b7e7a682031df90b6e71b82091e990b262f68ebf0af20b52162c033055502de05b82448587239c29e42bd841638fa0d1c1a3003d0ad61f08447214606a2153c2a71d310ab625d800909850aae22386f4855319f433b820e854f03ac940866085431a7c899425189e20bdca0485470aae09220fec1fb250207f20b0c3f5069a03040b0815119d2129490e41bf87fa11d427090191fe61af40df82ad1ab5042e085825084c3151c1304293816213b2144c87900f503a60ef80e884ab182c12a4279802a0892046c16b011905d60208174848b4aa4122427782de1a240d9418b815a062a12ac69d05dd06e606086330371094e7fd83d2849b13a401980950df22b4437082bc816b02d48978157049a0c244b1424f86162a4a126c0b5225e055c02c8309049a0cec185896e849b02d40ab8059225e0c244b28033285a44147db845d12ce257c129895a84930af411286f4816b0c2405a40fb989a032c62140b581f60934897815700b200cc2978255049e117433387a1285a09dc50086a7139e1fdc05a80bb049109de06593cd1425095602c852f050252644dd424f86a2055c02c827704aa093c500425582ae14bc0658a0b04aa0eb41a5427781f60d44126912f02ae1bec1b98059006613a4919833b137a50b44e0838b05d509560ab89d881f703ec264853d08ba0b74897815706e6016412a833b04bd095624c810b06a20bfc12a84cd111a1ff4502425593d61ff44f640fb81f61ed48a4810b225e055c02c825104aa199c19d82ff00b227341d689f9140a09ce1948bea84ab1bec17f830102ae1502128c25109fa13ec1b142518a4a1ac425480fa849b09341848157225e020402c80330a5e0c1c4be897b0196261c19d8981285a3e4c6e2832d204509361848157225e02044ab89630d560b846e4867508ba373c4b3863312b5083e107824c849f0c5c4fc8b51139d092622e81570cce016401991f30a7a12bc225851307ca3afc37a868f0bfa09245e88317135109269458bc717be02945ad41fd9abe09240fe820b1ad509266b182011af106861b2863303421c0a120c1db085e4aa2115d0152412256a031c063004508a61f0840f0899081e1508dc8807300e404b81a9040e144c1f241e983d22fb2103c45d0072025c9e39253007107a652c80cb04a100e622e946f0a7a04fc2578643007104fe927844e811b023402d8022825b1bbc09f84430012123c1fb83d1035204b20e9ce9705723cda09fc1d30bfa123c1fb858107a204fa0e9c443001208ac24783f7081208640e7ce210572379a0e1ce0b040238fa0dacc3f187605cc535417d8d7205ea0b3c43b0be50226044817c82c340f43e2874b0f564b9424c91b4828f532c066812a8273194c5ea402182fe063c0db834100422962062c3b903b9021e295949a8007000c3a840519f623bec1628f828043008419580870686051c18583070a36132c5918309027200540ef80d900a226cc4ba843f0c7a4882028c0870042077c0a3851b06560d0c2658b23061604e4028837304aa03120a3c087061204e4028802106e60c2c0ef80d9028e26b412a8bde828f05844d98147003905860ef852d04aa44cc26283cb02a71bbc0a2810c8273021c1b9836f004204bc1a1832b03be04e412784a104ea44dc97d82c28273077c043837306de00841a1832b061204e406c8153097a0dd20a9c1df025e0cac3c0880b0eea13d428d832717c20a9c07e84c528a10366097834301b21b2209cc12f068626d41c880d98f02036440540518042021c17c8139138a01440ef812f068653643c0822910161dd40e78b9c80a300841b98369158e05cc028413986e6021c1a1813906d200540ef8eeb0dbe51cc20c82c904920b6a09cc2f9010e008409c832b03be054c61281b51739054e87482290a361b245ca4139828e054a028c0870612054c296802106860be419589c70dbe077c09c8051184504e60ef9133098a1bbc0a28139021a0f8422241538042021c1a182f906e60cac1b6830902a60c2c874877b138e146c15c8c2301fa3ac20a9c2f9061630c2010c1df0066074c0c18289061200840e18087025e0d0c19589af03d2090450d8b550c560584503816702a5058636f8b5503be07a400a832b0c8e192410f86f1040e1de419182a707be05840d9420796aa18ac3b7870683a70c240ef81c30042021c019832b03a626bc1038db50552286a103c9af03d204bc1a18373140e059c103815384e61db43b89137216e136427f8152840f26bc31586331dd6286a0e9c03304ed00861b9802106d2077c17c80330042070c043832b158e30ac1548b96804300840e1829302261ae4278837306de081c179805503a62c548a541d38526044c35c82f303a63f9a103c1c300420dcc1b7852d05261ae4278801511d20b9481982b500ea01e40ee82071ffe0acc0118551077a0ffc28c4207802a00841b9836f0a5a070c14986b909e223a481982e5056a01d40ee811300f20aac8a5852d0b8a4a3413c8207281e0ef215ac6b9056a414486842b5852613c421683d722950a4e08982b48043044c0e186b905ea3c8c14981df010e))))) (q (q (q (ReplayFast.packedGroup 6 0x74a08fc01901d2027c08f80190dd21b84373411f823e04ee00c86f4823f047c00c8154823f03a420d813b0032142c711811e82770064074841b030e1bcc8289175027605d46af41d39d3203a20a2c6df0289073e00c930483930064a8784168387006458940278032009a07ac0f5272d068e00c8f1a833f00640bc8081052e07541f881a902e106560ab808e83030efc19241538612023a0a1c0191f3904f609e861101560f0c2f7860b026e34748378153028505d600c8d4f040635fa0a1c0190285054e25a85e902ea018c7874145826e0b0a0a1d0cb03f504f694083c30bde04b600c8eff1f32080c7a740eb803203aa08ec0191ffe0b02086c0190df103ce00c86f681c3144415a40a5803203ca04dc019013d01360268f510442382a026c209057900ae27292d3056100660a180e10032077c0868145009a3d4c721802b03fe3dc2026c0190dde0f440e7813d041a074a015c469028a4e9c04d8ebd1ba2390c15c811d1f16070c0e48f1f009a0294015410d83be00640a98c5a81c3077c0a1810d05a637b40708e9f03fe08046d6812c821b038408682d31d720514106812c821b37b423493a72502101c096819f03921a3c04d82d3030206546d58e8d0d8e068a070c01905a60b4415d8e971daa122479b409b828a026c0708df705a20b3c15b8e431bce1fac71040e183be038400c80a1021a1bbc0a18c5a832b3f2c1698eb6813708d404d40e1846a028404dc03b03be038404d41819f760b4c759412d85a6379a04dc019025a3db40ca8e18803300640ef402184823f247e3865b1ed50066118833905ae06042f181430dd610641f081a9013600841e5851916820062010cbdb1162346200cc1a90032013c2ab82b30dd610644588021053d059e20a8166848344647b686590cbe3dba019c033039a2d84120415982b20b142128159849205648658033054d092627480150066093434a869b2812092210cc09f003d08562ba821e81bf037c16d8221041638120e1d3bd0842002c7ff41bd9b923e8c1e28fa6834f1a6435081b2834715940d1412d84ea2bac0d38275043208540ff8f9d1ea204b47e781c3008a235c0de41c3843208547ce8275025a3f3c0ff8f51077615246ac82bb1f0d069e0e18e3f042e38bc0968e43034e0eec2a48d59057638820d3c04511ae069a14dc9a513960d6c4f441a3878a16240d185ae852b04cc200844484db1a8434c809d0365095625983872419090627480330aea003c34a819a83d30cf438a833e836f05fc0c78341036e07a2117c5e9042106e61b281b8845b3c6c2f4821e843b077c267404ba0de4234025421b990e02f453e41fd866e322a0faceff043638ea0e6c6b909d21b52015c3ab1ba23eec0158fca838335fc6a7821d1b2506fe06e87350f9636c20decf87058e3ae20d7c26d1951068e3ed878b014a1fc2081c10300663c6a081c3d5002a1ad42748033117a040c5aa8695022a066a081c4e90d6a22f41ea801502062d5434a8471022a06f20b2c7ab0871057e058842a820713a400a840c8113044c0df939880e709548ed406380c601cc9d381de80e701cc03184752446143c2594073a74e018a036c0a90045018e031806d00e6059401d8089088603840af81031a1e0b4c68f4165895612d41f6807300c6144425c81490112120424385cf201e0ce4389825e82bf34cc1698d908207086469682d31add0226031851100e6077c0a4407382d2143c23c8475096a12ac02288fd07da41e42bb85cf07761a8c0a183030ded01b623a847b00da0114081812500da011425a84ab07da075c83c406d896a12ac03683ed07d219f423481d7003e0a8a036c0630a2208d40a44063896a12ac0318877046e2b2c1f6406380da018c0af801e80c74a0402081690a1e143423c84b5095601cc1f683e920f215dc12581cd08c608b42fd913b0152018a039c06d0956355c0af8169008211ec25b80a9004601c403991430111057e783814503f901b60b4847b0956057c0b28041277e118c2bb807300d905960af81690a1a11e425a84ab08560384203803b07da1844125415f82d2144428680b10856077c11783c70472105c0228511082e11e423a847b096a12ac260810304963f920aac01f084a4c12055c0ab084a007a055c0ab06720554122815f003e0fdc0d181af052a05941aa801f035e05540af80ab067209141fb81a3042a0d7a0d7c16506723d0a0b2c3390156007c0b28dff02ca0ce40aa80ab048a057c00f83f703460d7c70741a387a2007a0b2c339003e055410481ff1ec9057e00f815501560ce412080ab02aa0ce400f8e09048a11fc9118165111a029416682d31bb9055619c81a30156009c1bc8155003e057c0e085eb0bd206bc379829b07c60fdc1e881c905da382c71a929b063a07d44ed8da1023a379214dd305003d07d618e93e2838302ac0e0801e835f007c05581ae834702ac00f81a30de61b8c0e0d305003e15f40e0829b05a9068e01381f50382068a0fac01f06f202ac01381f507a24c120fac57908de46ac104930507ee072417681f52536029424f8aa083eb3a4c15c8f30835f0704982411f9a9e354428c40aba50202ac19c853a81570ce405581f5003e1ba40fe811f1592010474c411fa50234e2055c6e90672007c09b81af094e4a0416480ab0a32047c6bf41af803e050419c829b0382) (ReplayFast.packedGroup 6 0x132027c4230c1a4e9c02781ce814b18749d3814502e2083c10480a4828b4e9c2f1809e80c711d4031906081c7144c09d40d9843e07ea060c079003902e61a680c10c6218640a880b919d21294280921c818b06e428180c10372056c5a184ff0e96128c0b24031803e2ef200ec01f018a29b40a280e3003a035c77584190062293a00ec0c5003a2a42062c01d018a051406c80fb82ae054a06cc01d018a038c145808f0592045466540c581c605640a280fb058e035c06c8173018a038a0acc0fb058e038c1ab8173189903ee071810300b214bc07d801f028a038ca378213017a0d9c3a5876f0686016436f8eeb07ca18ac1a387071781038e0718c4f028a0cb40718159028a313c7628bc8818b0d5c5e3401d828a0a0412780c5003a0c0415e8a92850300741278a5e84c31a3c1ea424f849e0be40a2424f803a2e4400e80c5049e26ec0ab82c7028a0d3448f8213045a0c2c607424f828a007412782c71fb21f1481e82ff17220d34936424f828a0c5c0628103028a007417f8c0e82b3038c54a40c581c6051400e82f918210076071801d028a056406282c7058a27dca4b8cc319e609ea0acc145003a038c1858ccc818b038c00e8157051627da00ec01f049e0cd4127801d02b20312127c10302ae0514127873b12c5093e0818157028a40bc0a283170206055c2978657028a0a044d389cd2042087405d87f882b304540ac8a9301762f1a062c2c712c605cc16794c6803b1b041638657003a05140628115049d031616381730a5a045449382d1198211d427280fd226609b414c94d51eea0984062839e85a305141638bc7069a09ea00ec96302e61b7c4fa82cf003a084c4f784cb29f10b3e11689f4832b007c1b540e3859e0a2c0ca80e305a20054128896285a305141488a90859f0a2c07181450522051400a8195029a0b1c16789cd011e4cac03989ee859f005437d8195054f094403e42118bfa03ca071c19501c6525c071821102ae0b1c153849d188d0a9e0ca86fb002a094403e814502ae0b1c99590d70c5e2e82108c0e302ae0b1c53682a7151a3f8410887c5152243744528a4e854f525c0ca4211832a005412840e381c60a2c4b140e381c60842145c3090289038e0718144801f00540074211828a0c244e64195828a05645498c4d032a24ec163419582b20514626832d152602d47f88cca82b30c2c0a2414d816a06520a2c01f14f605141638c33029a3214874851d015e31e20a6c01f1762007c6198a7b028a0b1c933903d0f8a3f8463e82a71c36320a0a2c01f0422040c642814518f20534109815713ba29ec0838bb1017a49c4319945c829b007c0a68c8502ae277453d810711f630cc09786dd15860d743a38749226e447c1458211065e31f426882cf0d622ffc0ac8a3b00662be2167c01f14f630cc0ab89dd029a4ecc642428b803e0534642814518f2055c4ee8a7b020e149c333845d0f42320c29e8c7d0d4e12bc1bd87948423007c0ab838f13b9053600f815713ba040c1c74145803e053422a8a7b02ae277402c8c81238a320c0a28c850d4e166c5d8414587f2115498991f3028a12bc1d2414d803e29ec02c8c8111f6084c0a68c85059e0a2c0d185fd0c461844108919d175618ac56a42cf803e053410e8c84829b007c53d80591902084c00f86fb029a10d2164c173058d09fe28d834f099609fc1bb41a181820682163cc49178a007c547812f289231fa036c0ad00d90b1600f83348587007c8654213842632e40ab82c484272a2c16382c9197a311410982c28593007c63d8c45061227b4995830b196e525c65d42c782e632ea162c9ed003e0c2463d42c3996214748748cbd003e247463d852f0662119c19681868427007c6228c7b043a0af422b8031178507ce1df84050716084c0f942c1803e2bf4514889512f1057600f815c82ef1a3c0bb42bd803e2fca090c121029108b65aa86df034607ec2bc8695002a091a08ac0150dbe07ec5aa84f1022a08b2008c0150022002494c81ee83bf14540a441c3844a07ea0e0c01f06d1050e1fa8ed2823f2fa455d80c119e101160e18143023e01140ef411f823e505a0a1c143023e3db2052c3e1014a070483f87ec814f38fc73c80cf1b99006600c80a6816f006405b41c18032070206fc01901bd095600c8254845b006411642a980320aa2155c0190555021600c808484a30064128401b8032006a15dc019082d017600c805c8573006425942b7803212c20c2c01903090ad600c846a802f006400b400f8032003a018c01900610a9e00c835281df006407740838032020a08cc01902310a7e00c86e6851300641a4419b8032066a13ac01909b9093600c84d680c300640304245803245b2120c0190cc108d600c8e528463006419041db8032076a110c0191341086600c9410841f006410742178032511a109c0192859083600c885084130064688420380320a22100c01916c107fe00c824483df00640f741fb80321bca0f9c0191f25077e00c8ef682e300640b8407b803201ea0a4c0190291074e00c8f94830f00647cc414380323d92055c0191f2101161098142803f006400f849b0032011404f80ab0431011600c801f09620104022942107a205d600c8ace82ab2fec0b98a5a823f085c0f9404d8032013475240e99e9e082471d409f8032055408f80e9013e187486541558032)) (q (ReplayFast.packedGroup 6 0x488c0b4804505121384031804f0042004c3af81e50322097a03cc15304b1018e022869d030a1b4a027c0450472013c36b810c809f011411b823904310086831804902d201140278021046e300c0f7402180260124031922320c6160c0278079092a1a6418284e102d201140958c03097e043c011802100da076a010c045205607b436f8279049607942cc867f004201f203cc4950d3205a402281bb060a0f0c12586e90472138403c81691ae6079409090ac80f3125434c8169008a06ec27083050786092c37480b3047245dc09581e51dae16640ca836300fa3eac32e8fae809f03f491140138026013c911906300f20c12027c013024a004c01e929d00e200540f7804f248e316a027c045002600f494e801522662b3434c804f0a9e066a027c01322661a6401e929d002a011403881ef0246062c13682ae802700f400990770afe013c026c549053d004e009857f09160fcc0264013810a013c079809f20b2004c5ae409f82820214027809f01e61b8414f409f810a1b5c10c401380260472042d33107ba0134498404f9e2a488c026d1f302b901160268045009e04ec37181f901d5013e1558045809e0134022404f84820136042804f0586009c026867b01d1026e20e94de810b111c09d82ad0276013c161867b03ea061a027c5e3053a026c027809f010a037c0e981d505260074831817e813f013c14e809b025a04f423b81d50526372400e90631f820f147db404f853a026c04f81d703aa013c940801d013e074c9d3817f82fe009a04dc3770135082e20f90768137026c08641d39e963ef410581d281bf037c43b808481eb0c5c669404f809e03d2149c877274e0faa07ac29d03aa075c1f540e788b20072054c0fd02920a4c054806d00f203d4073812a85ab136c2b6848283d307a407b4251802a09440ae42ab8556013204dc48f0556026a120d281055a090213ec4ef0039063e10f880505b5028e16a830105d6028c170417f9b72082c37e8fb481ef03dc0c7817e81ef09f407b817e82cf0c6400e40938126059a1bbc67b0585013e02782c286e70fb400e436f842e03ca1b6c46100390daea49801c851f0a4414742d7848e1142158c10305ad048608881dd056204821a6c4f1069a131a117c0b1070e083a114d0d3003905e60769469003902961d8801c81033f4c00e403f89ce007201dd1b3003900e60d183d50af243ec11791aa805300a401ad12f003900a61df8035007200a422e8157010205e411483c8806b00e4014803500f605c40528297007d00e601c845d23e600a401a817108ba016401d923b00860ec427c403b88ba14f425791c5290e0074014803500f651bc02c852f007619cc0718448803f007c98d428f803e0a3a0f4c01f03d1086e00f821a83fb007c0fe41af803e06ba1b4c01f149106d600f81b48667007c199418f803e063a0c4c01f031105fe00f817e83cf007c0f34363803e0e02133c01f04cd096e00f825a84c7007c1314259803e096212fc01f04bd06c600f81b0835b007c0d64205803e08121afc01f15790d7600f8c58867f007c19f435b803e4c921aac01f11610d4e00f88a8869f007c444434d803e49621a5c01f121d0d2600f8912853b007c14e42a3803e0a8a1a3c01f18190d0e00f8c908683007c57d433b803e321a19cc01f14f90cde00f8c8e866b007c6004331803e3232195c01f19150ca600f88fe864f007c64c4323803e324a190c01f192d0c5600f8bb48607007c4f04301803e2bf217bc01f186d0bd600f8a7e85e7007c64a42ef803e3272176c01f19410bae00f8a2885cb007c58242e1803e2c1a16fc01f13bd0b6e00f89e685af007c4f442d5803e25e2168c01f187d0b3e00f8aec8593007c5f742c7803e30d215bc01f13950a6e00f8c3a8517007c1b74281803e2e7a127c01f1765090e00f8bba8447007c4d2421f803e2a1a109c01f1505082600f8a84840f007c52e41ff803e2a020e7c01f14d506f600f8a4c8373007c54441b7803e25820d4c01f195d067e00f8c0a82cb007c655415b803e329a0acc01f193d054600f8bbe828b007c656413f803e32a2070c01f1881010600f8c3c807f055c040402980b200fc8979063005200d422e912f003a4714a3780590a5e055c0cf803a807f00a401a845d0d0900a622e91c500b214a4897802901c21434289803f03b2075c103804115920f9201fc5770bae00fc2c8844e81c31174927844a80530384929852900b200d42bb80e10c7e190c3398169036611e432081db028200a4345817481c3038404b803508ba06a4111868081c304fc897857708ba471401a81db03ae175c742851501c104fe22e803510ee1a02070c945029100d600f803528de0dba01ac45d006a19aca49813f0ae214f425784eb23de0514029808123d216d40ec80e0828b007c22e853d09d64714a49801d28de05140348151053602d4800415188ba3ea20a2c01f00b214bc0db8dc281c3316c13b8b76806b14bc02c845d28de00d4869801d23e651e48e2803b803e0dbc0db81bc806b00ec22e805923e6038401a90c9014a090a070c38d2926029201dc0b301c200ec0a240e182a219bc07081fe82a3117409f86831efe073a0a2c2b70165038621280b2806b11748f980592192029411f815708ba47cc02c90c9006a0202052c05902ae0fc2027c0a5026e013c052850b01c2) (q (ReplayFast.packedGroup 6 0x12009c1750026007200bc2470891002e01e817e800b0534002815700b900160a68017000a063403b4005829a005c03b86b9000a015402b943b0e26007a002c14d002e01dc00a80050016049401b81dd00fe028435c811309e201940428045057601d40378147044101d604281bf060e2bc2037c291051a090400c8a27123e2bcc0ac8ec88017049400280770d7200542788221019a2ddc828800b03dd001603b801500ca021403780c100ea229c0ee87d10e6e001406e80e9016202ba074c0e90109037600a8065050e037405080ae81d329bc93e8ba2815f01d403780e8815303f40a44005810a229c3e887370f921e5c0579483002a13c4042852f015229c41288005003205241489190815f134c24b838b0d1e0f342d0817c80ef005403b80af008a44cc07e825d09ca421c34c801301620aec0f7903700de0c145bb407780ca02147f087d10e6e01dc53b927d175901de00a8fe10fa21cdc0328085225a05dc0b993d100e2030403b81ef144e02841174017829a005c0bd808505f205520bdc08502f63f843e88787034203b48918a7706fe2eb20d0c1a102f605dc8bb827d05a648c20d0c17b02ee044c24b827d025505de02281b5038a06440d081770391071662b817314dd06d607681b52246315a0dac045016207120bdc0af013b03f42728c09013a00540f240af98d205cc5384017829a02bc00b818d022608e4617800581da1ae4089852f002a0214128811500320a440028ba718d500162978251003236c43e587f509e248c4401868f02f6168407d8005042219a20c6c52f010a0be4a4b8251057a2fd400c836304f5005e6d887cb0fea021417c8a5b010a14bc08982390d7230bc076825114e2200c00c827b0d1e0a4419e817b05e216842b58016815f053404282f9015e296c0898239185e05040768a71038a29ba057c14d015e0214297949704a200640c6811304721ae40da835d04f622320dac191002e0d6a0c6c52f04a20064a4b808505f20d8c13d8bf4815f04540a64085839e06341638085015d063629781b5039e07445db82f7045a06320e8c52f036a073c3158b55031b03842568280829b05340e88019031a09444ec418d86160ada0a6c1d100320adc297814d00b2257c4ed89cf020606320e8c15d056e07444ed81f3139e074c4e8948f12bd07ce15b81d113b6209c12189d900e6274c8e2895f291e274407381f30716147c17c89b7006625dc81185a711de0b643d942438a5e032c4af41d18a5e040c04281d084830a4400c835701ed08e62789176846f14440a4422f851a037210ec2510031071640191bd0d1e0e240e2420b816200b20fcc357003101760fc805d18de082c08a89d481af035c00c41f983f2082c4ea41f994e631c414d929700ba31bc278949703f23194148948f18ba14ac17c8bf702261ae41ad88e9098e029410e90d517510876022829b0f021ec4139837518a60b3416580b103220fe451c838280bb1b1402e853e84170c2414d4209803a4ca40b4401f803e0d32025c137009507ce23e81f283f3005415341f58dc60a5202ec04500b906260c480f683cb011414441db8086082a0ebc045045d00ce022803283ab011412a41d3808a0a92039c073065d071602282b4837716fc1a141a1808a10da00dc0450035035e02280d681070114041419b808a0f0a0c8c045070d02ce02280b2830f01141ce407f877e01fa0c2c3bf0741060e1df83a682ff0efc1d1401d87de00720bac3e7003905a61f4801c82cb0e6c00e416188a600720acc45b0039054e1ed801c828b0f7400e413d879e007209dc5bb003904b61cc801c82530e5c00e411d8b8e0072082c5b7003903ee2e1801c812b0f6400e407180e2007203bc0770039023e270801c80fb0ed400e407987660072020c0450335006607d834b023a011400c807d0dbe055c0c182b901d60ccc315822d0251006600c807902b9006608e808f020e04b407d834b020a1f1409d80950db2145c020835f025e4d3c3a39137027a0cbc0ac80190662148c190949305ce007200cc04501620e1c00c900305760c94086413d823a023c04a835f01f601049a7874f102a1b640a291cf02c9025608e80fb011e04143e2813b0a5e1ec40a2809502ca1a9c1218369008a0a940d08320812b0d2c022832f012a0ae40ac868f17ba0cc2082c145011e041c81e8104825b03ec08e873d207a04b40a2807d011e041c082412da23e1f2407d80450dbe04b40ab8183057236c4198412d825a447c3e4808f01f6011409d852f043a0da209dcfd9030504b639e903d025a023c08a807c825b03ec08e8041269e0cf4563835e820b49c41214079820601e207dc0fb03f61b7c082411f8a5e057207dc0fb020b01f40a940fb823a04140b980fa820b041407dc0fb030504160828015008a087408e811f16aa1a5434d862b048e04a6297846d01922edc73a80bb17ad047e022868f19fa07149628803034603b41ce827702e9041600a8045043a1b7c08e869d01060a2407585950b2e19241858ce517d233c408f83f5020a05840c14105a03a041490a4123808a0ae208eca7504120cb401340eb808a04a40d140e9824a07ba019c0150065037e232801c818b01141f2409f8c660312042c0450439018e22f801c809f38d47148e6c804300842c19063244605a4022875f0b760a22010d0630b06) (ReplayFast.packedGroup 6 0x5cc5e8935117d9014e10f815b003607f49a881ae8013195c00440518cae0342017c657005d013e32b846c806b195c44b4019806a0062026c2490031012e0448018808702d400c403d8cae3b2a01bc0c5003100b632b8ed08057526400c40258cae193a00fc6570c99004602991972111003605f80bb05e900262c6891a800f46ac36f83548007000c00381a30515001e001800d0002039c06480df0a52051404a8021000e002406982a305160d4c36f80370e19000e006800101ce032406f852902a6051404a8003000e0024027833f227a03da004c3a902820214025400788ea0ea400840038032068c07b8651008500060068001004202540a2815d226603f48bb8003015204c40e0833f0f865142001c015003e30ba000c00100ea00840a08c5a8003000c006813d004205c4000802502c241dc01e80070012030c22885f500dd00960018075004a14240794025800200942368411000601d4010807b02e2091428c85f700dd00060108003041e00b40068153028a02542a280550cae05640288675052e013406480dd0056029c0088001033242540cb805f05d23d5202ac00d0252151c010800302e211b42958055042e08dc83a40558042000c10782a302e200340a9814500aa025c09340558a920034094846d0042000c10782a301ca0152037c021000605c40379077001207da037c07500dd01ee28780f280eb01d401080030afe076c0b88025001a04f42fa81ed003611b483b9091228d01d601080030afe076c0b8857f03ee002400d907680b7006c36b4055800a05840a9813d028a02540b885f908a2194c0049077101201d41a987090022412c0434051804200942bf8d86809b195c33a8f011f8e372c3018fc8800301346fc8e411baa09bc000404d88823ddc78e4025801a05641b68657000600b40a981450042076c83b820f000e00240128675052e031c028802b23621d643df892f009a159c2d685871f9901362b185ad022e16140cc8f1c8057393c6d980cf1bed000e006841d028a025400183a901364f3c00380090186085c0ae818922ee070402740038056000c11f8055001a04f40a2857b0162145428b8189009e08d4145801505ad00ae001800d00aa05641518165028a054c01081e3047e016c0b581dd0161000e006816500aa056400c852b083a15ec0168153027a051404a802100f608cc015843d009a000c046813101f21114042c6e92221000e0f0828f1e5a3dac6de8ee11e223dbc0018cbe805708cc23a80190a5604dc0a0880122221ba400a8445012600ac0f0828f1e5a36f472f8f111ede022c3b2402b88ea00ac0ae407b801a0514010827501a5015620e80b308d9013695e88db0cda01ea021cfab1f5e19647d6403d8a2a4a540ed8148805702a4899802b215a131c34381b2805b0084006814502a60672006c00d015e008401680430a8e0e34101402d801a01340578021041e02dc2bd83b7005a00f46a980d2801b0134057867b0cea0214006857f0302122c021802d042e0fcc003800900a9021601080e101c605c2006c00d010902c6054815c809b02bc00680210162107412682a90cea0134084851706a9042605881490302043206ec1c7145a34aa026c0210162101432b80dd0292011c0c0815d015201340c140dd82e2145c09981e903ee3eb477d8e351f56177445940af801a02ba008cd211a1a033c694400d804200442bd841d008600b40c280070012003401e8047280e030c05b802f01ba03a60f2864901d5037610b81890516013a028ce3d1cee033c6e54011802206042bf8043029204c410b8237004205c4294882503d20d54028405581860152028c18120a25142021c043041500460ab802101ba03840b880110a5217e40fb80e90bee058c02840e982da194c09c81f70382151c18f40e382fe0614004932081c3010c058817e81bb006c06e405181ee0a2c02840dd8042137c8888047005a152407c82b31b0d03362bf80c1803600b200ec13b0039008600d8020815f006c06840a1802a010203fc0df003101d6013804f0636398c71080cf1b7d018e00d8192809305bc0b680050462012418e831b1e6d01260b7816d000a1414118401b8036064402280b101c610a200dc01b0092018c0ae404980fe01bc02280b10322060410c401b80de006c2c0807f009201d413e84e5030501d600a80450162006c03f875f015e012403a8217024204aa03ac01b00fe1d7c0378581091a01d200dc04501620754037801b0302075c050857f091a025403a40a1808a02c40c8821900de06041b682a2810b44cc0ae407f808a0644071815e80ef01e409d837280eb048c00a86e30dc20854351406f8322043200dc04500360aea036c0a5297d017601f80a5041100a6014801880b3195c151405785220a0c18a405583d20d540274037852e246c0a790a0803f0444087806c803b01e400e4005806e001400f830d059d007e00282c5003e001402a83090591007e019801e80ab015400f835705f2073c16e800501c20d8c02b853100b9015e17c8055000a01640148035058e0bdc05e825280ab0be40e7800500aa017417c82dd003e14c415e80e080ab006400282dd003e040c1b182ff01c210d417b805501ce471202ac00505fe0b7400f810306c603847ed873d032a042489382cb075d007e00f80378612001200fc2d10622)))) (q (q (ReplayFast.packedGroup 6 0xc4417640098012022404280b100e602cc014809500fe3f6406287cb0fea00aa014c009011202140588035010e023406180670051021e0048035018a022404280b10116027a01ac0090126040c0d180eb010e027c29e803f006a0512014c00901120214062805500510236004803305f6026a02ac05501760d942c740878012022404280b10126040c01c809f067a02340738069010e042c014408d8012024c01c80eb0e160f54347833d0dbe02240428073016602c4083813d017a207c90a87b109e607c2045c6a7026600a2039c00901120214049808b00e604aa045c15d011300240ab80890166525c09c40898012055c04a8fe10f961fd4058807f018a00ae014800901260154015407f801202547f087c521aa00a2035c12f06b2043a031c18f0061011e023814880c301a4086400b8036000c00540438036010a01ac5710bd2163403080d900690176073805c8033018c00c80fb020a070a031c3731d0601e434d8695014100ee01f80e70075015e04781a72211010e0278003014a059a01dc0a5002500ae0d180eb0bfa18ac044400985f20c240048043005601ac068805700fe1b040d18005233a17f401d862b24ce1d140444057800a1b740978109007500ae0ab80af00ae02dc04e8351022e02cc046802b035643542e887b10fe6019418582cd0596037405f83830b420f142788389014a0dca02bc157022a0c2c05f4043812e055c05440098612015c05480b50086032c1a88063292e0022021c0b5008602e4045822d00c705cc0534057823e001402b809d016604dc1a28123018d015e06886df0d8200540d1919d03f617f40cd862b04da022412b8062801304dc059400180120002028c0570001006e00d8051000100be000801b005d013e000801b009d050e0a180008293006c0bf414780360612009c01b002500d601a800080bb006c02e40a38146000205cc0b900010516a068000827b006c10d4139803607f201ec03d000104de13d8000805b00b400041338b360002098c2650001036e06d80008257006c1334129803606c2093c01b0359016602c80008247006c1ae412184d6000208bd48f000104460a58000821f290c000410da0d60002085cfc50001042687a800081eb53bc00040ed8e720002072c01b2565038e9d7800081bf221c00040dd96c6000206bc01b2529034e5c4800081a30a4400040cf8c5a0002065c01b1839032600d8402818f006c55040c580360d0a061c01b068102fe00d8ce0817b006c19d40b78036338a05ac01b14c102ce00d888c8163006c19c40af80362a6a054c01b1379029e00d8c1a813f006c19b409b80360cd204bc01b182d025600d832a8127006c194408d80363342045c01b1825009601280008113199400040878b460002042c01b05bd01fe00d8a0280d7006c4b2405585060002025c6690001010e00d8b928077006c4d4402b80362f3a014c01b049d007e00f80008033080434a81050081002e047849080030064005802b007600a406b800106162afc558827f14ad000602280008077010c014400b803200ac014803b00163b1c002400b8036002c1384043801600147638054807700a4005830b156d00a6005802900ea00ae005821c8053002c0158029043a00c2000c00b04ba03f4000803780423b22014c02b005200dc01d8db1095a1f1481e926f033e07e41a3403b8036002c10e8336806f006c0158029002a044c01b803b066e07e41a180ff013e012c19d403b805236c43e2903d24ce001201bc0d7006e12b4005821d035100de00d888d066e3f840fc87c521aa0d0a015c1730053006c0058339037a147406b821d0372087c218800480330574005c1570056002c01480c9045639d2008c09f0061002e01b800b017a00ac0ab8029003201a46e480111ce9002e00d802b238a002c19c8a9f0086035c0dd400b803600dc01581570052006403491f31b9200440058e75279a089a01bc01b005600a401b806b152e00ec03491f31b922a8c00593cc80d700ac8e2802900d60c9c021808480d7006c01b80290a5e032c18b833a806f006c01591c502ae00a42978967050a27e2015c157005214bc01b804300d601fc0158967141a032c0818a0a805701ac01b8043005200ac06b8aaa805700dc03580430052021c081808900560bfc60f4089810e040c01b804300d600a41898b16810f00dc021806b0a5e01fc0658029010b035c67a407f803601ac01b804302ae00a466a89f9020603d2035c07f00d600dc0ab878280ff01ac01b804302ae040c184897080d701fc1d68037017a01ac8ad87af0e9e0d9c002406b803600dc021806b01ae0d3a035c01b006e010c03f8157020613a4501839305fe072a01bc01b00fe055c014803706720cec16f83ad09b60c4443a83370b42040c1a181cd02160cd2026c38b01e20b5201bc029006e14bc17a80cb009a0c9a01bc07f006e445c86681bc806f006c0ab852f0f5e1d3c01b806b010a0ac40d6408584d20012035c03701ae06e201bc7af0e6e1ea43cb807f075a055c0148085006e06dc10384db00d207aca6181ff0712137c24880ed04b600ac0de806b058100de3d780370f5620440ab8d7104461d3c5618004806f1b6401b40858f562044862800480f70c44172407580be084a037c2f502e60c9a02fc01b0656032c0ad40558036035c10e82710036) (ReplayFast.packedGroup 5 0x55c000821f012206dc0d183d50a7a061c34780e701d203b4014400180120064297800f0252068c0c3819b000e00f401c833d004a165c35f8001005a18ac36f83d5008a055c002801b0a7a000c017837300ca007400f81bd001a036c8ac80e2803f00241fa812f291612949e9401d85ea0c0c18a80510475006e00c84df0d45006603a800900de36c43e287a5028606f49458030802b002428e80628023087c18782ea801f00240078005002a079c37d837102ae01147d4800304ba008c28f801100a608f403a4011808a003c37d801506e2079c7d4800301560124008827d003204640928f83057e03ba00ac009001e004400d801d0d72044c00a827d292e008c28f8021005614ac05293bb0c72007c02040218012003c0ab800502420084109402b801e055c00282f321d20bd200ec6b90226005413e815700f20414022801300860074092807111d2062c11b401b8012003c0ab80050df6006a008c009001e055c00286fb0022006e02980750d4e135428e80f725910046007802b0226004412e80ff05420302008c009001e1bec0ab801b008a008c008838b006a03dc7d140358df60a2a015c0090df6003c0ab801b008a0dc40f3949700460e2c7d1801181c20042007c005001e06dc09786dd0212088a011c157000a0bbc24e81fe8043002428e83f501bd007e0c38ed8803b006c040804e8023051c023857b0afe0dba007c2c5001e096c004800f25160044172806700550046004800f2516004401a8023007e00ec052801d004207640b4401d8012003c37d801d25160d2402280350046004401d813b023a089401b80a5007e14a402e8169015a035c0ef8e870892058c00f403780ca00aa011c0092516008a01ac009001e0074014851f00ae4a2c0838011009a039a011c06100610076007804509be005401a806500ce01a400e8003046a0e14020807700f50076004803500d2019c032801509be003c294805725160b9400e8037028204d40118389025a016c11280f3088a17f40cd805504521684039879b0fe6102c06a804a80e74da400240558df60154193403789be00dc2484057801e096a02ad0250192033c04c81a4804703e4080816900ae01f40fa8022806b003c12d8009251600ae02a8030801f001402291c500063b0437d802b001e01cc073803506c600cc186836080e7002407880690f660bec2d081cd040d00d600786fb02360c3417d80a30066081a007d1c5008a000c760802b002a13a40838ac30e8e1d243d6911f001e006403291de801f0024171868f001d00ae36e81ff040a041c561812f0e8e1d240889137223e0c8c17380e68023087c00883268053)) (q (ReplayFast.packedGroup 3 0x5c2b985771b0d000e0028009001a01140018031000e017c00a825d05da132c6cc400d80020dac297800702ae049c002806b0061002e0cf8007001a002c29781570022049a005c00d000e017c269800b033d0036004819f000e006402f851d001900661b58000802301a40988030801b4e84018400b979a00c2003c21f000e00040078075012206e436f800b036e458c0ff808301d1002e0038045001e06e4048800105fa081c00681ff226603f412e82990d321a84136800b019a091c036400d8012001c03a82fd040e03d400881792245001e007852f025200240ab821f036e001c26f803f0052098407640078012) (q (ReplayFast.packedGroup 2 0x40ab803304c5000e0028001000614b40818b55045a1b7c0d185e9005a0394159804f1b1620941064003800a003c0a8828b01a606e2000c009000e4a2c0048007001a017c01880050002134c6cc40018016003c0d48001001a001c02f8005002a044c00186c1069214ac052827d098e4eec009850d11d2) (ReplayFast.packedGroup 1 0xa009c1968001001600240008157000a003c09f81b91b621f1481e926702a10006000815d0206000c0038058801704540004007801e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31320 : (runProg 6 (evenMask 217) (s31320,get4 s31320 0) p31320).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H4_R1_H3_R1_H2_R1.H1 := by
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
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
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
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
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
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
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
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1078 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1097 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1123 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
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
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1308 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1319 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1320 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1326 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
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
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1524 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1561 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1565 := (m.upC 29 1 [21, 13, 61] (by decide))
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
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1654 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1659 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1665 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1678 := (m.sepC 32 (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1744 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1769 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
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
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1830 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1851 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1874 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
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
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1899 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1936 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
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
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2098 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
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
  have Z2180 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2195 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2210 := (m.upC 42 0 [43, 40] (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2221 := (m.upC 42 0 [46, 10] (by decide))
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
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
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
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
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
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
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
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2692 := (m.upC 52 0 [54, 48, 60] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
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
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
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
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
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
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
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
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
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
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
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
  have Z3715 := (m.bitC 41 5 (by decide))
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
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4338 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4528 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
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
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4598 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [38, 62] [16] 1 0 (by decide))
  have Z4672 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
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
  have Z4972 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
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
  have Z5036 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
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
  have Z5477 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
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
  have Z5554 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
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
  have Z5677 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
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
  have Z5726 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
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
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [40] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [40] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6053 := (m.poolC false [5, 23] [40] 0 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 30] [40] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 30] [46] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [40] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [40] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 39] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 63] [40] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 30] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 63] [40] 1 0 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6318 := (m.poolC false [17, 30] [40] 1 0 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6326 := (m.poolC false [17, 39] [40] 1 0 (by decide))
  have Z6328 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6400 := (m.poolC false [18, 63] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6448 := (m.poolC false [20, 63] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6502 := (m.poolC false [24, 30] [40] 1 0 (by decide))
  have Z6580 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6597 := (m.poolC false [29, 63] [40] 0 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6599 := (m.poolC false [29, 63] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [30, 53] [46] 0 1 (by decide))
  have Z6664 := (m.poolC false [39, 54] [46] 0 1 (by decide))
  have Z6669 := (m.poolC false [39, 63] [40] 0 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [40] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [46] 0 1 (by decide))
  have Z6688 := (m.poolC false [51, 63] [46] 0 1 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6698 := (m.poolC false [53, 63] [40] 1 0 (by decide))
  have Z6700 := (m.poolC false [53, 63] [46] 0 1 (by decide))
  have Z6708 := (m.poolC false [54, 63] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [57, 63] [40] 1 0 (by decide))
  have Z6712 := (m.poolC false [57, 63] [46] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 63] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 30] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 30, 57] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 24] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 17, 30] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 18, 30] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 20, 23] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 30] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 30, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 20, 30] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 30] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [17, 24, 30] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [18, 24, 30] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [20, 24, 30] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 24, 30] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 24, 63] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 30, 33] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 30, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 39, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 53, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 54, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [29, 30, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [30, 53, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [30, 54, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [30, 57, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  intro h8 h16 h26 h28 h40 h64 h78 h79 h80 h87 h90 h93 h126 h128
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u72 := (R u8 Z353 8)
  have u14 := (R u78 Z671 78)
  have u92 := (R u28 Z1413 28)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u110 := (R u126 (R u109 (R u78 Z2365 78) 109) 126)
  have u49 := Z2488
  have u113 := Z2489
  have u62 := (R u126 Z3158 126)
  have good : Claims4 f s31320 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3861,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1099,Z5033,Z1099,Z1099⟩,⟨(R u109 Z1936 109),Z5664,(R u109 Z1936 109),(R u109 Z1936 109)⟩,⟨(R Z2755 u62 62),Z6963,(R Z2755 u62 62),(R Z2755 u62 62)⟩⟩,⟨⟨(R Z192 u72 72),Z4280,(R Z192 u72 72),(R Z192 u72 72)⟩,⟨Z1210,(R Z5271 u79 79),Z1210,Z1210⟩,⟨Z2176,Z5757,Z2176,Z2176⟩,⟨(R Z2890 u128 128),Z7191,(R Z2890 u128 128),(R Z2890 u128 128)⟩⟩,⟨⟨(R u78 Z503 78),Z4560,(R u78 Z503 78),(R u78 Z503 78)⟩,⟨(R u28 Z1420 28),Z5377,(R u28 Z1420 28),(R u28 Z1420 28)⟩,⟨(R u45 Z2310 45),Z5865,(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨(R Z3235 u64 64),(R (R Z7482 u64 64) u128 128),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R Z934 u90 90),Z4946,(R Z934 u90 90),(R Z934 u90 90)⟩,⟨(R u49 (R u1 Z1688 1) 49),Z5499,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u113 Z2557 113),(R (R Z6599 u64 64) u128 128),(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3614,Z7708,Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4068 u87 87),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1115,Z5055,Z1115,Z1115⟩,⟨Z1985,Z5694,Z1985,Z1985⟩,⟨Z2776,(R (R Z6991 u64 64) u128 128),Z2776,Z2776⟩⟩,⟨⟨Z247,Z4352,Z247,Z247⟩,⟨(R (R Z1251 u72 72) u87 87),(R Z5291 u79 79),(R (R Z1251 u72 72) u87 87),(R (R Z1251 u72 72) u87 87)⟩,⟨(R u43 Z2221 43),Z5776,(R u43 Z2221 43),(R u43 Z2221 43)⟩,⟨(R u126 Z2989 126),Z7239,(R u126 Z2989 126),(R u126 Z2989 126)⟩⟩,⟨⟨(R u80 Z592 80),Z4600,(R u80 Z592 80),(R u80 Z592 80)⟩,⟨Z1477,(R (R Z5420 u87 87) u93 93),Z1477,Z1477⟩,⟨(R u45 (R u43 Z2383 43) 45),(R (R Z6098 u64 64) u128 128),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,⟨Z3328,Z7567,Z3328,Z3328⟩⟩,⟨⟨Z990,(R Z4967 u87 87),Z990,Z990⟩,⟨Z1778,(R (R Z5533 u87 87) u93 93),Z1778,Z1778⟩,⟨Z2628,Z6728,Z2628,Z2628⟩,⟨Z3677,(R (R Z7796 u64 64) u128 128),Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4110,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1138,(R Z5217 u79 79),Z1138,Z1138⟩,⟨Z2029,(R Z5716 u93 93),Z2029,Z2029⟩,⟨Z2818,(R (R Z7035 u64 64) u128 128),Z2818,Z2818⟩⟩,⟨⟨Z320,(R Z4420 u87 87),Z320,Z320⟩,⟨(R u26 Z1314 26),(R Z5313 u87 87),(R u26 Z1314 26),(R u26 Z1314 26)⟩,⟨(R u107 Z2238 107),Z5804,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R u107 Z3044 107),Z7400,(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩,⟨⟨(R u80 (R u78 Z708 78) 80),Z4680,(R u80 (R u78 Z708 78) 80),(R u80 (R u78 Z708 78) 80)⟩,⟨Z1574,(R Z5454 u93 93),Z1574,Z1574⟩,⟨(R u49 Z2495 49),Z6316,(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3434,Z7603,Z3434,Z3434⟩⟩,⟨⟨(R u28 Z1006 28),Z4996,(R u28 Z1006 28),(R u28 Z1006 28)⟩,⟨Z1840,(R Z5551 u87 87),Z1840,Z1840⟩,⟨Z2667,(R (R Z6855 u64 64) u128 128),Z2667,Z2667⟩,⟨Z3735,(R (R (R Z7836 u40 40) u64 64) u128 128),Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4232 u79 79),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1160,(R Z5250 u79 79),Z1160,Z1160⟩,⟨Z2087,(R Z5735 u93 93),Z2087,Z2087⟩,⟨(R (R Z2861 u40 40) u64 64),Z7120,(R (R Z2861 u40 40) u64 64),(R (R Z2861 u40 40) u64 64)⟩⟩,⟨⟨(R u1 Z408 1),(R Z4518 u93 93),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u28 Z1365 28),(R Z5336 u87 87),(R u28 Z1365 28),(R u28 Z1365 28)⟩,⟨(R u107 Z2270 107),Z5829,(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨(R u126 (R u109 Z3137 109) 126),(R (R Z7433 u64 64) u128 128),(R u126 (R u109 Z3137 109) 126),(R u126 (R u109 Z3137 109) 126)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z4927 u79 79),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1590,Z5475,Z1590,Z1590⟩,⟨(R u113 Z2521 113),(R (R Z6448 u64 64) u128 128),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3506,Z7656,Z3506,Z3506⟩⟩,⟨⟨Z1038,Z5014,Z1038,Z1038⟩,⟨Z1879,(R Z5576 u87 87),Z1879,Z1879⟩,⟨(R u49 Z2688 49),Z6910,(R u49 Z2688 49),(R u49 Z2688 49)⟩,Z3800⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3880,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1103,Z5038,Z1103,Z1103⟩,⟨(R Z1965 u40 40),Z5668,(R Z1965 u40 40),(R Z1965 u40 40)⟩,⟨(R Z2760 u62 62),Z6969,(R Z2760 u62 62),(R Z2760 u62 62)⟩⟩,⟨⟨(R u1 Z200 1),(R Z4316 u87 87),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1216,(R Z5276 u79 79),Z1216,Z1216⟩,⟨Z2180,Z5762,Z2180,Z2180⟩,⟨(R u113 Z2928 113),Z7200,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u43 Z522 43),Z4568,(R u43 Z522 43),(R u43 Z522 43)⟩,⟨(R u28 (R u26 Z1425 26) 28),Z5382,(R u28 (R u26 Z1425 26) 28),(R u28 (R u26 Z1425 26) 28)⟩,⟨(R u109 Z2320 109),Z5984,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3252,Z7492,Z3252,Z3252⟩⟩,⟨⟨Z958,Z4951,Z958,Z958⟩,⟨Z1731,Z5505,Z1731,Z1731⟩,⟨(R u49 Z2579 49),(R (R (R Z6669 u40 40) u64 64) u128 128),(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3620,(R (R Z7731 u64 64) u128 128),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4080 u93 93),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1125,(R Z5198 u79 79),Z1125,Z1125⟩,⟨(R Z1993 u110 110),Z5699,(R Z1993 u110 110),(R Z1993 u110 110)⟩,⟨Z2783,Z7004,Z2783,Z2783⟩⟩,⟨⟨(R u78 Z281 78),(R Z4376 u87 87),(R u78 Z281 78),(R u78 Z281 78)⟩,⟨(R u26 Z1255 26),(R Z5295 u79 79),(R u26 Z1255 26),(R u26 Z1255 26)⟩,⟨(R u43 Z2225 43),Z5782,(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨(R u43 Z3009 43),(R (R Z7247 u64 64) u128 128),(R u43 Z3009 43),(R u43 Z3009 43)⟩⟩,⟨⟨(R u80 Z609 80),Z4612,(R u80 Z609 80),(R u80 Z609 80)⟩,⟨Z1490,(R Z5425 u87 87),Z1490,Z1490⟩,⟨(R u109 (R u107 Z2409 107) 109),(R (R Z6166 u64 64) u128 128),(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,⟨Z3372,Z7574,Z3372,Z3372⟩⟩,⟨⟨(R u28 Z994 28),(R Z4971 u87 87),(R u28 Z994 28),(R u28 Z994 28)⟩,⟨Z1782,(R (R Z5537 u87 87) u93 93),Z1782,Z1782⟩,⟨Z2648,(R (R Z6747 u64 64) u128 128),Z2648,Z2648⟩,⟨Z3683,(R (R (R Z7807 u40 40) u64 64) u128 128),Z3683,Z3683⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4192 u79 79),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1145,(R (R Z5223 u79 79) u87 87),Z1145,Z1145⟩,⟨Z2043,(R Z5720 u93 93),Z2043,Z2043⟩,⟨Z2830,(R (R Z7052 u64 64) u128 128),Z2830,Z2830⟩⟩,⟨⟨(R (R (R Z350 u72 72) u79 79) u87 87),Z4476,(R (R (R Z350 u72 72) u79 79) u87 87),(R (R (R Z350 u72 72) u79 79) u87 87)⟩,⟨(R u28 (R u26 Z1318 26) 28),Z5318,(R u28 (R u26 Z1318 26) 28),(R u28 (R u26 Z1318 26) 28)⟩,⟨Z2242,Z5810,Z2242,Z2242⟩,⟨(R Z3073 u64 64),Z7412,(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R (R u78 Z722 78) u110 110),Z4696,(R (R u78 Z722 78) u110 110),(R (R u78 Z722 78) u110 110)⟩,⟨Z1578,(R Z5460 u93 93),Z1578,Z1578⟩,⟨(R u113 Z2508 113),(R Z6328 u40 40),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3463,(R Z7612 u40 40),Z3463,Z3463⟩⟩,⟨⟨Z1016,Z5001,Z1016,Z1016⟩,⟨(R Z1859 u40 40),(R Z5558 u87 87),(R Z1859 u40 40),(R Z1859 u40 40)⟩,⟨Z2671,(R (R (R Z6873 u40 40) u64 64) u128 128),Z2671,Z2671⟩,⟨Z3760,(R (R Z7847 u64 64) u128 128),Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u8 Z159 8),(R Z4240 u79 79),(R u8 Z159 8),(R u8 Z159 8)⟩,⟨Z1164,(R Z5257 u79 79),Z1164,Z1164⟩,⟨(R Z2097 u72 72),(R Z5740 u93 93),(R Z2097 u72 72),(R Z2097 u72 72)⟩,⟨(R (R Z2866 u40 40) u64 64),(R (R Z7144 u64 64) u128 128),(R (R Z2866 u40 40) u64 64),(R (R Z2866 u40 40) u64 64)⟩⟩,⟨⟨(R u65 Z449 65),(R Z4528 u93 93),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1401,Z5358,Z1401,Z1401⟩,⟨(R u107 Z2274 107),Z5839,(R u107 Z2274 107),(R u107 Z2274 107)⟩,⟨(R u126 Z3189 126),Z7439,(R u126 Z3189 126),(R u126 Z3189 126)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z4931 u79 79),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R (R (R Z1619 u79 79) u87 87) u93 93),Z5480,(R (R (R Z1619 u79 79) u87 87) u93 93),(R (R (R Z1619 u79 79) u87 87) u93 93)⟩,⟨(R u49 Z2528 49),Z6476,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3524,(R (R (R Z7677 u40 40) u64 64) u128 128),Z3524,Z3524⟩⟩,⟨⟨Z1044,Z5020,Z1044,Z1044⟩,⟨Z1885,(R Z5581 u87 87),Z1885,Z1885⟩,⟨(R u113 Z2708 113),Z6933,(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3816⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3884,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1107,Z5043,Z1107,Z1107⟩,⟨Z1970,Z5679,Z1970,Z1970⟩,⟨(R u126 Z2768 126),Z6975,(R u126 Z2768 126),(R u126 Z2768 126)⟩⟩,⟨⟨(R u65 Z226 65),(R Z4328 u93 93),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u8 Z1221 8),(R Z5281 u79 79),(R u8 Z1221 8),(R u8 Z1221 8)⟩,⟨(R Z2203 u110 110),Z5767,(R Z2203 u110 110),(R Z2203 u110 110)⟩,⟨(R u26 Z2956 26),Z7218,(R u26 Z2956 26),(R u26 Z2956 26)⟩⟩,⟨⟨(R u107 Z547 107),Z4576,(R u107 Z547 107),(R u107 Z547 107)⟩,⟨(R u28 (R u26 Z1429 26) 28),Z5389,(R u28 (R u26 Z1429 26) 28),(R u28 (R u26 Z1429 26) 28)⟩,⟨(R u109 Z2324 109),Z6044,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R Z3261 u128 128),(R (R Z7511 u64 64) u128 128),(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩,⟨⟨Z971,Z4956,Z971,Z971⟩,⟨Z1755,(R Z5523 u87 87),Z1755,Z1755⟩,⟨(R u113 Z2604 113),Z6694,(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3641,(R (R Z7775 u64 64) u128 128),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4090,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1130,(R Z5207 u79 79),Z1130,Z1130⟩,⟨(R Z2017 u40 40),Z5706,(R Z2017 u40 40),(R Z2017 u40 40)⟩,⟨Z2797,Z7012,Z2797,Z2797⟩⟩,⟨⟨(R u78 Z293 78),(R Z4384 u87 87),(R u78 Z293 78),(R u78 Z293 78)⟩,⟨(R Z1304 u90 90),(R Z5300 u79 79),(R Z1304 u90 90),(R Z1304 u90 90)⟩,⟨(R u107 Z2229 107),Z5789,(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨(R u43 Z3018 43),(R (R Z7271 u64 64) u128 128),(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩,⟨⟨(R u109 (R u78 Z651 78) 109),Z4636,(R u109 (R u78 Z651 78) 109),(R u109 (R u78 Z651 78) 109)⟩,⟨(R u26 Z1524 26),(R Z5430 u87 87),(R u26 Z1524 26),(R u26 Z1524 26)⟩,⟨(R (R Z2456 u40 40) u64 64),Z6202,(R (R Z2456 u40 40) u64 64),(R (R Z2456 u40 40) u64 64)⟩,⟨Z3392,Z7580,Z3392,Z3392⟩⟩,⟨⟨(R u28 Z998 28),(R Z4975 u87 87),(R u28 Z998 28),(R u28 Z998 28)⟩,⟨(R u107 Z1815 107),(R Z5542 u87 87),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨Z2659,Z6788,Z2659,Z2659⟩,⟨Z3707,(R (R Z7817 u64 64) u128 128),Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z4208 u79 79),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1150,(R (R Z5229 u79 79) u87 87),Z1150,Z1150⟩,⟨Z2048,(R Z5726 u93 93),Z2048,Z2048⟩,⟨(R Z2837 u87 87),Z7086,(R Z2837 u87 87),(R Z2837 u87 87)⟩⟩,⟨⟨(R u8 Z356 8),Z4494,(R u8 Z356 8),(R u8 Z356 8)⟩,⟨(R u28 (R u26 Z1322 26) 28),Z5324,(R u28 (R u26 Z1322 26) 28),(R u28 (R u26 Z1322 26) 28)⟩,⟨(R u43 Z2246 43),Z5818,(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨(R (R Z3101 u92 92) u128 128),Z7419,(R (R Z3101 u92 92) u128 128),(R (R Z3101 u92 92) u128 128)⟩⟩,⟨⟨(R Z749 u16 16),Z4712,(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1582,Z5465,Z1582,Z1582⟩,⟨(R u113 Z2512 113),(R (R Z6348 u64 64) u128 128),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3488,(R (R Z7629 u64 64) u128 128),Z3488,Z3488⟩⟩,⟨⟨Z1022,(R Z5005 u93 93),Z1022,Z1022⟩,⟨Z1866,(R Z5563 u87 87),Z1866,Z1866⟩,⟨Z2675,(R (R Z6883 u64 64) u128 128),Z2675,Z2675⟩,Z3764⟩⟩,⟨⟨⟨Z176,(R Z4252 u79 79),Z176,Z176⟩,⟨Z1169,(R (R Z5262 u79 79) u93 93),Z1169,Z1169⟩,⟨(R Z2101 u72 72),(R Z5746 u93 93),(R Z2101 u72 72),(R Z2101 u72 72)⟩,⟨Z2872,(R Z7158 u40 40),Z2872,Z2872⟩⟩,⟨⟨(R u26 Z475 26),(R Z4540 u93 93),(R u26 Z475 26),(R u26 Z475 26)⟩,⟨(R Z1409 u92 92),(R Z5365 u93 93),(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨(R u107 Z2278 107),Z5847,(R u107 Z2278 107),(R u107 Z2278 107)⟩,⟨(R (R u126 (R Z3205 u110 110) 126) u128 128),(R Z7455 u40 40),(R (R u126 (R Z3205 u110 110) 126) u128 128),(R (R u126 (R Z3205 u110 110) 126) u128 128)⟩⟩,⟨⟨Z883,(R Z4936 u79 79),Z883,Z883⟩,⟨(R (R (R Z1624 u79 79) u87 87) u93 93),Z5487,(R (R (R Z1624 u79 79) u87 87) u93 93),(R (R (R Z1624 u79 79) u87 87) u93 93)⟩,⟨(R u113 Z2549 113),(R (R Z6490 u64 64) u128 128),(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3542,(R (R Z7687 u64 64) u128 128),Z3542,Z3542⟩⟩,⟨⟨(R (R Z1090 u87 87) u93 93),Z5024,(R (R Z1090 u87 87) u93 93),(R (R Z1090 u87 87) u93 93)⟩,⟨Z1889,(R Z5654 u93 93),Z1889,Z1889⟩,⟨(R u113 Z2718 113),Z6938,(R u113 Z2718 113),(R u113 Z2718 113)⟩,Z3825⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4056 u79 79),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1111,Z5048,Z1111,Z1111⟩,⟨Z1976,Z5683,Z1976,Z1976⟩,⟨Z2772,(R (R Z6981 u64 64) u128 128),Z2772,Z2772⟩⟩,⟨⟨(R u65 Z233 65),Z4338,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1242,(R Z5286 u79 79),Z1242,Z1242⟩,⟨(R u43 Z2212 43),Z5771,(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨(R u126 Z2978 126),Z7227,(R u126 Z2978 126),(R u126 Z2978 126)⟩⟩,⟨⟨(R Z559 u79 79),Z4588,(R Z559 u79 79),(R Z559 u79 79)⟩,⟨(R u28 Z1433 28),Z5408,(R u28 Z1433 28),(R u28 Z1433 28)⟩,⟨(R (R u109 Z2328 109) u110 110),Z6070,(R (R u109 Z2328 109) u110 110),(R (R u109 Z2328 109) u110 110)⟩,⟨Z3318,(R (R Z7538 u64 64) u128 128),Z3318,Z3318⟩⟩,⟨⟨(R Z985 u87 87),Z4961,(R Z985 u87 87),(R Z985 u87 87)⟩,⟨Z1771,(R Z5528 u87 87),Z1771,Z1771⟩,⟨(R u113 Z2614 113),(R (R Z6710 u64 64) u128 128),(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3656,(R (R (R Z7786 u40 40) u64 64) u128 128),Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4102,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1134,(R Z5212 u79 79),Z1134,Z1134⟩,⟨Z2022,(R Z5711 u93 93),Z2022,Z2022⟩,⟨Z2811,(R Z7024 u40 40),Z2811,Z2811⟩⟩,⟨⟨(R u8 Z307 8),(R Z4404 u87 87),(R u8 Z307 8),(R u8 Z307 8)⟩,⟨(R u28 (R u26 Z1310 26) 28),(R Z5306 u79 79),(R u28 (R u26 Z1310 26) 28),(R u28 (R u26 Z1310 26) 28)⟩,⟨(R u107 Z2234 107),Z5797,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R u107 Z3035 107),(R (R Z7289 u64 64) u128 128),(R u107 Z3035 107),(R u107 Z3035 107)⟩⟩,⟨⟨(R u80 (R u78 Z700 78) 80),Z4664,(R u80 (R u78 Z700 78) 80),(R u80 (R u78 Z700 78) 80)⟩,⟨(R u126 (R u78 Z1561 78) 126),Z5448,(R u126 (R u78 Z1561 78) 126),(R u126 (R u78 Z1561 78) 126)⟩,⟨(R (R (R Z2460 u16 16) u40 40) u64 64),Z6300,(R (R (R Z2460 u16 16) u40 40) u64 64),(R (R (R Z2460 u16 16) u40 40) u64 64)⟩,⟨Z3412,Z7597,Z3412,Z3412⟩⟩,⟨⟨Z1002,Z4992,Z1002,Z1002⟩,⟨(R u107 Z1828 107),(R Z5546 u87 87),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨Z2663,(R Z6812 u40 40),Z2663,Z2663⟩,⟨Z3715,(R (R Z7826 u64 64) u128 128),Z3715,Z3715⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z4216 u79 79),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1154,(R (R Z5234 u79 79) u87 87),Z1154,Z1154⟩,⟨Z2080,(R Z5731 u93 93),Z2080,Z2080⟩,⟨Z2841,Z7098,Z2841,Z2841⟩⟩,⟨⟨(R (R (R u8 Z377 8) u16 16) u40 40),Z4504,(R (R (R u8 Z377 8) u16 16) u40 40),(R (R (R u8 Z377 8) u16 16) u40 40)⟩,⟨(R u26 Z1326 26),(R Z5330 u87 87),(R u26 Z1326 26),(R u26 Z1326 26)⟩,⟨(R u43 Z2250 43),Z5824,(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨Z3105,Z7425,Z3105,Z3105⟩⟩,⟨⟨(R u80 (R u78 Z819 78) 80),(R Z4922 u79 79),(R u80 (R u78 Z819 78) 80),(R u80 (R u78 Z819 78) 80)⟩,⟨Z1586,Z5469,Z1586,Z1586⟩,⟨(R u113 Z2516 113),Z6404,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3496,Z7639,Z3496,Z3496⟩⟩,⟨⟨Z1031,(R Z5009 u93 93),Z1031,Z1031⟩,⟨Z1874,(R Z5569 u87 87),Z1874,Z1874⟩,⟨Z2679,Z6904,Z2679,Z2679⟩,Z3793⟩⟩,⟨⟨⟨Z187,Z4266,Z187,Z187⟩,⟨(R u8 Z1204 8),(R (R Z5267 u79 79) u93 93),(R u8 Z1204 8),(R u8 Z1204 8)⟩,⟨(R u109 (R u107 Z2140 107) 109),Z5753,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨Z2879,(R (R Z7169 u64 64) u128 128),Z2879,Z2879⟩⟩,⟨⟨(R u78 Z492 78),(R Z4552 u93 93),(R u78 Z492 78),(R u78 Z492 78)⟩,⟨(R u28 (R u26 Z1414 26) 28),Z5373,(R u28 (R u26 Z1414 26) 28),(R u28 (R u26 Z1414 26) 28)⟩,⟨(R u45 Z2306 45),Z5854,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R (R u126 (R Z3210 u110 110) 126) u128 128),Z7464,(R (R u126 (R Z3210 u110 110) 126) u128 128),(R (R u126 (R Z3210 u110 110) 126) u128 128)⟩⟩,⟨⟨(R Z930 u90 90),Z4942,(R Z930 u90 90),(R Z930 u90 90)⟩,⟨(R u80 Z1659 80),Z5494,(R u80 Z1659 80),(R u80 Z1659 80)⟩,⟨(R u113 Z2553 113),Z6586,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3594,Z7703,Z3594,Z3594⟩⟩,⟨⟨Z1095,Z5029,Z1095,Z1095⟩,⟨(R u109 Z1918 109),(R Z5659 u93 93),(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R u113 Z2726 113),(R (R Z6958 u64 64) u128 128),(R u113 Z2726 113),(R u113 Z2726 113)⟩,Z3831⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3866,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1100,Z5035,Z1100,Z1100⟩,⟨Z1939,Z5665,Z1939,Z1939⟩,⟨(R Z2756 u62 62),Z6964,(R Z2756 u62 62),(R Z2756 u62 62)⟩⟩,⟨⟨(R Z193 u72 72),Z4296,(R Z193 u72 72),(R Z193 u72 72)⟩,⟨(R u8 Z1211 8),(R Z5272 u79 79),(R u8 Z1211 8),(R u8 Z1211 8)⟩,⟨Z2177,Z5758,Z2177,Z2177⟩,⟨(R Z2891 u128 128),Z7193,(R Z2891 u128 128),(R Z2891 u128 128)⟩⟩,⟨⟨(R Z509 u90 90),Z4562,(R Z509 u90 90),(R Z509 u90 90)⟩,⟨(R u28 Z1421 28),Z5378,(R u28 Z1421 28),(R u28 Z1421 28)⟩,⟨(R u45 Z2311 45),Z5867,(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨(R Z3236 u64 64),(R (R Z7485 u64 64) u128 128),(R Z3236 u64 64),(R Z3236 u64 64)⟩⟩,⟨⟨Z936,Z4947,Z936,Z936⟩,⟨(R u113 (R u65 Z1714 65) 113),Z5500,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u113 Z2558 113),(R (R Z6600 u64 64) u128 128),(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3617,(R (R Z7711 u64 64) u128 128),Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4074,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1122,(R Z5193 u79 79),Z1122,Z1122⟩,⟨Z1988,Z5695,Z1988,Z1988⟩,⟨(R u126 Z2777 126),Z7001,(R u126 Z2777 126),(R u126 Z2777 126)⟩⟩,⟨⟨(R u8 Z251 8),Z4354,(R u8 Z251 8),(R u8 Z251 8)⟩,⟨(R (R Z1252 u72 72) u87 87),(R Z5292 u79 79),(R (R Z1252 u72 72) u87 87),(R (R Z1252 u72 72) u87 87)⟩,⟨(R u43 Z2222 43),Z5778,(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨(R Z2996 u90 90),Z7240,(R Z2996 u90 90),(R Z2996 u90 90)⟩⟩,⟨⟨(R u80 Z596 80),Z4604,(R u80 Z596 80),(R u80 Z596 80)⟩,⟨Z1487,(R Z5421 u87 87),Z1487,Z1487⟩,⟨(R u45 (R u43 Z2393 43) 45),(R (R Z6100 u64 64) u128 128),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨Z3337,Z7569,Z3337,Z3337⟩⟩,⟨⟨(R u28 Z991 28),(R (R Z4968 u87 87) u93 93),(R u28 Z991 28),(R u28 Z991 28)⟩,⟨Z1779,(R (R Z5534 u87 87) u93 93),Z1779,Z1779⟩,⟨Z2645,(R (R Z6730 u64 64) u128 128),Z2645,Z2645⟩,⟨Z3679,(R Z7797 u40 40),Z3679,Z3679⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4112,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1140,(R Z5218 u79 79),Z1140,Z1140⟩,⟨Z2032,(R Z5717 u93 93),Z2032,Z2032⟩,⟨Z2819,(R (R Z7036 u64 64) u128 128),Z2819,Z2819⟩⟩,⟨⟨(R (R (R Z347 u72 72) u79 79) u87 87),(R Z4470 u93 93),(R (R (R Z347 u72 72) u79 79) u87 87),(R (R (R Z347 u72 72) u79 79) u87 87)⟩,⟨(R u26 Z1315 26),Z5315,(R u26 Z1315 26),(R u26 Z1315 26)⟩,⟨(R u107 Z2239 107),Z5806,(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R u107 Z3045 107),Z7402,(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩,⟨⟨(R u80 (R u78 Z709 78) 80),Z4684,(R u80 (R u78 Z709 78) 80),(R u80 (R u78 Z709 78) 80)⟩,⟨Z1575,(R Z5455 u93 93),Z1575,Z1575⟩,⟨(R u49 Z2505 49),Z6318,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3439,(R (R Z7604 u64 64) u128 128),Z3439,Z3439⟩⟩,⟨⟨(R u28 Z1007 28),Z4997,(R u28 Z1007 28),(R u28 Z1007 28)⟩,⟨Z1851,(R Z5552 u87 87),Z1851,Z1851⟩,⟨Z2668,(R (R Z6862 u64 64) u128 128),Z2668,Z2668⟩,⟨Z3756,(R (R (R Z7839 u40 40) u64 64) u128 128),Z3756,Z3756⟩⟩⟩,⟨⟨⟨Z139,(R Z4234 u79 79),Z139,Z139⟩,⟨Z1161,(R Z5253 u79 79),Z1161,Z1161⟩,⟨Z2089,(R Z5737 u93 93),Z2089,Z2089⟩,⟨(R Z2863 u40 40),(R (R Z7127 u64 64) u128 128),(R Z2863 u40 40),(R Z2863 u40 40)⟩⟩,⟨⟨(R u1 Z420 1),(R Z4520 u93 93),(R u1 Z420 1),(R u1 Z420 1)⟩,⟨Z1397,(R Z5337 u87 87),Z1397,Z1397⟩,⟨(R u107 Z2271 107),Z5831,(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨(R u126 (R u109 Z3139 109) 126),Z7435,(R u126 (R u109 Z3139 109) 126),(R u126 (R u109 Z3139 109) 126)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z4928 u79 79),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1591,Z5476,Z1591,Z1591⟩,⟨(R u49 Z2523 49),Z6458,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3517,Z7658,Z3517,Z3517⟩⟩,⟨⟨(R Z1039 u92 92),Z5015,(R Z1039 u92 92),(R Z1039 u92 92)⟩,⟨Z1881,(R Z5577 u87 87),Z1881,Z1881⟩,⟨(R u49 Z2692 49),Z6913,(R u49 Z2692 49),(R u49 Z2692 49)⟩,Z3810⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3881,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1104,Z5039,Z1104,Z1104⟩,⟨(R Z1966 u40 40),Z5669,(R Z1966 u40 40),(R Z1966 u40 40)⟩,⟨(R u126 Z2762 126),(R (R Z6970 u64 64) u128 128),(R u126 Z2762 126),(R u126 Z2762 126)⟩⟩,⟨⟨(R u1 Z206 1),Z4322,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R u8 Z1217 8),(R Z5278 u79 79),(R u8 Z1217 8),(R u8 Z1217 8)⟩,⟨Z2195,Z5763,Z2195,Z2195⟩,⟨(R u113 Z2937 113),(R (R Z7201 u64 64) u128 128),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R u43 Z531 43),Z4570,(R u43 Z531 43),(R u43 Z531 43)⟩,⟨(R u28 (R u26 Z1426 26) 28),Z5383,(R u28 (R u26 Z1426 26) 28),(R u28 (R u26 Z1426 26) 28)⟩,⟨(R u109 Z2321 109),Z6012,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3255,Z7501,Z3255,Z3255⟩⟩,⟨⟨Z959,(R Z4952 u87 87),Z959,Z959⟩,⟨Z1742,Z5507,Z1742,Z1742⟩,⟨(R u49 Z2588 49),(R (R (R Z6670 u40 40) u64 64) u128 128),(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3633,(R (R Z7732 u64 64) u128 128),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4082,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1126,(R Z5199 u79 79),Z1126,Z1126⟩,⟨(R Z1994 u110 110),Z5701,(R Z1994 u110 110),(R Z1994 u110 110)⟩,⟨Z2787,Z7005,Z2787,Z2787⟩⟩,⟨⟨(R u78 Z282 78),(R (R Z4378 u87 87) u93 93),(R u78 Z282 78),(R u78 Z282 78)⟩,⟨Z1296,(R Z5297 u79 79),Z1296,Z1296⟩,⟨(R u107 Z2226 107),Z5783,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R u43 Z3011 43),Z7257,(R u43 Z3011 43),(R u43 Z3011 43)⟩⟩,⟨⟨(R Z615 u92 92),Z4626,(R Z615 u92 92),(R Z615 u92 92)⟩,⟨Z1519,(R Z5426 u87 87),Z1519,Z1519⟩,⟨(R u109 (R u107 Z2419 107) 109),(R (R Z6168 u64 64) u128 128),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,⟨Z3375,Z7576,Z3375,Z3375⟩⟩,⟨⟨Z995,(R Z4972 u87 87),Z995,Z995⟩,⟨Z1784,(R (R Z5538 u87 87) u93 93),Z1784,Z1784⟩,⟨Z2650,(R (R Z6763 u64 64) u128 128),Z2650,Z2650⟩,⟨Z3684,(R (R Z7811 u64 64) u128 128),Z3684,Z3684⟩⟩⟩,⟨⟨⟨Z88,(R Z4196 u79 79),Z88,Z88⟩,⟨Z1146,(R (R (R Z5224 u79 79) u87 87) u93 93),Z1146,Z1146⟩,⟨Z2044,(R Z5721 u93 93),Z2044,Z2044⟩,⟨Z2834,Z7069,Z2834,Z2834⟩⟩,⟨⟨(R (R (R Z351 u72 72) u79 79) u87 87),Z4480,(R (R (R Z351 u72 72) u79 79) u87 87),(R (R (R Z351 u72 72) u79 79) u87 87)⟩,⟨(R u28 (R u26 Z1319 26) 28),Z5321,(R u28 (R u26 Z1319 26) 28),(R u28 (R u26 Z1319 26) 28)⟩,⟨(R u43 Z2243 43),Z5811,(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨Z3092,Z7414,Z3092,Z3092⟩⟩,⟨⟨(R Z746 u16 16),Z4698,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1579,(R Z5461 u93 93),Z1579,Z1579⟩,⟨(R u113 Z2509 113),Z6332,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3464,(R Z7618 u40 40),Z3464,Z3464⟩⟩,⟨⟨Z1018,(R Z5002 u93 93),Z1018,Z1018⟩,⟨(R Z1862 u40 40),(R Z5559 u87 87),(R Z1862 u40 40),(R Z1862 u40 40)⟩,⟨Z2672,(R (R Z6877 u64 64) u128 128),Z2672,Z2672⟩,⟨Z3761,(R (R Z7848 u64 64) u128 128),Z3761,Z3761⟩⟩⟩,⟨⟨⟨(R u8 Z160 8),(R Z4242 u79 79),(R u8 Z160 8),(R u8 Z160 8)⟩,⟨Z1165,(R (R Z5258 u79 79) u93 93),Z1165,Z1165⟩,⟨(R Z2098 u72 72),(R Z5742 u93 93),(R Z2098 u72 72),(R Z2098 u72 72)⟩,⟨Z2867,Z7147,Z2867,Z2867⟩⟩,⟨⟨Z455,(R Z4532 u93 93),Z455,Z455⟩,⟨Z1403,Z5362,Z1403,Z1403⟩,⟨(R u107 Z2275 107),Z5840,(R u107 Z2275 107),(R u107 Z2275 107)⟩,⟨(R u126 Z3191 126),Z7442,(R u126 Z3191 126),(R u126 Z3191 126)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z4932 u79 79),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R (R Z1620 u87 87) u93 93),Z5482,(R (R Z1620 u87 87) u93 93),(R (R Z1620 u87 87) u93 93)⟩,⟨(R u49 Z2529 49),Z6478,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3525,(R (R Z7681 u64 64) u128 128),Z3525,Z3525⟩⟩,⟨⟨Z1065,Z5021,Z1065,Z1065⟩,⟨Z1886,(R Z5583 u87 87),Z1886,Z1886⟩,⟨(R u113 Z2712 113),Z6934,(R u113 Z2712 113),(R u113 Z2712 113)⟩,Z3817⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3885,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1108,Z5044,Z1108,Z1108⟩,⟨Z1972,Z5680,Z1972,Z1972⟩,⟨(R u126 Z2769 126),(R Z6976 u40 40),(R u126 Z2769 126),(R u126 Z2769 126)⟩⟩,⟨⟨(R u65 Z227 65),Z4330,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1223,(R Z5282 u79 79),Z1223,Z1223⟩,⟨(R Z2204 u110 110),Z5768,(R Z2204 u110 110),(R Z2204 u110 110)⟩,⟨(R u26 Z2962 26),Z7219,(R u26 Z2962 26),(R u26 Z2962 26)⟩⟩,⟨⟨(R u107 Z548 107),Z4578,(R u107 Z548 107),(R u107 Z548 107)⟩,⟨(R u28 Z1430 28),Z5391,(R u28 Z1430 28),(R u28 Z1430 28)⟩,⟨(R u109 Z2325 109),Z6053,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R Z3262 u128 128),Z7514,(R Z3262 u128 128),(R Z3262 u128 128)⟩⟩,⟨⟨Z982,Z4957,Z982,Z982⟩,⟨Z1756,(R Z5524 u87 87),Z1756,Z1756⟩,⟨(R u113 Z2605 113),(R (R Z6698 u64 64) u128 128),(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3652,(R (R Z7781 u64 64) u128 128),Z3652,Z3652⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4092,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1131,(R (R Z5208 u79 79) u87 87),Z1131,Z1131⟩,⟨(R Z2018 u40 40),(R Z5708 u93 93),(R Z2018 u40 40),(R Z2018 u40 40)⟩,⟨Z2807,Z7014,Z2807,Z2807⟩⟩,⟨⟨(R Z296 u72 72),(R Z4388 u87 87),(R Z296 u72 72),(R Z296 u72 72)⟩,⟨(R (R Z1305 u90 90) u93 93),(R Z5302 u79 79),(R (R Z1305 u90 90) u93 93),(R (R Z1305 u90 90) u93 93)⟩,⟨(R u107 Z2230 107),Z5790,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R u107 Z3028 107),(R (R Z7277 u64 64) u128 128),(R u107 Z3028 107),(R u107 Z3028 107)⟩⟩,⟨⟨(R u109 (R u78 Z653 78) 109),Z4640,(R u109 (R u78 Z653 78) 109),(R u109 (R u78 Z653 78) 109)⟩,⟨(R u26 Z1530 26),(R Z5443 u93 93),(R u26 Z1530 26),(R u26 Z1530 26)⟩,⟨(R (R Z2457 u16 16) u40 40),Z6218,(R (R Z2457 u16 16) u40 40),(R (R Z2457 u16 16) u40 40)⟩,⟨Z3394,Z7583,Z3394,Z3394⟩⟩,⟨⟨Z999,(R Z4976 u87 87),Z999,Z999⟩,⟨(R u107 Z1818 107),(R Z5543 u87 87),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨Z2660,(R (R Z6792 u64 64) u128 128),Z2660,Z2660⟩,⟨Z3708,(R Z7818 u40 40),Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z4210 u79 79) u93 93),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1151,(R (R Z5230 u79 79) u87 87),Z1151,Z1151⟩,⟨Z2076,(R Z5727 u93 93),Z2076,Z2076⟩,⟨(R Z2838 u87 87),Z7087,(R Z2838 u87 87),(R Z2838 u87 87)⟩⟩,⟨⟨(R u8 Z359 8),Z4496,(R u8 Z359 8),(R u8 Z359 8)⟩,⟨(R u28 (R u26 Z1323 26) 28),Z5326,(R u28 (R u26 Z1323 26) 28),(R u28 (R u26 Z1323 26) 28)⟩,⟨(R u43 Z2247 43),Z5820,(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨(R Z3102 u92 92),Z7421,(R Z3102 u92 92),(R Z3102 u92 92)⟩⟩,⟨⟨Z750,Z4720,Z750,Z750⟩,⟨Z1583,Z5466,Z1583,Z1583⟩,⟨(R u113 Z2513 113),Z6356,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3489,(R (R Z7632 u64 64) u128 128),Z3489,Z3489⟩⟩,⟨⟨Z1025,(R Z5006 u93 93),Z1025,Z1025⟩,⟨Z1867,(R Z5565 u87 87),Z1867,Z1867⟩,⟨Z2676,(R Z6895 u40 40),Z2676,Z2676⟩,Z3765⟩⟩,⟨⟨⟨Z177,Z4254,Z177,Z177⟩,⟨Z1172,(R (R Z5263 u79 79) u93 93),Z1172,Z1172⟩,⟨(R u45 (R u43 Z2103 43) 45),(R Z5747 u93 93),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨Z2873,(R Z7160 u40 40),Z2873,Z2873⟩⟩,⟨⟨(R Z481 u14 14),(R Z4542 u93 93),(R Z481 u14 14),(R Z481 u14 14)⟩,⟨(R Z1410 u92 92),(R Z5366 u93 93),(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨(R u45 Z2299 45),Z5849,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R (R u126 (R Z3207 u110 110) 126) u128 128),Z7457,(R (R u126 (R Z3207 u110 110) 126) u128 128),(R (R u126 (R Z3207 u110 110) 126) u128 128)⟩⟩,⟨⟨(R u26 Z894 26),Z4937,(R u26 Z894 26),(R u26 Z894 26)⟩,⟨Z1625,Z5488,Z1625,Z1625⟩,⟨(R u113 Z2550 113),(R (R Z6492 u64 64) u128 128),(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3551,Z7697,Z3551,Z3551⟩⟩,⟨⟨(R Z1091 u87 87),Z5025,(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨Z1890,(R Z5656 u93 93),Z1890,Z1890⟩,⟨(R u113 Z2719 113),Z6942,(R u113 Z2719 113),(R u113 Z2719 113)⟩,Z3826⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4062,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1112,Z5050,Z1112,Z1112⟩,⟨Z1979,Z5684,Z1979,Z1979⟩,⟨Z2773,Z6983,Z2773,Z2773⟩⟩,⟨⟨(R u65 Z237 65),Z4346,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1245,(R Z5287 u79 79),Z1245,Z1245⟩,⟨(R u43 Z2213 43),Z5773,(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨(R u126 Z2983 126),Z7229,(R u126 Z2983 126),(R u126 Z2983 126)⟩⟩,⟨⟨Z565,Z4592,Z565,Z565⟩,⟨Z1467,Z5414,Z1467,Z1467⟩,⟨(R u45 Z2330 45),Z6072,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3319,Z7541,Z3319,Z3319⟩⟩,⟨⟨Z986,Z4962,Z986,Z986⟩,⟨Z1772,(R Z5529 u87 87),Z1772,Z1772⟩,⟨(R u113 Z2616 113),(R (R Z6712 u64 64) u128 128),(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3671,(R (R Z7790 u64 64) u128 128),Z3671,Z3671⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4104,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1135,(R Z5213 u79 79),Z1135,Z1135⟩,⟨Z2025,(R Z5712 u93 93),Z2025,Z2025⟩,⟨Z2812,(R (R (R Z7026 u40 40) u64 64) u128 128),Z2812,Z2812⟩⟩,⟨⟨(R u8 Z308 8),(R Z4408 u87 87),(R u8 Z308 8),(R u8 Z308 8)⟩,⟨(R u28 (R u26 Z1311 26) 28),(R Z5307 u79 79),(R u28 (R u26 Z1311 26) 28),(R u28 (R u26 Z1311 26) 28)⟩,⟨(R u107 Z2235 107),Z5799,(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨(R u107 Z3037 107),(R (R Z7291 u64 64) u128 128),(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨(R u78 Z702 78),Z4670,(R u78 Z702 78),(R u78 Z702 78)⟩,⟨(R u126 (R u78 Z1565 78) 126),Z5449,(R u126 (R u78 Z1565 78) 126),(R u126 (R u78 Z1565 78) 126)⟩,⟨(R u80 Z2479 80),Z6302,(R u80 Z2479 80),(R u80 Z2479 80)⟩,⟨Z3427,Z7598,Z3427,Z3427⟩⟩,⟨⟨(R u28 Z1003 28),Z4993,(R u28 Z1003 28),(R u28 Z1003 28)⟩,⟨(R u107 Z1830 107),(R Z5547 u87 87),(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨Z2664,Z6824,Z2664,Z2664⟩,⟨Z3716,(R (R Z7832 u64 64) u128 128),Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4220 u79 79),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1155,(R (R Z5247 u79 79) u93 93),Z1155,Z1155⟩,⟨Z2081,(R Z5732 u93 93),Z2081,Z2081⟩,⟨Z2844,Z7110,Z2844,Z2844⟩⟩,⟨⟨(R (R (R u8 Z378 8) u16 16) u40 40),Z4512,(R (R (R u8 Z378 8) u16 16) u40 40),(R (R (R u8 Z378 8) u16 16) u40 40)⟩,⟨(R u26 Z1327 26),(R Z5331 u87 87),(R u26 Z1327 26),(R u26 Z1327 26)⟩,⟨(R u43 Z2251 43),Z5825,(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨(R u45 Z3117 45),Z7429,(R u45 Z3117 45),(R u45 Z3117 45)⟩⟩,⟨⟨(R u80 Z822 80),(R (R Z4923 u79 79) u87 87),(R u80 Z822 80),(R u80 Z822 80)⟩,⟨Z1587,Z5470,Z1587,Z1587⟩,⟨(R u113 Z2517 113),Z6416,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3498,(R (R Z7642 u64 64) u128 128),Z3498,Z3498⟩⟩,⟨⟨Z1034,(R Z5011 u93 93),Z1034,Z1034⟩,⟨Z1875,(R Z5571 u87 87),Z1875,Z1875⟩,⟨Z2680,Z6905,Z2680,Z2680⟩,Z3794⟩⟩,⟨⟨⟨(R Z188 u72 72),Z4268,(R Z188 u72 72),(R Z188 u72 72)⟩,⟨Z1206,(R Z5268 u79 79),Z1206,Z1206⟩,⟨(R u109 (R u107 Z2141 107) 109),Z5754,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨Z2882,(R (R Z7171 u64 64) u128 128),Z2882,Z2882⟩⟩,⟨⟨(R u78 Z496 78),Z4554,(R u78 Z496 78),(R u78 Z496 78)⟩,⟨(R u28 (R u26 Z1416 26) 28),Z5374,(R u28 (R u26 Z1416 26) 28),(R u28 (R u26 Z1416 26) 28)⟩,⟨(R u45 Z2307 45),Z5856,(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨Z3211,(R (R Z7467 u64 64) u128 128),Z3211,Z3211⟩⟩,⟨⟨(R Z931 u90 90),Z4943,(R Z931 u90 90),(R Z931 u90 90)⟩,⟨(R u80 Z1665 80),Z5495,(R u80 Z1665 80),(R u80 Z1665 80)⟩,⟨(R u113 Z2554 113),Z6588,(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3595,(R (R Z7704 u64 64) u128 128),Z3595,Z3595⟩⟩,⟨⟨Z1096,Z5030,Z1096,Z1096⟩,⟨(R u109 Z1924 109),(R Z5660 u93 93),(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨Z2731,Z6959,Z2731,Z2731⟩,Z3854⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3868,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1101,Z5036,Z1101,Z1101⟩,⟨Z1943,Z5666,Z1943,Z1943⟩,⟨Z2757,(R Z6965 u40 40),Z2757,Z2757⟩⟩,⟨⟨Z194,Z4312,Z194,Z194⟩,⟨(R u8 Z1213 8),(R Z5273 u79 79),(R u8 Z1213 8),(R u8 Z1213 8)⟩,⟨Z2178,Z5760,Z2178,Z2178⟩,⟨(R Z2892 u128 128),Z7194,(R Z2892 u128 128),(R Z2892 u128 128)⟩⟩,⟨⟨Z512,Z4564,Z512,Z512⟩,⟨(R u28 Z1423 28),Z5379,(R u28 Z1423 28),(R u28 Z1423 28)⟩,⟨(R u45 Z2312 45),Z5870,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3237,(R (R Z7488 u64 64) u128 128),Z3237,Z3237⟩⟩,⟨⟨Z941,Z4948,Z941,Z941⟩,⟨(R u113 (R u65 Z1720 65) 113),Z5502,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨Z2575,Z6616,Z2575,Z2575⟩,⟨Z3618,(R (R (R Z7722 u40 40) u64 64) u128 128),Z3618,Z3618⟩⟩⟩,⟨⟨⟨Z35,Z4076,Z35,Z35⟩,⟨Z1123,(R (R Z5194 u79 79) u87 87),Z1123,Z1123⟩,⟨(R Z1990 u110 110),Z5697,(R Z1990 u110 110),(R Z1990 u110 110)⟩,⟨(R u126 Z2778 126),Z7002,(R u126 Z2778 126),(R u126 Z2778 126)⟩⟩,⟨⟨(R u8 Z263 8),Z4358,(R u8 Z263 8),(R u8 Z263 8)⟩,⟨(R Z1253 u72 72),(R Z5293 u79 79),(R Z1253 u72 72),(R Z1253 u72 72)⟩,⟨(R u43 Z2223 43),Z5779,(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨Z2999,(R Z7242 u40 40),Z2999,Z2999⟩⟩,⟨⟨(R u80 Z602 80),Z4608,(R u80 Z602 80),(R u80 Z602 80)⟩,⟨Z1488,(R Z5423 u87 87),Z1488,Z1488⟩,⟨(R u45 (R u43 Z2394 43) 45),Z6122,(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,⟨Z3339,Z7570,Z3339,Z3339⟩⟩,⟨⟨Z992,(R Z4969 u87 87),Z992,Z992⟩,⟨Z1780,(R (R Z5535 u87 87) u93 93),Z1780,Z1780⟩,⟨Z2646,Z6736,Z2646,Z2646⟩,⟨Z3680,(R (R Z7802 u64 64) u128 128),Z3680,Z3680⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4118,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1142,(R Z5219 u79 79),Z1142,Z1142⟩,⟨Z2038,(R Z5718 u93 93),Z2038,Z2038⟩,⟨Z2821,Z7042,Z2821,Z2821⟩⟩,⟨⟨(R (R Z348 u72 72) u79 79),(R Z4472 u93 93),(R (R Z348 u72 72) u79 79),(R (R Z348 u72 72) u79 79)⟩,⟨(R u26 Z1316 26),(R Z5316 u93 93),(R u26 Z1316 26),(R u26 Z1316 26)⟩,⟨(R u107 Z2240 107),Z5807,(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨Z3052,Z7406,Z3052,Z3052⟩⟩,⟨⟨(R u80 (R u78 Z711 78) 80),Z4692,(R u80 (R u78 Z711 78) 80),(R u80 (R u78 Z711 78) 80)⟩,⟨Z1576,(R Z5458 u93 93),Z1576,Z1576⟩,⟨(R u113 Z2506 113),Z6320,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3460,Z7608,Z3460,Z3460⟩⟩,⟨⟨Z1008,Z4998,Z1008,Z1008⟩,⟨Z1853,(R Z5554 u87 87),Z1853,Z1853⟩,⟨Z2669,(R (R Z6868 u64 64) u128 128),Z2669,Z2669⟩,⟨Z3758,(R (R (R Z7842 u40 40) u64 64) u128 128),Z3758,Z3758⟩⟩⟩,⟨⟨⟨Z141,(R Z4236 u79 79),Z141,Z141⟩,⟨Z1162,(R Z5254 u79 79),Z1162,Z1162⟩,⟨Z2092,(R Z5738 u93 93),Z2092,Z2092⟩,⟨(R (R Z2864 u40 40) u64 64),Z7137,(R (R Z2864 u40 40) u64 64),(R (R Z2864 u40 40) u64 64)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4524 u93 93),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1398,(R Z5339 u87 87),Z1398,Z1398⟩,⟨(R u107 Z2272 107),Z5832,(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨(R u109 Z3143 109),Z7436,(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z4929 u79 79),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1592,Z5477,Z1592,Z1592⟩,⟨(R u49 Z2525 49),Z6460,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3519,(R (R Z7659 u64 64) u128 128),Z3519,Z3519⟩⟩,⟨⟨(R Z1040 u92 92),Z5017,(R Z1040 u92 92),(R Z1040 u92 92)⟩,⟨Z1882,(R Z5578 u87 87),Z1882,Z1882⟩,⟨(R u49 Z2694 49),Z6914,(R u49 Z2694 49),(R u49 Z2694 49)⟩,Z3811⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3882,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1105,Z5041,Z1105,Z1105⟩,⟨(R Z1967 u40 40),Z5671,(R Z1967 u40 40),(R Z1967 u40 40)⟩,⟨Z2763,Z6971,Z2763,Z2763⟩⟩,⟨⟨(R u65 Z221 65),Z4324,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u8 Z1218 8),(R Z5279 u79 79),(R u8 Z1218 8),(R u8 Z1218 8)⟩,⟨Z2201,Z5764,Z2201,Z2201⟩,⟨Z2942,(R (R Z7214 u64 64) u128 128),Z2942,Z2942⟩⟩,⟨⟨Z533,Z4572,Z533,Z533⟩,⟨(R u28 (R u26 Z1427 26) 28),Z5384,(R u28 (R u26 Z1427 26) 28),(R u28 (R u26 Z1427 26) 28)⟩,⟨(R u109 Z2322 109),(R (R Z6026 u64 64) u128 128),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R Z3258 u128 128),Z7504,(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨Z960,Z4954,Z960,Z960⟩,⟨Z1744,(R (R Z5521 u87 87) u93 93),Z1744,Z1744⟩,⟨(R u113 Z2602 113),(R (R (R Z6672 u40 40) u64 64) u128 128),(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3635,Z7772,Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4084,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1127,(R Z5201 u79 79),Z1127,Z1127⟩,⟨(R Z1995 u110 110),Z5702,(R Z1995 u110 110),(R Z1995 u110 110)⟩,⟨Z2795,Z7007,Z2795,Z2795⟩⟩,⟨⟨(R u78 Z290 78),(R (R Z4380 u87 87) u93 93),(R u78 Z290 78),(R u78 Z290 78)⟩,⟨(R (R Z1301 u90 90) u93 93),(R Z5298 u79 79),(R (R Z1301 u90 90) u93 93),(R (R Z1301 u90 90) u93 93)⟩,⟨(R u107 Z2227 107),Z5785,(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨(R u43 Z3015 43),Z7263,(R u43 Z3015 43),(R u43 Z3015 43)⟩⟩,⟨⟨Z618,Z4628,Z618,Z618⟩,⟨(R u26 Z1520 26),(R Z5427 u87 87),(R u26 Z1520 26),(R u26 Z1520 26)⟩,⟨(R u109 (R u107 Z2420 107) 109),Z6186,(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,⟨Z3378,(R (R Z7577 u64 64) u128 128),Z3378,Z3378⟩⟩,⟨⟨Z996,(R Z4973 u87 87),Z996,Z996⟩,⟨(R u43 Z1789 43),(R (R Z5539 u87 87) u93 93),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨Z2651,Z6779,Z2651,Z2651⟩,⟨Z3686,(R (R Z7814 u64 64) u128 128),Z3686,Z3686⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z4200 u79 79) u87 87),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1147,(R (R Z5225 u79 79) u87 87),Z1147,Z1147⟩,⟨Z2046,(R Z5722 u93 93),Z2046,Z2046⟩,⟨(R Z2835 u87 87),Z7074,(R Z2835 u87 87),(R Z2835 u87 87)⟩⟩,⟨⟨(R (R Z352 u79 79) u87 87),Z4484,(R (R Z352 u79 79) u87 87),(R (R Z352 u79 79) u87 87)⟩,⟨(R u28 (R u26 Z1320 26) 28),Z5322,(R u28 (R u26 Z1320 26) 28),(R u28 (R u26 Z1320 26) 28)⟩,⟨(R u43 Z2244 43),Z5815,(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨(R Z3099 u128 128),Z7415,(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩,⟨⟨(R Z747 u16 16),Z4700,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1580,(R Z5463 u93 93),Z1580,Z1580⟩,⟨(R u113 Z2510 113),Z6336,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3465,(R Z7619 u40 40),Z3465,Z3465⟩⟩,⟨⟨Z1019,(R Z5003 u93 93),Z1019,Z1019⟩,⟨(R Z1863 u40 40),(R Z5560 u87 87),(R Z1863 u40 40),(R Z1863 u40 40)⟩,⟨Z2673,(R (R Z6880 u64 64) u128 128),Z2673,Z2673⟩,⟨Z3762,(R (R Z7850 u64 64) u128 128),Z3762,Z3762⟩⟩⟩,⟨⟨⟨Z165,(R Z4244 u79 79),Z165,Z165⟩,⟨Z1166,(R (R Z5259 u79 79) u93 93),Z1166,Z1166⟩,⟨(R Z2099 u72 72),(R Z5743 u93 93),(R Z2099 u72 72),(R Z2099 u72 72)⟩,⟨Z2869,(R (R Z7151 u64 64) u128 128),Z2869,Z2869⟩⟩,⟨⟨Z459,(R Z4536 u93 93),Z459,Z459⟩,⟨(R Z1407 u92 92),(R Z5363 u93 93),(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨(R u107 Z2276 107),Z5842,(R u107 Z2276 107),(R u107 Z2276 107)⟩,⟨(R u126 Z3193 126),(R (R Z7443 u64 64) u128 128),(R u126 Z3193 126),(R u126 Z3193 126)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z4933 u79 79),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R (R Z1621 u79 79) u93 93),Z5483,(R (R Z1621 u79 79) u93 93),(R (R Z1621 u79 79) u93 93)⟩,⟨(R u49 Z2530 49),Z6480,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3538,(R (R Z7684 u64 64) u128 128),Z3538,Z3538⟩⟩,⟨⟨Z1078,Z5022,Z1078,Z1078⟩,⟨Z1887,(R Z5585 u87 87),Z1887,Z1887⟩,⟨(R u113 Z2713 113),Z6935,(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z3818⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3886,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1109,Z5046,Z1109,Z1109⟩,⟨Z1973,Z5681,Z1973,Z1973⟩,⟨Z2770,Z6978,Z2770,Z2770⟩⟩,⟨⟨(R u65 Z231 65),Z4332,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1238,(R Z5284 u79 79),Z1238,Z1238⟩,⟨(R Z2206 u110 110),Z5769,(R Z2206 u110 110),(R Z2206 u110 110)⟩,⟨(R u126 Z2973 126),Z7223,(R u126 Z2973 126),(R u126 Z2973 126)⟩⟩,⟨⟨(R u107 Z554 107),Z4580,(R u107 Z554 107),(R u107 Z554 107)⟩,⟨(R u28 Z1431 28),Z5399,(R u28 Z1431 28),(R u28 Z1431 28)⟩,⟨(R u109 Z2326 109),Z6054,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3263,Z7517,Z3263,Z3263⟩⟩,⟨⟨(R Z983 u87 87),Z4959,(R Z983 u87 87),(R Z983 u87 87)⟩,⟨Z1768,(R Z5526 u87 87),Z1768,Z1768⟩,⟨(R u113 Z2612 113),(R (R Z6700 u64 64) u128 128),(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3653,(R Z7782 u40 40),Z3653,Z3653⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4096,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1132,(R Z5210 u79 79),Z1132,Z1132⟩,⟨(R Z2020 u40 40),(R Z5709 u93 93),(R Z2020 u40 40),(R Z2020 u40 40)⟩,⟨Z2809,(R (R Z7015 u64 64) u128 128),Z2809,Z2809⟩⟩,⟨⟨Z300,(R Z4392 u87 87),Z300,Z300⟩,⟨(R u28 (R u26 Z1308 26) 28),(R Z5303 u79 79),(R u28 (R u26 Z1308 26) 28),(R u28 (R u26 Z1308 26) 28)⟩,⟨(R u107 Z2232 107),Z5791,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R u107 Z3031 107),(R (R (R Z7282 u40 40) u64 64) u128 128),(R u107 Z3031 107),(R u107 Z3031 107)⟩⟩,⟨⟨(R u80 (R u78 Z698 78) 80),Z4652,(R u80 (R u78 Z698 78) 80),(R u80 (R u78 Z698 78) 80)⟩,⟨(R u78 Z1559 78),Z5444,(R u78 Z1559 78),(R u78 Z1559 78)⟩,⟨(R (R Z2458 u16 16) u64 64),(R (R Z6230 u64 64) u128 128),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨Z3395,Z7584,Z3395,Z3395⟩⟩,⟨⟨(R u28 Z1000 28),(R Z4978 u87 87),(R u28 Z1000 28),(R u28 Z1000 28)⟩,⟨(R u107 Z1819 107),(R Z5544 u87 87),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨Z2661,Z6794,Z2661,Z2661⟩,⟨Z3710,(R Z7819 u40 40),Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z4212 u79 79) u93 93),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1152,(R (R Z5231 u79 79) u87 87),Z1152,Z1152⟩,⟨Z2077,(R Z5728 u93 93),Z2077,Z2077⟩,⟨(R Z2839 u87 87),(R (R Z7094 u64 64) u128 128),(R Z2839 u87 87),(R Z2839 u87 87)⟩⟩,⟨⟨(R u8 Z365 8),Z4498,(R u8 Z365 8),(R u8 Z365 8)⟩,⟨(R u26 Z1324 26),(R Z5328 u87 87),(R u26 Z1324 26),(R u26 Z1324 26)⟩,⟨(R u43 Z2248 43),Z5822,(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨(R (R Z3103 u92 92) u128 128),(R (R Z7422 u64 64) u128 128),(R (R Z3103 u92 92) u128 128),(R (R Z3103 u92 92) u128 128)⟩⟩,⟨⟨(R u80 (R u78 Z815 78) 80),Z4728,(R u80 (R u78 Z815 78) 80),(R u80 (R u78 Z815 78) 80)⟩,⟨Z1584,Z5467,Z1584,Z1584⟩,⟨(R u113 Z2514 113),(R (R Z6400 u64 64) u128 128),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3491,Z7634,Z3491,Z3491⟩⟩,⟨⟨Z1027,(R Z5007 u93 93),Z1027,Z1027⟩,⟨Z1870,(R Z5566 u87 87),Z1870,Z1870⟩,⟨Z2677,(R (R Z6900 u64 64) u128 128),Z2677,Z2677⟩,Z3767⟩⟩,⟨⟨⟨Z181,Z4256,Z181,Z181⟩,⟨Z1201,(R (R Z5264 u79 79) u93 93),Z1201,Z1201⟩,⟨(R u109 (R u107 Z2129 107) 109),(R Z5749 u93 93),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨Z2876,(R (R (R Z7162 u40 40) u64 64) u128 128),Z2876,Z2876⟩⟩,⟨⟨(R u78 Z486 78),(R Z4544 u93 93),(R u78 Z486 78),(R u78 Z486 78)⟩,⟨(R Z1411 u92 92),(R Z5369 u93 93),(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨(R u45 Z2300 45),Z5851,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R (R u126 (R Z3208 u110 110) 126) u128 128),Z7459,(R (R u126 (R Z3208 u110 110) 126) u128 128),(R (R u126 (R Z3208 u110 110) 126) u128 128)⟩⟩,⟨⟨Z906,(R Z4938 u87 87),Z906,Z906⟩,⟨(R (R Z1649 u16 16) u64 64),Z5491,(R (R Z1649 u16 16) u64 64),(R (R Z1649 u16 16) u64 64)⟩,⟨(R u113 Z2551 113),Z6502,(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3589,Z7698,Z3589,Z3589⟩⟩,⟨⟨(R Z1093 u93 93),Z5026,(R Z1093 u93 93),(R Z1093 u93 93)⟩,⟨(R u45 Z1892 45),(R Z5657 u93 93),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R u113 Z2720 113),Z6944,(R u113 Z2720 113),(R u113 Z2720 113)⟩,Z3829⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4064,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1113,Z5051,Z1113,Z1113⟩,⟨Z1981,Z5686,Z1981,Z1981⟩,⟨(R u126 Z2774 126),Z6984,(R u126 Z2774 126),(R u126 Z2774 126)⟩⟩,⟨⟨(R u65 Z239 65),Z4348,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R (R Z1248 u72 72) u87 87),(R Z5288 u79 79),(R (R Z1248 u72 72) u87 87),(R (R Z1248 u72 72) u87 87)⟩,⟨(R u43 Z2214 43),Z5774,(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨(R u126 Z2984 126),Z7234,(R u126 Z2984 126),(R u126 Z2984 126)⟩⟩,⟨⟨(R u28 Z579 28),Z4594,(R u28 Z579 28),(R u28 Z579 28)⟩,⟨Z1468,Z5416,Z1468,Z1468⟩,⟨(R u45 Z2331 45),Z6088,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3322,(R (R Z7565 u64 64) u128 128),Z3322,Z3322⟩⟩,⟨⟨(R Z988 u87 87),Z4963,(R Z988 u87 87),(R Z988 u87 87)⟩,⟨Z1774,(R Z5531 u87 87),Z1774,Z1774⟩,⟨(R u113 Z2617 113),Z6714,(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3672,(R (R Z7793 u64 64) u128 128),Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4106,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1136,(R Z5215 u79 79),Z1136,Z1136⟩,⟨Z2026,(R Z5713 u93 93),Z2026,Z2026⟩,⟨Z2815,(R (R Z7030 u64 64) u128 128),Z2815,Z2815⟩⟩,⟨⟨(R u8 Z309 8),(R Z4410 u87 87),(R u8 Z309 8),(R u8 Z309 8)⟩,⟨(R u26 Z1312 26),(R Z5309 u79 79),(R u26 Z1312 26),(R u26 Z1312 26)⟩,⟨(R u107 Z2236 107),Z5801,(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨(R u107 Z3041 107),(R (R Z7292 u64 64) u128 128),(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨(R u78 Z703 78),Z4672,(R u78 Z703 78),(R u78 Z703 78)⟩,⟨Z1572,Z5451,Z1572,Z1572⟩,⟨(R (R Z2482 u110 110) u128 128),Z6304,(R (R Z2482 u110 110) u128 128),(R (R Z2482 u110 110) u128 128)⟩,⟨Z3432,(R Z7599 u40 40),Z3432,Z3432⟩⟩,⟨⟨(R u28 Z1004 28),Z4994,(R u28 Z1004 28),(R u28 Z1004 28)⟩,⟨Z1833,(R Z5548 u87 87),Z1833,Z1833⟩,⟨Z2665,(R (R Z6828 u64 64) u128 128),Z2665,Z2665⟩,⟨Z3719,(R Z7833 u40 40),Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4224 u79 79),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1156,(R Z5248 u79 79),Z1156,Z1156⟩,⟨Z2083,(R Z5733 u93 93),Z2083,Z2083⟩,⟨Z2847,(R Z7112 u40 40),Z2847,Z2847⟩⟩,⟨⟨(R (R (R u8 Z379 8) u16 16) u40 40),(R Z4514 u93 93),(R (R (R u8 Z379 8) u16 16) u40 40),(R (R (R u8 Z379 8) u16 16) u40 40)⟩,⟨Z1360,(R Z5333 u87 87),Z1360,Z1360⟩,⟨(R u43 Z2252 43),Z5827,(R u43 Z2252 43),(R u43 Z2252 43)⟩,⟨(R u45 Z3121 45),Z7430,(R u45 Z3121 45),(R u45 Z3121 45)⟩⟩,⟨⟨(R u80 (R (R Z828 u72 72) u79 79) 80),(R Z4925 u79 79),(R u80 (R (R Z828 u72 72) u79 79) 80),(R u80 (R (R Z828 u72 72) u79 79) 80)⟩,⟨Z1588,Z5472,Z1588,Z1588⟩,⟨(R u113 Z2518 113),(R Z6428 u40 40),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3500,Z7653,Z3500,Z3500⟩⟩,⟨⟨(R Z1036 u92 92),Z5012,(R Z1036 u92 92),(R Z1036 u92 92)⟩,⟨Z1876,(R Z5572 u87 87),Z1876,Z1876⟩,⟨Z2681,Z6908,Z2681,Z2681⟩,Z3795⟩⟩,⟨⟨⟨(R Z189 u72 72),(R Z4270 u93 93),(R Z189 u72 72),(R Z189 u72 72)⟩,⟨(R u8 Z1207 8),(R Z5269 u79 79),(R u8 Z1207 8),(R u8 Z1207 8)⟩,⟨Z2155,Z5755,Z2155,Z2155⟩,⟨Z2885,Z7189,Z2885,Z2885⟩⟩,⟨⟨(R u78 Z498 78),Z4556,(R u78 Z498 78),(R u78 Z498 78)⟩,⟨(R u28 (R u26 Z1417 26) 28),Z5375,(R u28 (R u26 Z1417 26) 28),(R u28 (R u26 Z1417 26) 28)⟩,⟨(R u45 Z2308 45),Z5857,(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨(R Z3232 u64 64),(R Z7475 u40 40),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨Z932,Z4944,Z932,Z932⟩,⟨(R (R Z1673 u92 92) u128 128),Z5496,(R (R Z1673 u92 92) u128 128),(R (R Z1673 u92 92) u128 128)⟩,⟨(R u113 Z2555 113),(R (R Z6597 u64 64) u128 128),(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3596,Z7705,Z3596,Z3596⟩⟩,⟨⟨Z1097,Z5031,Z1097,Z1097⟩,⟨(R u109 Z1930 109),(R Z5662 u93 93),(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨Z2734,Z6960,Z2734,Z2734⟩,Z3859⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3875,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1102,Z5037,Z1102,Z1102⟩,⟨Z1962,Z5667,Z1962,Z1962⟩,⟨(R Z2759 u62 62),Z6967,(R Z2759 u62 62),(R Z2759 u62 62)⟩⟩,⟨⟨(R u1 Z195 1),(R Z4314 u87 87),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u8 Z1215 8),(R Z5274 u79 79),(R u8 Z1215 8),(R u8 Z1215 8)⟩,⟨Z2179,Z5761,Z2179,Z2179⟩,⟨(R u113 Z2921 113),(R Z7196 u40 40),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u43 Z519 43),Z4566,(R u43 Z519 43),(R u43 Z519 43)⟩,⟨(R u28 (R u26 Z1424 26) 28),Z5381,(R u28 (R u26 Z1424 26) 28),(R u28 (R u26 Z1424 26) 28)⟩,⟨(R u109 Z2319 109),Z5972,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3250,Z7490,Z3250,Z3250⟩⟩,⟨⟨Z957,Z4949,Z957,Z957⟩,⟨(R u113 (R u65 Z1723 65) 113),Z5503,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u49 Z2576 49),(R Z6664 u40 40),(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3619,(R (R Z7729 u64 64) u128 128),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4078 u93 93),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1124,(R (R Z5197 u79 79) u93 93),Z1124,Z1124⟩,⟨(R Z1991 u110 110),Z5698,(R Z1991 u110 110),(R Z1991 u110 110)⟩,⟨(R u126 Z2780 126),(R Z7003 u40 40),(R u126 Z2780 126),(R u126 Z2780 126)⟩⟩,⟨⟨(R Z272 u14 14),(R Z4374 u87 87),(R Z272 u14 14),(R Z272 u14 14)⟩,⟨Z1254,(R Z5294 u79 79),Z1254,Z1254⟩,⟨(R u43 Z2224 43),Z5780,(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨(R u43 Z3005 43),Z7246,(R u43 Z3005 43),(R u43 Z3005 43)⟩⟩,⟨⟨(R u80 Z604 80),Z4610,(R u80 Z604 80),(R u80 Z604 80)⟩,⟨Z1489,(R Z5424 u87 87),Z1489,Z1489⟩,⟨(R u45 (R u43 Z2395 43) 45),(R Z6148 u40 40),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,⟨Z3359,Z7571,Z3359,Z3359⟩⟩,⟨⟨Z993,(R Z4970 u87 87),Z993,Z993⟩,⟨Z1781,(R (R Z5536 u87 87) u93 93),Z1781,Z1781⟩,⟨Z2647,(R Z6742 u40 40),Z2647,Z2647⟩,⟨Z3682,(R Z7803 u40 40),Z3682,Z3682⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4120,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1143,(R Z5221 u79 79),Z1143,Z1143⟩,⟨Z2041,(R Z5719 u93 93),Z2041,Z2041⟩,⟨Z2827,Z7044,Z2827,Z2827⟩⟩,⟨⟨(R (R Z349 u72 72) u87 87),Z4474,(R (R Z349 u72 72) u87 87),(R (R Z349 u72 72) u87 87)⟩,⟨(R u26 Z1317 26),Z5317,(R u26 Z1317 26),(R u26 Z1317 26)⟩,⟨(R u107 Z2241 107),Z5808,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R u28 Z3067 28),Z7411,(R u28 Z3067 28),(R u28 Z3067 28)⟩⟩,⟨⟨(R u78 Z714 78),Z4694,(R u78 Z714 78),(R u78 Z714 78)⟩,⟨Z1577,(R Z5459 u93 93),Z1577,Z1577⟩,⟨(R u113 Z2507 113),(R Z6326 u40 40),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3462,(R (R Z7611 u64 64) u128 128),Z3462,Z3462⟩⟩,⟨⟨(R u28 Z1009 28),Z4999,(R u28 Z1009 28),(R u28 Z1009 28)⟩,⟨(R Z1858 u40 40),(R Z5556 u87 87),(R Z1858 u40 40),(R Z1858 u40 40)⟩,⟨Z2670,(R Z6870 u40 40),Z2670,Z2670⟩,⟨Z3759,(R (R Z7845 u64 64) u128 128),Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u8 Z158 8),(R Z4238 u79 79),(R u8 Z158 8),(R u8 Z158 8)⟩,⟨Z1163,(R Z5255 u79 79),Z1163,Z1163⟩,⟨Z2096,(R Z5739 u93 93),Z2096,Z2096⟩,⟨(R (R Z2865 u40 40) u64 64),Z7138,(R (R Z2865 u40 40) u64 64),(R (R Z2865 u40 40) u64 64)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4526 u93 93),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1399,(R Z5352 u93 93),Z1399,Z1399⟩,⟨(R u107 Z2273 107),Z5836,(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨(R u109 Z3145 109),(R Z7438 u40 40),(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z4930 u79 79),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1605,Z5478,Z1605,Z1605⟩,⟨(R u49 Z2526 49),Z6464,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3521,(R (R Z7666 u64 64) u128 128),Z3521,Z3521⟩⟩,⟨⟨(R Z1041 u92 92),Z5018,(R Z1041 u92 92),(R Z1041 u92 92)⟩,⟨Z1884,(R Z5580 u87 87),Z1884,Z1884⟩,⟨(R u49 Z2700 49),(R (R Z6916 u64 64) u128 128),(R u49 Z2700 49),(R u49 Z2700 49)⟩,Z3813⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3883,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1106,Z5042,Z1106,Z1106⟩,⟨(R Z1969 u40 40),Z5677,(R Z1969 u40 40),(R Z1969 u40 40)⟩,⟨Z2764,Z6973,Z2764,Z2764⟩⟩,⟨⟨(R u65 Z225 65),(R Z4326 u93 93),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u8 Z1220 8),(R Z5280 u79 79),(R u8 Z1220 8),(R u8 Z1220 8)⟩,⟨(R Z2202 u110 110),Z5765,(R Z2202 u110 110),(R Z2202 u110 110)⟩,⟨Z2946,Z7215,Z2946,Z2946⟩⟩,⟨⟨(R u107 Z542 107),Z4574,(R u107 Z542 107),(R u107 Z542 107)⟩,⟨(R u28 (R u26 Z1428 26) 28),Z5385,(R u28 (R u26 Z1428 26) 28),(R u28 (R u26 Z1428 26) 28)⟩,⟨(R u109 Z2323 109),Z6034,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R Z3260 u128 128),Z7507,(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩,⟨⟨Z970,(R Z4955 u93 93),Z970,Z970⟩,⟨Z1754,(R Z5522 u87 87),Z1754,Z1754⟩,⟨(R u113 Z2603 113),(R (R Z6688 u64 64) u128 128),(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3639,Z7774,Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4088,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1128,(R Z5205 u79 79),Z1128,Z1128⟩,⟨Z1996,Z5704,Z1996,Z1996⟩,⟨Z2796,(R (R Z7008 u64 64) u128 128),Z2796,Z2796⟩⟩,⟨⟨(R u78 Z291 78),(R Z4382 u87 87),(R u78 Z291 78),(R u78 Z291 78)⟩,⟨(R (R Z1302 u90 90) u93 93),(R Z5299 u79 79),(R (R Z1302 u90 90) u93 93),(R (R Z1302 u90 90) u93 93)⟩,⟨(R u107 Z2228 107),Z5787,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R u43 Z3016 43),(R (R Z7264 u64 64) u128 128),(R u43 Z3016 43),(R u43 Z3016 43)⟩⟩,⟨⟨(R u45 Z634 45),Z4632,(R u45 Z634 45),(R u45 Z634 45)⟩,⟨Z1521,(R Z5428 u87 87),Z1521,Z1521⟩,⟨Z2435,Z6188,Z2435,Z2435⟩,⟨Z3380,Z7579,Z3380,Z3380⟩⟩,⟨⟨(R u28 Z997 28),(R Z4974 u87 87),(R u28 Z997 28),(R u28 Z997 28)⟩,⟨(R u43 Z1792 43),(R (R Z5541 u87 87) u93 93),(R u43 Z1792 43),(R u43 Z1792 43)⟩,⟨Z2652,Z6781,Z2652,Z2652⟩,⟨Z3688,(R (R Z7816 u64 64) u128 128),Z3688,Z3688⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z4206 u79 79),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1149,(R (R Z5226 u79 79) u87 87),Z1149,Z1149⟩,⟨Z2047,(R Z5724 u93 93),Z2047,Z2047⟩,⟨(R Z2836 u87 87),(R (R Z7081 u64 64) u128 128),(R Z2836 u87 87),(R Z2836 u87 87)⟩⟩,⟨⟨(R u8 Z354 8),Z4488,(R u8 Z354 8),(R u8 Z354 8)⟩,⟨(R u28 (R u26 Z1321 26) 28),Z5323,(R u28 (R u26 Z1321 26) 28),(R u28 (R u26 Z1321 26) 28)⟩,⟨(R u43 Z2245 43),Z5817,(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨(R (R Z3100 u92 92) u128 128),(R Z7417 u40 40),(R (R Z3100 u92 92) u128 128),(R (R Z3100 u92 92) u128 128)⟩⟩,⟨⟨(R Z748 u16 16),Z4708,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1581,Z5464,Z1581,Z1581⟩,⟨(R u113 Z2511 113),(R (R Z6346 u64 64) u128 128),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3467,(R (R (R Z7622 u40 40) u64 64) u128 128),Z3467,Z3467⟩⟩,⟨⟨Z1021,(R Z5004 u93 93),Z1021,Z1021⟩,⟨Z1864,(R Z5561 u87 87),Z1864,Z1864⟩,⟨Z2674,(R (R Z6882 u64 64) u128 128),Z2674,Z2674⟩,⟨Z3763,(R (R Z7851 u64 64) u128 128),Z3763,Z3763⟩⟩⟩,⟨⟨⟨Z175,(R Z4250 u79 79),Z175,Z175⟩,⟨Z1167,(R (R Z5260 u79 79) u93 93),Z1167,Z1167⟩,⟨(R Z2100 u72 72),(R Z5744 u93 93),(R Z2100 u72 72),(R Z2100 u72 72)⟩,⟨Z2870,(R Z7152 u40 40),Z2870,Z2870⟩⟩,⟨⟨(R u26 Z469 26),(R Z4538 u93 93),(R u26 Z469 26),(R u26 Z469 26)⟩,⟨(R Z1408 u92 92),(R Z5364 u93 93),(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨(R u107 Z2277 107),Z5844,(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨(R u126 Z3202 126),Z7453,(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z4934 u79 79),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R (R (R Z1622 u79 79) u87 87) u93 93),Z5485,(R (R (R Z1622 u79 79) u87 87) u93 93),(R (R (R Z1622 u79 79) u87 87) u93 93)⟩,⟨(R u49 Z2532 49),Z6486,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3540,(R (R Z7686 u64 64) u128 128),Z3540,Z3540⟩⟩,⟨⟨(R (R Z1089 u87 87) u93 93),Z5023,(R (R Z1089 u87 87) u93 93),(R (R Z1089 u87 87) u93 93)⟩,⟨Z1888,(R Z5653 u93 93),Z1888,Z1888⟩,⟨(R u113 Z2714 113),Z6937,(R u113 Z2714 113),(R u113 Z2714 113)⟩,Z3823⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4054 u79 79),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1110,Z5047,Z1110,Z1110⟩,⟨Z1975,Z5682,Z1975,Z1975⟩,⟨(R u126 Z2771 126),Z6980,(R u126 Z2771 126),(R u126 Z2771 126)⟩⟩,⟨⟨(R u65 Z232 65),Z4334,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1240,(R Z5285 u79 79),Z1240,Z1240⟩,⟨(R u43 Z2210 43),Z5770,(R u43 Z2210 43),(R u43 Z2210 43)⟩,⟨Z2975,(R (R Z7226 u64 64) u128 128),Z2975,Z2975⟩⟩,⟨⟨(R u107 Z558 107),Z4586,(R u107 Z558 107),(R u107 Z558 107)⟩,⟨(R u28 Z1432 28),Z5402,(R u28 Z1432 28),(R u28 Z1432 28)⟩,⟨(R u109 Z2327 109),Z6068,(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨Z3317,Z7531,Z3317,Z3317⟩⟩,⟨⟨(R Z984 u87 87),Z4960,(R Z984 u87 87),(R Z984 u87 87)⟩,⟨Z1769,(R Z5527 u87 87),Z1769,Z1769⟩,⟨(R u113 Z2613 113),(R (R Z6708 u64 64) u128 128),(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3654,(R Z7783 u40 40),Z3654,Z3654⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4100,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1133,(R (R Z5211 u79 79) u93 93),Z1133,Z1133⟩,⟨(R Z2021 u40 40),(R Z5710 u93 93),(R Z2021 u40 40),(R Z2021 u40 40)⟩,⟨Z2810,(R Z7023 u40 40),Z2810,Z2810⟩⟩,⟨⟨(R u8 Z304 8),(R Z4400 u87 87),(R u8 Z304 8),(R u8 Z304 8)⟩,⟨(R u28 (R u26 Z1309 26) 28),(R Z5304 u79 79),(R u28 (R u26 Z1309 26) 28),(R u28 (R u26 Z1309 26) 28)⟩,⟨(R u107 Z2233 107),Z5796,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R u107 Z3033 107),(R (R Z7286 u64 64) u128 128),(R u107 Z3033 107),(R u107 Z3033 107)⟩⟩,⟨⟨(R u80 (R u78 Z699 78) 80),Z4656,(R u80 (R u78 Z699 78) 80),(R u80 (R u78 Z699 78) 80)⟩,⟨(R u126 Z1560 126),Z5446,(R u126 Z1560 126),(R u126 Z1560 126)⟩,⟨(R (R (R Z2459 u16 16) u40 40) u64 64),Z6296,(R (R (R Z2459 u16 16) u40 40) u64 64),(R (R (R Z2459 u16 16) u40 40) u64 64)⟩,⟨Z3399,(R (R Z7587 u64 64) u128 128),Z3399,Z3399⟩⟩,⟨⟨Z1001,(R Z4991 u93 93),Z1001,Z1001⟩,⟨(R u107 Z1827 107),(R Z5545 u87 87),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨Z2662,Z6801,Z2662,Z2662⟩,⟨Z3712,(R (R (R Z7822 u40 40) u64 64) u128 128),Z3712,Z3712⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4214 u79 79),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1153,(R (R Z5232 u79 79) u87 87),Z1153,Z1153⟩,⟨Z2078,(R Z5729 u93 93),Z2078,Z2078⟩,⟨Z2840,Z7095,Z2840,Z2840⟩⟩,⟨⟨(R (R (R u8 Z375 8) u16 16) u40 40),Z4502,(R (R (R u8 Z375 8) u16 16) u40 40),(R (R (R u8 Z375 8) u16 16) u40 40)⟩,⟨(R u26 Z1325 26),(R (R Z5329 u87 87) u93 93),(R u26 Z1325 26),(R u26 Z1325 26)⟩,⟨(R u43 Z2249 43),Z5823,(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨(R (R Z3104 u92 92) u128 128),Z7423,(R (R Z3104 u92 92) u128 128),(R (R Z3104 u92 92) u128 128)⟩⟩,⟨⟨(R u80 (R u78 Z816 78) 80),(R Z4921 u79 79),(R u80 (R u78 Z816 78) 80),(R u80 (R u78 Z816 78) 80)⟩,⟨Z1585,Z5468,Z1585,Z1585⟩,⟨(R u113 Z2515 113),Z6402,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3495,Z7635,Z3495,Z3495⟩⟩,⟨⟨Z1028,(R Z5008 u93 93),Z1028,Z1028⟩,⟨Z1873,(R Z5568 u87 87),Z1873,Z1873⟩,⟨Z2678,Z6902,Z2678,Z2678⟩,Z3769⟩⟩,⟨⟨⟨Z182,(R Z4258 u87 87),Z182,Z182⟩,⟨Z1203,(R (R Z5265 u79 79) u93 93),Z1203,Z1203⟩,⟨(R u109 (R u107 Z2139 107) 109),(R Z5751 u93 93),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨Z2878,(R (R Z7166 u64 64) u128 128),Z2878,Z2878⟩⟩,⟨⟨Z489,(R Z4550 u93 93),Z489,Z489⟩,⟨Z1412,(R Z5372 u93 93),Z1412,Z1412⟩,⟨(R u45 Z2301 45),Z5853,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R u126 (R Z3209 u110 110) 126),(R (R Z7460 u64 64) u128 128),(R u126 (R Z3209 u110 110) 126),(R u126 (R Z3209 u110 110) 126)⟩⟩,⟨⟨Z921,(R Z4941 u93 93),Z921,Z921⟩,⟨(R u80 Z1654 80),Z5493,(R u80 Z1654 80),(R u80 Z1654 80)⟩,⟨(R u113 Z2552 113),(R Z6580 u40 40),(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3591,Z7700,Z3591,Z3591⟩⟩,⟨⟨(R (R Z1094 u87 87) u93 93),Z5028,(R (R Z1094 u87 87) u93 93),(R (R Z1094 u87 87) u93 93)⟩,⟨(R u45 Z1899 45),(R Z5658 u93 93),(R u45 Z1899 45),(R u45 Z1899 45)⟩,⟨(R u113 Z2725 113),(R (R Z6945 u64 64) u128 128),(R u113 Z2725 113),(R u113 Z2725 113)⟩,Z3830⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4066 u87 87),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1114,Z5053,Z1114,Z1114⟩,⟨Z1982,Z5692,Z1982,Z1982⟩,⟨(R u126 Z2775 126),Z6988,(R u126 Z2775 126),(R u126 Z2775 126)⟩⟩,⟨⟨Z244,Z4350,Z244,Z244⟩,⟨(R (R Z1250 u72 72) u87 87),(R Z5289 u79 79),(R (R Z1250 u72 72) u87 87),(R (R Z1250 u72 72) u87 87)⟩,⟨(R u43 Z2216 43),Z5775,(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨Z2986,(R (R Z7237 u64 64) u128 128),Z2986,Z2986⟩⟩,⟨⟨(R Z587 u16 16),Z4598,(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1471,(R Z5419 u87 87),Z1471,Z1471⟩,⟨(R u45 Z2334 45),Z6094,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3323,(R (R Z7566 u64 64) u128 128),Z3323,Z3323⟩⟩,⟨⟨Z989,Z4965,Z989,Z989⟩,⟨Z1775,(R (R Z5532 u87 87) u93 93),Z1775,Z1775⟩,⟨Z2626,Z6724,Z2626,Z2626⟩,⟨Z3675,(R (R Z7795 u64 64) u128 128),Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4108,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1137,(R Z5216 u79 79),Z1137,Z1137⟩,⟨Z2028,(R Z5714 u93 93),Z2028,Z2028⟩,⟨Z2816,(R (R Z7033 u64 64) u128 128),Z2816,Z2816⟩⟩,⟨⟨(R u8 Z310 8),(R Z4412 u87 87),(R u8 Z310 8),(R u8 Z310 8)⟩,⟨(R u26 Z1313 26),(R Z5311 u79 79),(R u26 Z1313 26),(R u26 Z1313 26)⟩,⟨(R u107 Z2237 107),Z5802,(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨(R u107 Z3042 107),Z7399,(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨(R u78 Z705 78),Z4676,(R u78 Z705 78),(R u78 Z705 78)⟩,⟨Z1573,Z5453,Z1573,Z1573⟩,⟨(R u49 Z2490 49),Z6314,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3433,Z7601,Z3433,Z3433⟩⟩,⟨⟨Z1005,Z4995,Z1005,Z1005⟩,⟨Z1837,(R Z5550 u87 87),Z1837,Z1837⟩,⟨Z2666,(R (R Z6838 u64 64) u128 128),Z2666,Z2666⟩,⟨Z3733,(R Z7834 u40 40),Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4228 u79 79),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1159,(R Z5249 u79 79),Z1159,Z1159⟩,⟨Z2086,(R Z5734 u93 93),Z2086,Z2086⟩,⟨Z2853,(R (R Z7117 u64 64) u128 128),Z2853,Z2853⟩⟩,⟨⟨Z406,(R Z4516 u93 93),Z406,Z406⟩,⟨(R u28 Z1362 28),(R Z5335 u87 87),(R u28 Z1362 28),(R u28 Z1362 28)⟩,⟨(R u107 Z2269 107),Z5828,(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨(R u126 (R u109 Z3134 109) 126),Z7432,(R u126 (R u109 Z3134 109) 126),(R u126 (R u109 Z3134 109) 126)⟩⟩,⟨⟨Z830,(R (R Z4926 u79 79) u93 93),Z830,Z830⟩,⟨Z1589,Z5473,Z1589,Z1589⟩,⟨(R u113 Z2519 113),(R (R Z6446 u64 64) u128 128),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3501,(R Z7654 u40 40),Z3501,Z3501⟩⟩,⟨⟨(R Z1037 u92 92),Z5013,(R Z1037 u92 92),(R Z1037 u92 92)⟩,⟨Z1877,(R Z5574 u87 87),Z1877,Z1877⟩,⟨(R u49 Z2682 49),Z6909,(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z3799⟩⟩,⟨⟨⟨(R Z190 u72 72),Z4276,(R Z190 u72 72),(R Z190 u72 72)⟩,⟨(R u8 Z1209 8),(R Z5270 u79 79),(R u8 Z1209 8),(R u8 Z1209 8)⟩,⟨Z2175,Z5756,Z2175,Z2175⟩,⟨(R Z2888 u128 128),Z7190,(R Z2888 u128 128),(R Z2888 u128 128)⟩⟩,⟨⟨Z500,Z4558,Z500,Z500⟩,⟨(R u28 Z1419 28),Z5376,(R u28 Z1419 28),(R u28 Z1419 28)⟩,⟨(R u45 Z2309 45),Z5863,(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨(R Z3234 u64 64),(R (R (R Z7478 u40 40) u64 64) u128 128),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R Z933 u90 90),Z4945,(R Z933 u90 90),(R Z933 u90 90)⟩,⟨Z1678,Z5498,Z1678,Z1678⟩,⟨(R u113 Z2556 113),(R (R Z6598 u64 64) u128 128),(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3613,Z7707,Z3613,Z3613⟩⟩,⟨⟨Z1098,Z5032,Z1098,Z1098⟩,⟨(R u109 Z1931 109),Z5663,(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨Z2750,Z6962,Z2750,Z2750⟩,Z3860⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31320 ok31320)
