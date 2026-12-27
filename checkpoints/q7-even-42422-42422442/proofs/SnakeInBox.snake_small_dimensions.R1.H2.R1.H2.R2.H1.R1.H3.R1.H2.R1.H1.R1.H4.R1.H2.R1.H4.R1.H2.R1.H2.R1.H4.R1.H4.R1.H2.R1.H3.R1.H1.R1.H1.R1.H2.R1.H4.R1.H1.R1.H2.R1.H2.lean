import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1_H2_R1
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
private def s20773 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3359055) (lf 57349) (lf 57349)) (node (lf 1466531) (lf 900825483422728220) (lf 1466531) (lf 1466531)) (node (lf 8634004080183119200394) (lf 738671706507608084) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 7449927719)) (node (node (lf 10268778629) (lf 3383707) (lf 10268778629) (lf 10268778629)) (node (lf 1466419) (lf 116560312827956) (lf 1466419) (lf 1466419)) (node (lf 62127843385361) (lf 8560226092389193351210) (lf 62127843385361) (lf 62127843385361)) (lf 131407344877774)) (node (node (lf 1225023080250834952) (lf 13087752250) (lf 1225023080250834952) (lf 1225023080250834952)) (node (lf 31339772813337) (lf 116007603994632) (lf 31339772813337) (lf 31339772813337)) (lf 1630359) (lf 16712130743)) (node (node (lf 88520954912905) (lf 100065222246416) (lf 88520954912905) (lf 88520954912905)) (node (lf 565315) (lf 9002947931467330224136) (lf 565315) (lf 565315)) (lf 778319) (lf 3440913))) (node (node (node (lf 1204363) (lf 3359067) (lf 1204363) (lf 1204363)) (node (lf 1324114368157466630) (lf 837764099294576670) (lf 1324114368157466630) (lf 1324114368157466630)) (node (lf 130305886871693) (lf 936842191719497770) (lf 130305886871693) (lf 130305886871693)) (lf 16712016103)) (node (node (lf 11476770955) (lf 107212584484888) (lf 11476770955) (lf 11476770955)) (node (lf 8929061900174174208146) (lf 136351925076026) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 132505178579089) (lf 8560226103384309628990) (lf 132505178579089) (lf 132505178579089)) (lf 16175194321)) (node (node (lf 46731190509587) (lf 954870335466537012) (lf 46731190509587) (lf 46731190509587)) (node (lf 138001528610995) (lf 130856850292846) (lf 138001528610995) (lf 138001528610995)) (lf 16711885013) (lf 16712016089)) (node (node (lf 10671579283) (lf 837753097467166744) (lf 10671579283) (lf 10671579283)) (node (lf 125908377247941) (lf 9002749775282748817420) (lf 125908377247941) (lf 125908377247941)) (lf 15101206689) (lf 3359007))) (node (node (node (lf 9463472261) (lf 3178857) (lf 9463472261) (lf 9463472261)) (node (lf 127554490237064) (lf 837756400565698590) (lf 127554490237064) (lf 127554490237064)) (node (lf 100949364644900102929465414) (lf 1098986071956291652) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (lf 16846282987)) (node (node (lf 112711552868493) (lf 100059182293020) (lf 112711552868493) (lf 112711552868493)) (node (lf 7852171301) (lf 136353669906516) (lf 7852171301) (lf 7852171301)) (lf 64327135043605) (lf 16443662515)) (node (node (lf 954862087250813074) (lf 900827140743299136) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 532533) (lf 7674512142180183867400) (lf 532533) (lf 532533)) (lf 1007643) (lf 14093884494345342271550)) (node (node (lf 86441664369572064459407374) (lf 8264961083723387158552) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 8486430125394151096454) (lf 738678309348737038) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 1892547) (lf 3195179))) (node (node (node (lf 4764852231) (lf 3391859) (lf 4764852231) (lf 4764852231)) (node (lf 15906218155) (lf 16644407416) (lf 15906218155) (lf 15906218155)) (node (lf 62127843434573) (lf 1062939679261130788) (lf 62127843434573) (lf 62127843434573)) (lf 1080994218402152620)) (node (node (lf 113810124955783) (lf 878301993499017246) (lf 113810124955783) (lf 113810124955783)) (node (lf 93694038668630720082395158) (lf 864791192469504054) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (lf 974919) (lf 136905641074869)) (node (node (lf 10671546515) (lf 684626310076760080) (lf 10671546515) (lf 10671546515)) (node (lf 106115691405495) (lf 7674647250169005228040) (lf 106115691405495) (lf 106115691405495)) (lf 9224371956932425629850) (lf 3260675)) (node (node (lf 106113677861009) (lf 12482723868) (lf 106113677861009) (lf 106113677861009)) (node (lf 8560262142083443769540) (lf 8781505941087655018510) (lf 8560262142083443769540) (lf 8560262142083443769540)) (lf 6778560549) (lf 3506497)))) (node (node (node (node (lf 155659) (lf 3490127) (lf 155659) (lf 155659)) (node (lf 10773348927598900822020) (lf 1080969471201902620) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 59928820162629) (lf 936830091722686484) (lf 59928820162629) (lf 59928820162629)) (lf 16040911015)) (node (node (lf 13490135177) (lf 3506559) (lf 13490135177) (lf 13490135177)) (node (lf 92487031319405306755432466) (lf 102266795671606) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 132505178595533) (lf 936846584397103154) (lf 132505178595533) (lf 132505178595533)) (lf 62129856913489)) (node (node (lf 10805715087) (lf 13087801408) (lf 10805715087) (lf 10805715087)) (node (lf 66524279136281) (lf 1004417075240370184) (lf 66524279136281) (lf 66524279136281)) (lf 6510288981) (lf 2039929)) (node (node (lf 972865490711134356) (lf 123154966773776) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 1630403) (lf 9003083039456151584776) (lf 1630403) (lf 1630403)) (lf 1827023) (lf 3178773))) (node (node (node (lf 7158066364012550996100) (lf 3318163) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 15503646887) (lf 105563719991326) (lf 15503646887) (lf 15503646887)) (node (lf 130306155323533) (lf 114359947362360) (lf 130306155323533) (lf 130306155323533)) (lf 16175145161)) (node (node (lf 13624270987) (lf 864780748853870616) (lf 13624270987) (lf 13624270987)) (node (lf 31339638579237) (lf 113262583201856) (lf 31339638579237) (lf 31339638579237)) (node (lf 132506252353681) (lf 8707800059272789360708) (lf 132506252353681) (lf 132506252353681)) (lf 1974509)) (node (node (lf 46732801187861) (lf 878307492667850806) (lf 46732801187861) (lf 46732801187861)) (node (lf 138001260109995) (lf 630578718380752904) (lf 138001260109995) (lf 138001260109995)) (lf 15101272217) (lf 8523833403)) (node (node (lf 12550627467) (lf 1008889885857382424) (lf 12550627467) (lf 12550627467)) (node (lf 8412634141899923931268) (lf 1044912086343680012) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 942181) (lf 3490079))) (node (node (node (lf 10000375941) (lf 3178861) (lf 10000375941) (lf 10000375941)) (node (lf 1342130965958639626) (lf 864777998329970718) (lf 1342130965958639626) (lf 1342130965958639626)) (node (lf 114912858300559) (lf 1098992669026058320) (lf 114912858300559) (lf 114912858300559)) (lf 15772246187)) (node (node (lf 7527046280383705464964) (lf 107214866432028) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 134702322573461) (lf 6863008549512073887796) (lf 134702322573461) (lf 134702322573461)) (lf 134704738771141) (lf 8121131123)) (node (node (lf 1237015) (lf 107215269642304) (lf 1237015) (lf 1237015)) (node (lf 1564735) (lf 1062937482117349384) (lf 1564735) (lf 1564735)) (lf 1810635) (lf 16175079617)) (node (node (lf 105014032031887) (lf 7822320290746845429784) (lf 105014032031887) (lf 105014032031887)) (node (lf 44535120437257) (lf 855771899660582926) (lf 44535120437257) (lf 44535120437257)) (lf 1925283) (lf 3195187))) (node (node (node (lf 10134610055) (lf 3408249) (lf 10134610055) (lf 10134610055)) (node (lf 1062944631225090188) (lf 837769597792239670) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 44535523123217) (lf 8707800041680603316260) (lf 44535523123217) (lf 44535523123217)) (lf 1957999)) (node (node (lf 927828394321764490) (lf 900827138461597726) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 93696104730989123407757334) (lf 1116994970625966138) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (lf 1777875) (lf 1117027414004367540)) (node (node (lf 12282159239) (lf 94567663894544) (lf 12282159239) (lf 12282159239)) (node (lf 864796144299327646) (lf 1044909887320424456) (lf 864796144299327646) (lf 864796144299327646)) (lf 6510321693) (lf 3350935)) (node (node (lf 864779649745617040) (lf 13825064988) (lf 864779649745617040) (lf 864779649745617040)) (node (lf 8560262142083443769480) (lf 8781587005880947834894) (lf 8560262142083443769480) (lf 8560262142083443769480)) (lf 15638241445) (lf 3227973)))) (node (node (node (node (lf 1138821) (lf 3424597) (lf 1138821) (lf 1138821)) (node (lf 12148056197) (lf 1117004865827602460) (lf 12148056197) (lf 12148056197)) (node (lf 100344237589254090412032012) (lf 801730904363253796) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (lf 1908841)) (node (node (lf 1812045835) (lf 878285499884830736) (lf 1812045835) (lf 1812045835)) (node (lf 102816485367955) (lf 131953610063926) (lf 102816485367955) (lf 102816485367955)) (node (lf 114912858284177) (lf 1071971067906097208) (lf 114912858284177) (lf 114912858284177)) (lf 1657386792662138960)) (node (node (lf 114909770817673) (lf 14228676692) (lf 114909770817673) (lf 114909770817673)) (node (lf 11511308765289750364184) (lf 122606553661476) (lf 11511308765289750364184) (lf 11511308765289750364184)) (lf 6510288969) (lf 13872496543863466164280)) (node (node (lf 1269787) (lf 6863008529720864587792) (lf 1269787) (lf 1269787)) (node (lf 55531042054213) (lf 8781289767206029213708) (lf 55531042054213) (lf 55531042054213)) (lf 12986944728738600517712) (lf 3408153))) (node (node (node (lf 2483101701) (lf 3473761) (lf 2483101701) (lf 2483101701)) (node (lf 1368229) (lf 6862999530218191224862) (lf 1368229) (lf 1368229)) (node (lf 130306960629901) (lf 134151156957240) (lf 130306960629901) (lf 130306960629901)) (lf 7449976939)) (node (node (lf 1155085) (lf 954870333587488792) (lf 1155085) (lf 1155085)) (node (lf 7852171315) (lf 136352327729216) (lf 7852171315) (lf 7852171315)) (node (lf 8855446076609772716176) (lf 8781713142954398154832) (lf 8855446076609772716176) (lf 8855446076609772716176)) (lf 16175145169)) (node (node (lf 99516071190675) (lf 1080971125167358006) (lf 99516071190675) (lf 99516071190675)) (node (lf 1126004372998013082) (lf 9002641686692668473352) (lf 1126004372998013082) (lf 1126004372998013082)) (lf 761931) (lf 1007725)) (node (node (lf 1946329101) (lf 837764098891923480) (lf 1946329101) (lf 1946329101)) (node (lf 5302198343) (lf 8707718963693170966540) (lf 5302198343) (lf 5302198343)) (lf 106994141370981130044981282) (lf 3227941))) (node (node (node (lf 13221666949) (lf 3285391) (lf 13221666949) (lf 13221666949)) (node (lf 129205167038635) (lf 12483657786) (lf 129205167038635) (lf 129205167038635)) (node (lf 8781650092566125297862) (lf 1099008062188847212) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 7584194661)) (node (node (lf 17043571204107) (lf 116559171977244) (lf 17043571204107) (lf 17043571204107)) (node (lf 134152566751380) (lf 9150449850652492824628) (lf 134152566751380) (lf 134152566751380)) (lf 9003002018649834406036) (lf 66528305913909)) (node (node (lf 3691175955) (lf 954875284275494988) (lf 3691175955) (lf 3691175955)) (node (lf 35738356211743) (lf 7674584199774221926408) (lf 35738356211743) (lf 35738356211743)) (lf 2056415) (lf 16107962560)) (node (node (lf 8191210140627843104910) (lf 1116979577059786780) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 99135164195684672269221896) (lf 1071944681774759950) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (lf 1876069) (lf 3178809))) (node (node (node (lf 1122313) (lf 3187075) (lf 1122313) (lf 1122313)) (node (lf 12953428113) (lf 918844286689706056) (lf 12953428113) (lf 12953428113)) (node (lf 53331750395977) (lf 9003074047650059616292) (lf 53331750395977) (lf 53331750395977)) (lf 69826438291535)) (node (node (lf 9346855575561) (lf 1597612) (lf 9346855575561) (lf 9346855575561)) (node (lf 105015642742935) (lf 918839885556187200) (lf 105015642742935) (lf 105015642742935)) (lf 1777815) (lf 8523817079)) (node (node (lf 10330428896601853558792) (lf 954842291477118992) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 1581121) (lf 7231979435594699227144) (lf 1581121) (lf 1581121)) (lf 761933) (lf 3326217)) (node (node (lf 1008911880453030032) (lf 16643981340) (lf 1008911880453030032) (lf 1008911880453030032)) (node (lf 7181295691) (lf 9003083042754686468110) (lf 7181295691) (lf 7181295691)) (lf 16443547845) (lf 3408201)))) (node (node (node (node (lf 1138823) (lf 3359063) (lf 1138823) (lf 1138823)) (node (lf 8412526040113556504708) (lf 113258154016796) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 114912724082885) (lf 1098968479770247204) (lf 114912724082885) (lf 114912724082885)) (lf 13282196226605860044900)) (node (node (lf 2885902347) (lf 918841536031588368) (lf 2885902347) (lf 2885902347)) (node (lf 133603213598867) (lf 112162668904506) (lf 133603213598867) (lf 133603213598867)) (node (lf 132505178579145) (lf 1071986461069115448) (lf 132505178579145) (lf 132505178579145)) (lf 16175194345)) (node (node (lf 10403094675) (lf 1597566) (lf 10403094675) (lf 10403094675)) (node (lf 4228341803) (lf 122609506451536) (lf 4228341803) (lf 4228341803)) (lf 5973286937) (lf 16712130805)) (node (node (lf 3959660571) (lf 7527172381168909221904) (lf 3959660571) (lf 3959660571)) (node (lf 117111747322053) (lf 1071944681640542220) (lf 117111747322053) (lf 117111747322053)) (lf 15101305041) (lf 3375389))) (node (node (node (lf 4630618117) (lf 3162467) (lf 4630618117) (lf 4630618117)) (node (lf 15637733513) (lf 7379535385880762466334) (lf 15637733513) (lf 15637733513)) (node (lf 8707854109071898132620) (lf 1062953976402378814) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 16040960235)) (node (node (lf 9887580933094851559428) (lf 13087637532) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 7852204085) (lf 116561923440716) (lf 7852204085) (lf 7852204085)) (node (lf 1728707) (lf 9003083094431732973676) (lf 1728707) (lf 1728707)) (lf 8255332403)) (node (node (lf 117110136316053) (lf 954870335869190202) (lf 117110136316053) (lf 117110136316053)) (node (lf 3959857181) (lf 7674485120582419595272) (lf 3959857181) (lf 3959857181)) (lf 680011) (lf 69826975227967)) (node (node (lf 10551960965571011592206) (lf 105563317338136) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 15503794375) (lf 8781695091172493295628) (lf 15503794375) (lf 15503794375)) (lf 1876163) (lf 3162407))) (node (node (node (lf 1006706695) (lf 3457393) (lf 1006706695) (lf 1006706695)) (node (lf 1053936882281627786) (lf 13825835086) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 8781650092016033906830) (lf 7674647265562168016932) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 132507057823917)) (node (node (lf 9961593097067773902854) (lf 13087260700) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 31339772796967) (lf 7527109351664846848054) (lf 31339772796967) (lf 31339772796967)) (lf 974937) (lf 136905641320629)) (node (node (lf 10268893331) (lf 116561319805012) (lf 10268893331) (lf 10268893331)) (node (lf 69823216705591) (lf 7674593206973476683784) (lf 69823216705591) (lf 69823216705591)) (lf 1728667) (lf 3187075)) (node (node (lf 123705863954585) (lf 112161729380380) (lf 123705863954585) (lf 123705863954585)) (node (lf 119311039013061) (lf 8560054940210190172174) (lf 119311039013061) (lf 119311039013061)) (lf 7047258149) (lf 3244351))) (node (node (node (lf 40133852274697) (lf 3416479) (lf 40133852274697) (lf 40133852274697)) (node (lf 1974465) (lf 102266661453876) (lf 1974465) (lf 1974465)) (node (lf 53331750395921) (lf 8707800042780114944038) (lf 53331750395921) (lf 53331750395921)) (lf 131957436268774)) (node (node (lf 1224988445433233416) (lf 13087719478) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 1107989974220161174) (lf 9150666034429723279432) (lf 1107989974220161174) (lf 1107989974220161174)) (lf 1827015) (lf 8523800631)) (node (node (lf 10330573028832560971784) (lf 6862900443329807499280) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 1581247) (lf 7674728314962298044424) (lf 1581247) (lf 1581247)) (lf 15101305037) (lf 3326221)) (node (node (lf 417827) (lf 900819985864507420) (lf 417827) (lf 417827)) (node (lf 15772262603) (lf 936836693356052500) (lf 15772262603) (lf 15772262603)) (lf 1892455) (lf 3375437))))) (node (node (node (node (node (lf 90117) (lf 3408207) (lf 90117) (lf 90117)) (node (lf 1315079680977813508) (lf 918839882200645660) (lf 1315079680977813508) (lf 1315079680977813508)) (node (lf 1679437) (lf 7674584206371291693076) (lf 1679437) (lf 1679437)) (lf 16040927463)) (node (node (lf 10268844169) (lf 3408255) (lf 10268844169) (lf 10268844169)) (node (lf 92484965266054652776169490) (lf 131953475846196) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 62128917192721) (lf 8707800044979138199594) (lf 62128917192721) (lf 62128917192721)) (lf 1974385)) (node (node (lf 79724190736521) (lf 12885426211) (lf 79724190736521) (lf 79724190736521)) (node (lf 66524279136309) (lf 74773166489608) (lf 66524279136309) (lf 66524279136309)) (lf 2023575) (lf 16577880247)) (node (node (lf 119307280490633) (lf 102264245534736) (lf 119307280490633) (lf 119307280490633)) (node (lf 581699) (lf 8707908112678497615880) (lf 581699) (lf 581699)) (lf 1040479) (lf 3457297))) (node (node (node (lf 1335435) (lf 3391835) (lf 1335435) (lf 1335435)) (node (lf 10847144912192639614982) (lf 98966650126366) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 121510062301381) (lf 855781796473192498) (lf 121510062301381) (lf 121510062301381)) (lf 136904835899593)) (node (node (lf 13624254603) (lf 878288798956634136) (lf 13624254603) (lf 13624254603)) (node (lf 8929061901273685835922) (lf 12483280954) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 132506252353737) (lf 8707800055974254477374) (lf 132506252353737) (lf 132506252353737)) (lf 16175177961)) (node (node (lf 29139004497941) (lf 107214464335924) (lf 29139004497941) (lf 29139004497941)) (node (lf 105015911211163) (lf 134151156957267) (lf 105015911211163) (lf 105015911211163)) (lf 14564368537) (lf 1121531563521933528)) (node (node (lf 10671579275) (lf 918817891967795224) (lf 10671579275) (lf 10671579275)) (node (lf 117111747289221) (lf 8560036924712169029644) (lf 117111747289221) (lf 117111747289221)) (lf 8302034753247350751392) (lf 3408159))) (node (node (node (lf 10000343173) (lf 3211625) (lf 10000343173) (lf 10000343173)) (node (lf 1400875) (lf 7527136360068471586846) (lf 1400875) (lf 1400875)) (node (lf 100948774286038799349235726) (lf 1044949473497514064) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (lf 16040943819)) (node (node (lf 112711552835717) (lf 100066497314844) (lf 112711552835717) (lf 112711552835717)) (node (lf 7852171285) (lf 14228111444) (lf 7852171285) (lf 7852171285)) (lf 102762974726248130400632900) (lf 16577880243)) (node (node (lf 7822230218758660702340) (lf 918841539252813888) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 532509) (lf 87970057486344) (lf 532509) (lf 532509)) (lf 104576584825608356753915930) (lf 16712081633)) (node (node (lf 88521357615247) (lf 837753102030815256) (lf 88521357615247) (lf 88521357615247)) (node (lf 1646665) (lf 747685508603494414) (lf 1646665) (lf 1646665)) (lf 1892515) (lf 3244331))) (node (node (node (lf 9597689991) (lf 3424627) (lf 9597689991) (lf 9597689991)) (node (lf 11611185293) (lf 1409150) (lf 11611185293) (lf 11611185293)) (node (lf 44535523155985) (lf 1098968476816965668) (lf 44535523155985) (lf 44535523155985)) (lf 8855504637150434525356)) (node (node (lf 711647915559436422) (lf 837759151492251678) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 93696104730989123407855654) (lf 8265096208204882935862) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (lf 581655) (lf 134705544077493)) (node (node (lf 12282159251) (lf 774702708455309328) (lf 12282159251) (lf 12282159251)) (node (lf 106115691405471) (lf 855758700152291336) (lf 106115691405471) (lf 106115691405471)) (lf 6510321749) (lf 3285391)) (node (node (lf 123705863905425) (lf 12885426204) (lf 123705863905425) (lf 123705863905425)) (node (lf 7969930299079227113608) (lf 8781532962685419290638) (lf 7969930299079227113608) (lf 7969930299079227113608)) (lf 15906709733) (lf 3522881)))) (node (node (node (node (lf 548883) (lf 3539279) (lf 548883) (lf 548883)) (node (lf 10773348927598900822020) (lf 1117002666804314140) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 59928820162573) (lf 1098959680723943444) (lf 59928820162573) (lf 59928820162573)) (lf 16577781927)) (node (node (lf 7379382255801213173892) (lf 3539327) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 102816619602099) (lf 105565330604086) (lf 102816619602099) (lf 102816619602099)) (node (lf 114912858316945) (lf 1098976173398360114) (lf 114912858316945) (lf 114912858316945)) (lf 62129722695761)) (node (node (lf 88520417976457) (lf 13423370312) (lf 88520417976457) (lf 88520417976457)) (node (lf 66524816023577) (lf 122606285062156) (lf 66524816023577) (lf 66524816023577)) (lf 5973385289) (lf 66528440295481)) (node (node (lf 972861642219094152) (lf 136349106503696) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 1663171) (lf 720654015100207116) (lf 1663171) (lf 1663171)) (lf 1826975) (lf 3195157))) (node (node (node (lf 1089541) (lf 3375457) (lf 1089541) (lf 1089541)) (node (lf 15503515783) (lf 116558836432926) (lf 15503515783) (lf 15503515783)) (node (lf 130306960629957) (lf 127554087092280) (lf 130306960629957) (lf 130306960629957)) (lf 16712016073)) (node (node (lf 11476885643) (lf 878307490654584856) (lf 11476885643) (lf 11476885643)) (node (lf 64325255864371) (lf 116561118134336) (lf 64325255864371) (lf 64325255864371)) (node (lf 8855378520966094717072) (lf 8707908152260916215888) (lf 8855378520966094717072) (lf 8855378520966094717072)) (lf 16175177937)) (node (node (lf 83417800140907063963435012) (lf 900827140072210486) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 855786745484361882) (lf 7010393326728413020168) (lf 855786745484361882) (lf 855786745484361882)) (lf 16711885001) (lf 16846315707)) (node (node (lf 837756402512576650) (lf 83571339657240) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 8412670170696942895236) (lf 1071933684510556172) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 876647) (lf 3522847))) (node (node (node (lf 11074117765) (lf 3195245) (lf 11074117765) (lf 11074117765)) (node (lf 10994736881380117200906) (lf 8265096195010743402526) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 131405666967695) (lf 1062977066146562152) (lf 131405666967695) (lf 131405666967695)) (lf 9224444023324234301610)) (node (node (lf 918828891648401546) (lf 105564055535644) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 134702322458773) (lf 9150404814656219037748) (lf 134702322458773) (lf 134702322458773)) (lf 134704470204565) (lf 7852679253)) (node (node (lf 2080579607) (lf 954873085252239432) (lf 2080579607) (lf 2080579607)) (node (lf 35738356244535) (lf 1071944681372106760) (lf 35738356244535) (lf 35738356244535)) (lf 2056413) (lf 16644964576)) (node (node (lf 105014031999119) (lf 10603446300) (lf 105014031999119) (lf 105014031999119)) (node (lf 57729259970569) (lf 936836692953399310) (lf 57729259970569) (lf 57729259970569)) (lf 1990851) (lf 3227955))) (node (node (node (lf 11208351879) (lf 3424633) (lf 11208351879) (lf 11208351879)) (node (lf 1581229) (lf 900822191598796858) (lf 1581229) (lf 1581229)) (node (lf 62128917192783) (lf 8781587017975575740452) (lf 62128917192783) (lf 62128917192783)) (lf 69826572574827)) (node (node (lf 927828394321764486) (lf 954870333990141982) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 105015642841255) (lf 9150485886046581620800) (lf 105015642841255) (lf 105015642841255)) (lf 1827033) (lf 1103514964915290292)) (node (node (lf 6715326495144419672198) (lf 9663905808) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 105565935583414) (lf 1062924286098341896) (lf 105565935583414) (lf 105565935583414)) (lf 6241820749) (lf 3514795)) (node (node (lf 1008894837821472912) (lf 14227767324) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 8560262142083443753096) (lf 9002947934765865107470) (lf 8560262142083443753096) (lf 8560262142083443753096)) (lf 16443613413) (lf 3293509)))) (node (node (node (node (lf 1204357) (lf 3473749) (lf 1204357) (lf 1204357)) (node (lf 15369412773) (lf 112158642372636) (lf 15369412773) (lf 15369412773)) (node (lf 100344827885064449117683724) (lf 90170691354660) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (lf 66528037642343)) (node (node (lf 2885787659) (lf 13087408144) (lf 2885787659) (lf 2885787659)) (node (lf 133603213615283) (lf 12214845494) (lf 133603213615283) (lf 133603213615283)) (node (lf 132506252353743) (lf 1098992666072973368) (lf 132506252353743) (lf 132506252353743)) (lf 1657386792527921232)) (node (node (lf 7674566190327676371080) (lf 15033983072) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 11511308769138242387992) (lf 14966587448) (lf 11511308769138242387992) (lf 11511308769138242387992)) (lf 8120967257) (lf 13872496543863466033208)) (node (node (lf 2080612379) (lf 837748703984304144) (lf 2080612379) (lf 2080612379)) (node (lf 46734143692805) (lf 855771899526365196) (lf 46734143692805) (lf 46734143692805)) (lf 1585320401457348696) (lf 3424537))) (node (node (node (lf 4630585349) (lf 3490145) (lf 4630585349) (lf 4630585349)) (node (lf 15637733541) (lf 6863008537417445982238) (lf 15637733541) (lf 15637733541)) (node (lf 8707854109071898132676) (lf 882809991307231294) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 7315742763)) (node (node (lf 15944059559947) (lf 1080971123154092056) (lf 15944059559947) (lf 15944059559947)) (node (lf 64324987412501) (lf 12885934144) (lf 64324987412501) (lf 64324987412501)) (node (lf 696403) (lf 9003074071839315427408) (lf 696403) (lf 696403)) (lf 1974481)) (node (node (lf 117108257235091) (lf 107214598553654) (lf 117108257235091) (lf 117108257235091)) (node (lf 1126002723126591642) (lf 720654014831771656) (lf 1126002723126591642) (lf 1126002723126591642)) (lf 1007709) (lf 958573)) (node (node (lf 10478164980977407000588) (lf 98966247473176) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 4899528711) (lf 8707800028486463782924) (lf 4899528711) (lf 4899528711)) (lf 1892581) (lf 3260709))) (node (node (node (lf 13221798021) (lf 3375473) (lf 13221798021) (lf 13221798021)) (node (lf 129204227498123) (lf 12886310976) (lf 129204227498123) (lf 129204227498123)) (node (lf 8191291231262545068174) (lf 1099009161700474990) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 7584194637)) (node (node (lf 17043571204103) (lf 116561319460892) (lf 17043571204103) (lf 17043571204103)) (node (lf 134152566636692) (lf 7527172400960118521908) (lf 134152566636692) (lf 134152566636692)) (lf 9002984002601856041108) (lf 7852564565)) (node (node (lf 2080563207) (lf 1080976073842098252) (lf 2080563207) (lf 2080563207)) (node (lf 69823350956087) (lf 8560027915313891016712) (lf 69823350956087) (lf 69823350956087)) (lf 1826971) (lf 136355549806784)) (node (node (lf 8191210140627843072142) (lf 86869874556956) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 99135754527527676485877768) (lf 1098966279539032078) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (lf 7315726437) (lf 3211577))) (node (node (node (lf 13745036271623) (lf 3219847) (lf 13745036271623) (lf 13745036271623)) (node (lf 16174817453) (lf 1080973873275338824) (lf 16174817453) (lf 16174817453)) (node (lf 62127843418185) (lf 936839987327336486) (lf 62127843418185) (lf 62127843418185)) (lf 132507192090831)) (node (node (lf 44531361898509) (lf 12080021539) (lf 44531361898509) (lf 44531361898509)) (node (lf 135802505322663) (lf 8265069192104676802624) (lf 135802505322663) (lf 135802505322663)) (lf 1728711) (lf 8121147447)) (node (node (lf 10330573011789929414664) (lf 79173293146128) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 4362592313) (lf 7674701293364533772296) (lf 4362592313) (lf 4362592313)) (lf 6241755165) (lf 3178765)) (node (node (lf 303139) (lf 1032220) (lf 303139) (lf 303139)) (node (lf 5302214667) (lf 738678309751390228) (lf 5302214667) (lf 5302214667)) (lf 16443547813) (lf 3424585)))) (node (node (node (node (lf 1204359) (lf 3408215) (lf 1204359) (lf 1204359)) (node (lf 1368103) (lf 116556688949276) (lf 1368103) (lf 1368103)) (node (lf 130306155323595) (lf 936839992696242214) (lf 130306155323595) (lf 130306155323595)) (lf 13282160193960349040712)) (node (node (lf 5033517067) (lf 1080971122617221136) (lf 5033517067) (lf 5033517067)) (node (lf 6863008549520194945170) (lf 116560715481146) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 114912724066449) (lf 1099008059235991608) (lf 114912724066449) (lf 114912724066449)) (lf 16175194345)) (node (node (lf 12013707411) (lf 819754091852234787) (lf 12013707411) (lf 12013707411)) (node (lf 3959840811) (lf 127558315409512) (lf 3959840811) (lf 3959840811)) (lf 8120901657) (lf 16712130793)) (node (node (lf 2080595987) (lf 94568200765464) (lf 2080595987) (lf 2080595987)) (node (lf 125907840344261) (lf 738667308461096972) (lf 125907840344261) (lf 125907840344261)) (lf 15101304993) (lf 3391773))) (node (node (node (lf 2483200005) (lf 3228003) (lf 2483200005) (lf 2483200005)) (node (lf 1351817) (lf 7527109338470707314718) (lf 1351817) (lf 1351817)) (node (lf 8707854107422429315212) (lf 1071961175657136190) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 16846266603)) (node (node (lf 9887797105876965343236) (lf 1335324) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 31339638464533) (lf 116562057658446) (lf 31339638464533) (lf 31339638464533)) (lf 1990867) (lf 111830139851395719213236274)) (node (node (lf 117110136283269) (lf 1008913531397734458) (lf 117110136283269) (lf 117110136283269)) (node (lf 483381) (lf 8781289765007005958152) (lf 483381) (lf 483381)) (lf 679963) (lf 14093884496544902529118)) (node (node (lf 10551960982613777399830) (lf 116558433779736) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 13490512007) (lf 9003056020057410568204) (lf 13490512007) (lf 13490512007)) (lf 1876131) (lf 3211559))) (node (node (node (lf 2617319431) (lf 3482023) (lf 2617319431) (lf 2617319431)) (node (lf 1053944578863022218) (lf 14228488276) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 1712209) (lf 9002812838871671652388) (lf 1712209) (lf 1712209)) (lf 132507057627309)) (node (node (lf 113809185431691) (lf 13087522846) (lf 113809185431691) (lf 113809185431691)) (node (lf 65424767508531) (lf 837769594705231926) (lf 65424767508531) (lf 65424767508531)) (lf 729111) (lf 134706483601589)) (node (node (lf 10671562903) (lf 1080987068958376032) (lf 10671562903) (lf 10671562903)) (node (lf 69823216705567) (lf 765686707202113544) (lf 69823216705567) (lf 69823216705567)) (lf 2056395) (lf 3195139)) (node (node (lf 106113677910161) (lf 11543756828) (lf 106113677910161) (lf 106113677910161)) (node (lf 128107132035269) (lf 8781415869095107444750) (lf 128107132035269) (lf 128107132035269)) (lf 7315693637) (lf 3350935))) (node (node (node (lf 9740205143286557491204) (lf 3441021) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 1974417) (lf 105565196386356) (lf 1974417) (lf 1974417)) (node (lf 62127843418129) (lf 8781587019075087368230) (lf 62127843418129) (lf 62127843418129)) (lf 1080995317913796814)) (node (node (lf 10035389073414974177288) (lf 12482723875) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 1107986125593821334) (lf 1008922873220038740) (lf 1107986125593821334) (lf 1107986125593821334)) (lf 2023647) (lf 7986798647)) (node (node (lf 88520954929301) (lf 11543904272) (lf 88520954929301) (lf 88520954929301)) (node (lf 12953575585) (lf 8560226073697495678984) (lf 12953575585) (lf 12953575585)) (lf 14832804045) (lf 3162383)) (node (node (lf 1351843) (lf 918834384642424860) (lf 1351843) (lf 1351843)) (node (lf 13758980235) (lf 1071944682177413140) (lf 13758980235) (lf 13758980235)) (lf 7449944167) (lf 3391821))))) (node (node (node (node (node (lf 90119) (lf 3440975) (lf 90119) (lf 90119)) (node (lf 1315106070263537698) (lf 927847081589604380) (lf 1315106070263537698) (lf 1315106070263537698)) (node (lf 59928551710789) (lf 9002749779680795328532) (lf 59928551710789) (lf 59928551710789)) (lf 15638257831)) (node (node (lf 110511187435657) (lf 3441023) (lf 110511187435657) (lf 110511187435657)) (node (lf 92487031319406406334308386) (lf 136351522422836) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 114912858317001) (lf 8781587021274110623786) (lf 114912858317001) (lf 114912858317001)) (lf 62129856946281)) (node (node (lf 9731956877) (lf 12886237248) (lf 9731956877) (lf 9731956877)) (node (lf 35737953558553) (lf 122604673761288) (lf 35737953558553) (lf 35737953558553)) (lf 9076798002143725928598) (lf 16577781943)) (node (node (lf 119307817394313) (lf 105562780467216) (lf 119307817394313) (lf 119307817394313)) (node (lf 614467) (lf 8781695088973470040072) (lf 614467) (lf 614467)) (lf 778271) (lf 3490065))) (node (node (node (lf 1597579) (lf 3440987) (lf 1597579) (lf 1597579)) (node (lf 10847144912192639614982) (lf 100066161770526) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 130306155323589) (lf 936846589766008882) (lf 130306155323589) (lf 130306155323589)) (lf 16712016101)) (node (node (lf 10403045515) (lf 13087473688) (lf 10403045515) (lf 10403045515)) (node (lf 1482805) (lf 109964048269376) (lf 1482805) (lf 1482805)) (node (lf 123709085524113) (lf 8781587032269226901566) (lf 123709085524113) (lf 123709085524113)) (lf 16175177961)) (node (node (lf 46731190542357) (lf 878304194132918326) (lf 46731190542357) (lf 46731190542357)) (node (lf 138001528610987) (lf 950373883738456132) (lf 138001528610987) (lf 138001528610987)) (lf 15101272265) (lf 2056315)) (node (node (lf 12550660251) (lf 927825091356753944) (lf 12550660251) (lf 12550660251)) (node (lf 8412670172896167502018) (lf 8560090967907697573900) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 843877) (lf 3440927))) (node (node (node (lf 11074084997) (lf 3260777) (lf 11074084997) (lf 11074084997)) (node (lf 1342104577679573002) (lf 7822284265248361283614) (lf 1342104577679573002) (lf 1342104577679573002)) (node (lf 100949364644900102929465358) (lf 1062963872007028816) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 16040943787)) (node (node (lf 774698310208405636) (lf 107214597963804) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 99517816152213) (lf 131956428636256) (lf 99517816152213) (lf 99517816152213)) (lf 102762089264516544363790356) (lf 9224480056519836713138)) (node (node (lf 954862087049461892) (lf 954870336271843392) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 434205) (lf 855771899257929736) (lf 434205) (lf 434205)) (lf 1827037) (lf 16712081601)) (node (node (lf 105014166282395) (lf 8265006119719660945432) (lf 105014166282395) (lf 105014166282395)) (node (lf 57729259987013) (lf 765699907113009166) (lf 57729259987013) (lf 57729259987013)) (lf 1990891) (lf 3326251))) (node (node (node (lf 10134560903) (lf 3252619) (lf 10134560903) (lf 10134560903)) (node (lf 15906218149) (lf 918833291573428276) (lf 15906218149) (lf 15906218149)) (node (lf 53331750412361) (lf 7674701308757696561188) (lf 53331750412361) (lf 53331750412361)) (lf 1080994218401956012)) (node (node (lf 7600770206283894702214) (lf 878304192522305566) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 93696104730989123407855638) (lf 918836587021303866) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (lf 974871) (lf 1117027414004498644)) (node (node (lf 10671546503) (lf 83572547584016) (lf 10671546503) (lf 10671546503)) (node (lf 106115691372703) (lf 882780298319167496) (lf 106115691372703) (lf 106115691372703)) (lf 6510321741) (lf 3293443)) (node (node (lf 123708011454617) (lf 13422362652) (lf 123708011454617) (lf 123708011454617)) (node (lf 8560226109437932765320) (lf 8560226076996030562318) (lf 8560226109437932765320) (lf 8560226109437932765320)) (lf 16443580645) (lf 3547567)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3375445) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 12148121765) (lf 109959619084316) (lf 12148121765) (lf 12148121765)) (node (lf 59928551661581) (lf 9002893894868871446548) (lf 59928551661581) (lf 59928551661581)) (lf 15503777959)) (node (node (lf 1138699) (lf 107214597963811) (lf 1138699) (lf 1138699)) (node (lf 100617462112403) (lf 116560447045686) (lf 100617462112403) (lf 100617462112403)) (node (lf 123709085573321) (lf 1044949469739221048) (lf 123709085573321) (lf 123709085573321)) (lf 13577312605488510992464)) (node (node (lf 10805715085) (lf 13691805772) (lf 10805715085) (lf 10805715085)) (node (lf 11511056563710617616408) (lf 122606285078542) (lf 11511056563710617616408) (lf 11511056563710617616408)) (lf 8120901717) (lf 66528306077753)) (node (node (lf 972865490711134344) (lf 9664708624) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 1613893) (lf 7010402336126691033100) (lf 1613893) (lf 1613893)) (lf 1843297) (lf 3277077))) (node (node (node (lf 872488965) (lf 3408225) (lf 872488965) (lf 872488965)) (node (lf 127005875298439) (lf 123155906297886) (lf 127005875298439) (lf 127005875298439)) (node (lf 121509793800333) (lf 129753110380600) (lf 121509793800333) (lf 121509793800333)) (lf 9150666052579048063176)) (node (node (lf 13624500363) (lf 900827138058944536) (lf 13624500363) (lf 13624500363)) (node (lf 3557187621) (lf 123158187999296) (lf 3557187621) (lf 3557187621)) (node (lf 8855446076609906966672) (lf 8781695128555888640080) (lf 8855446076609906966672) (lf 8855446076609906966672)) (lf 16175145169)) (node (node (lf 83418980840616371454885892) (lf 954870335600754742) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 1126004372998078634) (lf 7674476113383164837896) (lf 1126004372998078634) (lf 1126004372998078634)) (lf 14564270233) (lf 16846250171)) (node (node (lf 1946378261) (lf 6862900447727854010392) (lf 1946378261) (lf 1946378261)) (node (lf 8412670172895966150788) (lf 1098955282677432332) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 942187) (lf 3178789))) (node (node (node (lf 13221601413) (lf 3244397) (lf 13221601413) (lf 13221601413)) (node (lf 10994736881380117200906) (lf 12081004596) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 113813078204559) (lf 1099005863165591656) (lf 113813078204559) (lf 113813078204559)) (lf 1941613)) (node (node (lf 918828891648401540) (lf 107215269134364) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 99517749035156) (lf 8855274923874838855732) (lf 99517749035156) (lf 99517749035156)) (lf 9003002018649834406084) (lf 8121131093)) (node (node (lf 3691192343) (lf 1080973874818842696) (lf 3691192343) (lf 3691192343)) (node (lf 35738356244511) (lf 1098966279136378888) (lf 35738356244511) (lf 35738356244511)) (lf 1810587) (lf 16644964544)) (node (node (lf 8191075032088930599054) (lf 864777994168942620) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 57729796874249) (lf 1044923084010487822) (lf 57729796874249) (lf 57729796874249)) (lf 1990819) (lf 3359031))) (node (node (node (lf 13355835527) (lf 3449251) (lf 13355835527) (lf 13355835527)) (node (lf 1417361) (lf 1080966176693944378) (lf 1417361) (lf 1417361)) (node (lf 53331750412305) (lf 9002947946860493013028) (lf 53331750412305) (lf 53331750412305)) (lf 69826572574799)) (node (node (lf 927828394254614662) (lf 1080971123556745246) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 105015642841239) (lf 900825487046672448) (lf 105015642841239) (lf 105015642841239)) (lf 1777863) (lf 1117027413064843444)) (node (node (lf 1253401) (lf 810727101253779472) (lf 1253401) (lf 1253401)) (node (lf 105565935583390) (lf 1071931485487300616) (lf 105565935583390) (lf 105565935583390)) (lf 761941) (lf 3547567)) (node (node (lf 1008911880453079192) (lf 15033171996) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 5302231115) (lf 8781695092272004923406) (lf 5302231115) (lf 5302231115)) (lf 15906676933) (lf 3342661)))) (node (node (node (node (lf 1335429) (lf 3490133) (lf 1335429) (lf 1335429)) (node (lf 99517413499013) (lf 954876376337989660) (lf 99517413499013) (lf 99517413499013)) (node (lf 100344827939109294114947084) (lf 855774099891798052) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 62129454227529)) (node (node (lf 5033271307) (lf 878307490117713936) (lf 5033271307) (lf 5033271307)) (node (lf 102816619585683) (lf 105565599039546) (lf 102816619585683) (lf 102816619585683)) (node (lf 123709085573265) (lf 1062977062656868408) (lf 123709085573265) (lf 123709085573265)) (lf 132507192107217)) (node (node (lf 1204243) (lf 16107724912) (lf 1204243) (lf 1204243)) (node (lf 1531963) (lf 122608298491966) (lf 1531963) (lf 1531963)) (lf 6510288921) (lf 13872496543862660726840)) (node (node (lf 1946378259) (lf 7527136352371890192400) (lf 1946378259) (lf 1946378259)) (node (lf 97926681079912863791333380) (lf 936836692819181580) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 1585320401457348688) (lf 3490073))) (node (node (node (lf 1409392645) (lf 3514795) (lf 1409392645) (lf 1409392645)) (node (lf 1368201) (lf 7822239229252087496734) (lf 1368201) (lf 1368201)) (node (lf 8117504253868195217548) (lf 936853186835775550) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 7449960523)) (node (node (lf 15944059559941) (lf 107212585287704) (lf 15944059559941) (lf 15944059559941)) (node (lf 3825639461) (lf 116561655005256) (lf 3825639461) (lf 3825639461)) (node (lf 942163) (lf 9003083079038570184784) (lf 942163) (lf 942163)) (lf 1990771)) (node (node (lf 117110136283283) (lf 864793393975787578) (lf 117110136283283) (lf 117110136283283)) (node (lf 9224227823600260169882) (lf 639585917635510280) (lf 9224227823600260169882) (lf 9224227823600260169882)) (lf 761883) (lf 893021)) (node (node (lf 1302559) (lf 100065759117336) (lf 1302559) (lf 1302559)) (node (lf 98531217785703672605851654) (lf 8781587004781436207116) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 1925349) (lf 3309861))) (node (node (node (lf 7231862348606289805445) (lf 3408241) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 837764100167843978) (lf 13423181896) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 8781650092566125297806) (lf 7674593222366639472676) (lf 8781650092566125297806) (lf 8781650092566125297806)) (lf 13429734148749317144652)) (node (node (lf 43432789811215) (lf 123158389325852) (lf 43432789811215) (lf 43432789811215)) (node (lf 1499191) (lf 8265096207105371308084) (lf 1499191) (lf 1499191)) (lf 9003002017000365523092) (lf 7852433461)) (node (node (lf 3691241495) (lf 112163273293900) (lf 3691241495) (lf 3691241495)) (node (lf 69823350956063) (lf 9002749773083725561864) (lf 69823350956063) (lf 69823350956063)) (lf 1728715) (lf 136355549806784)) (node (node (lf 8191210140077751713934) (lf 1409052) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 99135754527527676485861384) (lf 7674584203072756809742) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (lf 7852597349) (lf 3277113))) (node (node (node (lf 40133315338247) (lf 3375485) (lf 40133315338247) (lf 40133315338247)) (node (lf 16174653585) (lf 1080980470345105492) (lf 16174653585) (lf 16174653585)) (node (lf 44535388905489) (lf 7674701309857208188966) (lf 44535388905489) (lf 44535388905489)) (lf 132507192058063)) (node (node (lf 44531361898505) (lf 12080144436) (lf 44531361898505) (lf 44531361898505)) (node (lf 855784546461073558) (lf 9150539929242110165056) (lf 855784546461073558) (lf 855784546461073558)) (lf 2023635) (lf 8523800691)) (node (node (lf 10330573028832560988180) (lf 774706006990241808) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 175926223028280) (lf 8560145008904202862600) (lf 175926223028280) (lf 175926223028280)) (lf 761885) (lf 3244301)) (node (node (lf 319523) (lf 864790088797028380) (lf 319523) (lf 319523)) (node (lf 99740291179273090748661770) (lf 801728704534691860) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 15369543845) (lf 3457353)))) (node (node (node (node (lf 1335431) (lf 3424599) (lf 1335431) (lf 1335431)) (node (lf 1324087979878400006) (lf 131949851967516) (lf 1324087979878400006) (lf 1324087979878400006)) (node (lf 130305886871749) (lf 801734202898137130) (lf 130305886871749) (lf 130305886871749)) (lf 13282196222757368004680)) (node (node (lf 9597722763) (lf 107212048416784) (lf 9597722763) (lf 9597722763)) (node (lf 8929061901273753084066) (lf 123157785346106) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 132506252353741) (lf 7674728344649111994430) (lf 132506252353741) (lf 132506252353741)) (lf 16175194321)) (node (node (lf 7748434236364146507923) (lf 819754092724666420) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 105015911276715) (lf 129757338665068) (lf 105015911276715) (lf 105015911276715)) (lf 15101272277) (lf 16712114409)) (node (node (lf 2080595979) (lf 10200776728) (lf 2080595979) (lf 2080595979)) (node (lf 112713432342661) (lf 7674584201973245181964) (lf 112713432342661) (lf 112713432342661)) (lf 15101272273) (lf 3440925))) (node (node (node (lf 4630683653) (lf 3309923) (lf 4630683653) (lf 4630683653)) (node (lf 1908901) (lf 7600896314765679738910) (lf 1908901) (lf 1908901)) (node (lf 8707854109071898083468) (lf 936856485370658884) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 15906726091)) (node (node (lf 9887797112474035109892) (lf 548892) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 64325255864357) (lf 123159530176596) (lf 64325255864357) (lf 64325255864357)) (lf 1728659) (lf 16577896691)) (node (node (lf 810731505810817156) (lf 1080971125435793466) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 483357) (lf 720657313366704136) (lf 483357) (lf 483357)) (lf 1007691) (lf 14093884496544902398014)) (node (node (lf 10551960982613777399822) (lf 10201579544) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 15503843527) (lf 9003074034455920082956) (lf 15503843527) (lf 15503843527)) (lf 1925351) (lf 3227943))) (node (node (node (lf 4764803079) (lf 3506545) (lf 4764803079) (lf 4764803079)) (node (lf 11611234469) (lf 15033794656) (lf 11611234469) (lf 11611234469)) (node (lf 44535523156041) (lf 936838887815708708) (lf 44535523156041) (lf 44535523156041)) (lf 130307497500845)) (node (node (lf 113810124972175) (lf 878300893987373086) (lf 113810124972175) (lf 113810124972175)) (node (lf 34638441930791) (lf 7527136373262611120182) (lf 34638441930791) (lf 34638441930791)) (lf 680007) (lf 136905641205973)) (node (node (lf 10268893319) (lf 123158389571680) (lf 10268893319) (lf 10268893319)) (node (lf 69823216672799) (lf 7674611221371986198536) (lf 69823216672799) (lf 69823216672799)) (lf 1663131) (lf 3219847)) (node (node (lf 123705863954577) (lf 12080021532) (lf 123705863954577) (lf 123705863954577)) (node (lf 114912455598217) (lf 7674701296663068655630) (lf 114912455598217) (lf 114912455598217)) (lf 7315693605) (lf 3375425))) (node (node (node (lf 10268778631) (lf 3506557) (lf 10268778631) (lf 10268778631)) (node (lf 16174817425) (lf 112162266251316) (lf 16174817425) (lf 16174817425)) (node (lf 62128917192777) (lf 9002947947960004640806) (lf 62128917192777) (lf 62128917192777)) (lf 131957436268750)) (node (node (lf 1225023080250851340) (lf 12483584058) (lf 1225023080250851340) (lf 1225023080250851340)) (node (lf 1107989974220062870) (lf 122606285029384) (lf 1107989974220062870) (lf 1107989974220062870)) (lf 1826967) (lf 16712130803)) (node (node (lf 84122774184073) (lf 1008900884195442704) (lf 84122774184073) (lf 84122774184073)) (node (lf 1581217) (lf 8707800026287440527368) (lf 1581217) (lf 1581217)) (lf 123160135106764) (lf 3326223)) (node (node (lf 1368227) (lf 954863182198259740) (lf 1368227) (lf 1368227)) (node (lf 15772278987) (lf 1098966279941685268) (lf 15772278987) (lf 15772278987)) (lf 7047274535) (lf 3440973))))) (node (node (node (node (node (lf 155655) (lf 3457359) (lf 155655) (lf 155655)) (node (lf 1315106069256880132) (lf 954868679756480540) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 42336231399437) (lf 801722101290909716) (lf 42336231399437) (lf 42336231399437)) (lf 16577847527)) (node (node (lf 13490069641) (lf 3473791) (lf 13490069641) (lf 13490069641)) (node (lf 92487031301390908245950482) (lf 12080627764) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 123709085573325) (lf 9002947950159027896362) (lf 123709085573325) (lf 123709085573325)) (lf 62129856946257)) (node (node (lf 114908697059469) (lf 12885450816) (lf 114908697059469) (lf 114908697059469)) (node (lf 66524816023607) (lf 950373879711924232) (lf 66524816023607) (lf 66524816023607)) (lf 1777753) (lf 1117028513516142774)) (node (node (lf 720660063086346376) (lf 116557896908816) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 1614019) (lf 9003074032256896827400) (lf 1614019) (lf 1614019)) (lf 1843423) (lf 3522833))) (node (node (node (lf 1597587) (lf 3473755) (lf 1597587) (lf 1597587)) (node (lf 12282290311) (lf 102265185058846) (lf 12282290311) (lf 12282290311)) (node (lf 114912724033677) (lf 104464342564920) (lf 114912724033677) (lf 114912724033677)) (lf 136905372803273)) (node (node (lf 11476787339) (lf 878304192119652376) (lf 11476787339) (lf 11476787339)) (node (lf 3825639475) (lf 112163071557696) (lf 3825639475) (lf 3825639475)) (node (lf 132505178546321) (lf 9002947961154144174142) (lf 132505178546321) (lf 132505178546321)) (lf 16175177937)) (node (node (lf 46731190509573) (lf 864791194952532022) (lf 46731190509573) (lf 46731190509573)) (node (lf 102816351084699) (lf 720652915320127496) (lf 102816351084699) (lf 102816351084699)) (lf 16711950553) (lf 1040507)) (node (node (lf 12550627475) (lf 954846689523630104) (lf 12550627475) (lf 12550627475)) (node (lf 7822338331541218279556) (lf 936825693676175372) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 876645) (lf 3473695))) (node (node (node (lf 13221568645) (lf 3342697) (lf 13221568645) (lf 13221568645)) (node (lf 1342130966965346338) (lf 9150449838557864919070) (lf 1342130966965346338) (lf 1342130966965346338)) (node (lf 100949364644900102929432590) (lf 1071971071261786192) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 16846250155)) (node (node (lf 918813498284261508) (lf 102265520603164) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 134702322573477) (lf 15033417824) (lf 134702322573477) (lf 134702322573477)) (lf 102762974726248130400632852) (lf 2007157)) (node (node (lf 954862087250813060) (lf 1080971125838446656) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 1423172670513905692) (lf 936836692550746120) (lf 1423172670513905692) (lf 1423172670513905692)) (lf 1810643) (lf 16711950529)) (node (node (lf 105014166282383) (lf 864774699795087384) (lf 105014166282383) (lf 105014166282383)) (node (lf 57729796874309) (lf 87970460139534) (lf 57729796874309) (lf 57729796874309)) (lf 1925315) (lf 3162419))) (node (node (node (lf 13355786375) (lf 3375481) (lf 13355786375) (lf 13355786375)) (node (lf 15906218125) (lf 1116991675178090548) (lf 15906218125) (lf 15906218125)) (node (lf 62127843434569) (lf 8560226089090658467876) (lf 62127843434569) (lf 62127843434569)) (lf 1080994217999302828)) (node (node (lf 927820697673220230) (lf 878307491057238046) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 93696104703966975552176150) (lf 1080966173606936634) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (lf 103367511432038938879508502) (lf 1117027414004498612)) (node (node (lf 12282224791) (lf 6715299469142098378768) (lf 12282224791) (lf 12282224791)) (node (lf 105015911309471) (lf 936823494652919816) (lf 105015911309471) (lf 105015911309471)) (lf 794717) (lf 3326211)) (node (node (lf 123708011454609) (lf 13690830876) (lf 123708011454609) (lf 123708011454609)) (node (lf 8560262138234951729288) (lf 8707800029585975410702) (lf 8560262138234951729288) (lf 8560262138234951729288)) (lf 15638241477) (lf 3178821)))) (node (node (node (node (lf 1106053) (lf 3391829) (lf 1106053) (lf 1106053)) (node (lf 15369347237) (lf 954875276826345500) (lf 15369347237) (lf 15369347237)) (node (lf 100344827939109294114947140) (lf 9003056024455457079316) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 9076870068535266164902)) (node (node (lf 1006739467) (lf 107215269134371) (lf 1006739467) (lf 1006739467)) (node (lf 133602945179827) (lf 123157516910646) (lf 133602945179827) (lf 133602945179827)) (node (lf 132505178595529) (lf 1062963868517138488) (lf 132505178595529) (lf 132505178595529)) (lf 1657386792662171728)) (node (node (lf 14026940557) (lf 13826023502) (lf 14026940557) (lf 14026940557)) (node (lf 11511308769138242404404) (lf 122605076414478) (lf 11511308769138242404404) (lf 11511308769138242404404)) (lf 5973385241) (lf 13872496543863466164312)) (node (node (lf 972865490711117960) (lf 7527082309176361648144) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 46734412161093) (lf 7674485122781442850828) (lf 46734412161093) (lf 46734412161093)) (lf 12986944728738600517712) (lf 3375385))) (node (node (node (lf 1409359877) (lf 3440993) (lf 1409359877) (lf 1409359877)) (node (lf 1035927981061849222) (lf 136350046027806) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 130305886822541) (lf 130852622024760) (lf 130305886822541) (lf 130305886822541)) (lf 1925227)) (node (node (lf 7453250302387237781643) (lf 918841536568459288) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 3557187605) (lf 131954281152576) (lf 3557187605) (lf 3557187605)) (node (lf 8855446076609906933904) (lf 9003056057440805912656) (lf 8855446076609906933904) (lf 8855446076609906933904)) (lf 1974505)) (node (node (lf 83418980840616371656237060) (lf 1008913531129298998) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 1126004372998078618) (lf 8559919828922833928200) (lf 1126004372998078618) (lf 1126004372998078618)) (lf 16711884953) (lf 1007733)) (node (node (lf 1946378253) (lf 11543969816) (lf 1946378253) (lf 1946378253)) (node (lf 1630279) (lf 7674701295563557027852) (lf 1630279) (lf 1630279)) (lf 942147) (lf 3195173))) (node (node (node (lf 11074183301) (lf 3342701) (lf 11074183301) (lf 11074183301)) (node (lf 102815948431499) (lf 12215222326) (lf 102815948431499) (lf 102815948431499)) (node (lf 131405532684431) (lf 1071986464424575084) (lf 131405532684431) (lf 131405532684431)) (lf 7584194667)) (node (node (lf 1171471) (lf 109964249595932) (lf 1171471) (lf 1171471)) (node (lf 134152566751396) (lf 837768495193604148) (lf 134152566751396) (lf 134152566751396)) (lf 8117540287063797563540) (lf 8121131061)) (node (node (lf 2080563219) (lf 109964250038344) (lf 2080563219) (lf 2080563219)) (node (lf 69823350956091) (lf 738665109437841416) (lf 69823350956091) (lf 69823350956091)) (lf 1827019) (lf 16644833472)) (node (node (lf 8191210140627843104918) (lf 1080950779503951900) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 99135754527527676485877828) (lf 1062937482520002574) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (lf 8929278100447367282850) (lf 3424567))) (node (node (node (lf 13356032135) (lf 3506553) (lf 13356032135) (lf 13356032135)) (node (lf 1974445) (lf 102266125140026) (lf 1974445) (lf 1974445)) (node (lf 62127843434513) (lf 8707908128071660404772) (lf 62127843434513) (lf 62127843434513)) (lf 69826438324303)) (node (node (lf 1187857) (lf 107212987940894) (lf 1187857) (lf 1187857)) (node (lf 135802505322675) (lf 9150503900445091135552) (lf 135802505322675) (lf 135802505322675)) (lf 2023641) (lf 2023543)) (node (node (lf 31337759301641) (lf 918813493921284112) (lf 31337759301641) (lf 31337759301641)) (node (lf 105565935550622) (lf 1098953083654176776) (lf 105565935550622) (lf 105565935550622)) (lf 6241820701) (lf 3293449)) (node (node (lf 1008911880453079184) (lf 16107044892) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 7181279307) (lf 8781713106670514438158) (lf 7181279307) (lf 7181279307)) (lf 15906676901) (lf 3293511)))) (node (node (node (node (lf 1597573) (lf 3539285) (lf 1597573) (lf 1597573)) (node (lf 125906229502117) (lf 1008919572671741980) (lf 125906229502117) (lf 125906229502117)) (node (lf 100344827939109294114897932) (lf 936838893184614436) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (lf 66528037642313)) (node (node (lf 2885804043) (lf 900827137522073616) (lf 2885804043) (lf 2885804043)) (node (lf 133603213631667) (lf 109963645616186) (lf 133603213631667) (lf 133603213631667)) (node (lf 123709085556937) (lf 1099005860212703288) (lf 123709085556937) (lf 123709085556937)) (lf 16175194349)) (node (node (lf 3422724115) (lf 16644595832) (lf 3422724115) (lf 3422724115)) (node (lf 4228341811) (lf 122608701145156) (lf 4228341811) (lf 4228341811)) (lf 8120901705) (lf 13872496542763149099064)) (node (node (lf 1946378251) (lf 864770301748576272) (lf 1946378251) (lf 1946378251)) (node (lf 97926681115943859833552900) (lf 1062937482385784844) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (lf 1585320401457315920) (lf 3522841))) (node (node (node (lf 2483134469) (lf 3539297) (lf 2483134469) (lf 2483134469)) (node (lf 1908903) (lf 819742002056183838) (lf 1908903) (lf 1908903)) (node (lf 8707800064226900869260) (lf 1044939577892864062) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 7449960491)) (node (node (lf 42333143965709) (lf 107212987154460) (lf 42333143965709) (lf 42333143965709)) (node (lf 3825639445) (lf 123158724870216) (lf 3825639445) (lf 3825639445)) (node (lf 1745107) (lf 9003074085033454960744) (lf 1745107) (lf 1745107)) (lf 7852679219)) (node (node (lf 99516071190661) (lf 878307492936286266) (lf 99516071190661) (lf 99516071190661)) (node (lf 532539) (lf 7010402333927667777544) (lf 532539) (lf 532539)) (lf 778315) (lf 1711434936395595868)) (node (node (lf 34636696838159) (lf 102264782405656) (lf 34636696838159) (lf 34636696838159)) (node (lf 13893181639) (lf 9002947933666353479692) (lf 13893181639) (lf 13893181639)) (lf 1990885) (lf 3326245))) (node (node (node (lf 1105927) (lf 3441009) (lf 1105927) (lf 1105927)) (node (lf 1053944578930204834) (lf 13691617356) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 8781650092566125265038) (lf 801730897383931940) (lf 8781650092566125265038) (lf 8781650092566125265038)) (lf 130307900154029)) (node (node (lf 9961593089371192508422) (lf 131954482479132) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 34638441930803) (lf 1116991672091082804) (lf 34638441930803) (lf 34638441930803)) (lf 729159) (lf 136905641320661)) (node (node (lf 3691175943) (lf 1080980471888609364) (lf 3691175943) (lf 3691175943)) (node (lf 34638576148511) (lf 747672308692598792) (lf 34638576148511) (lf 34638576148511)) (lf 2056403) (lf 3162371)) (node (node (lf 106113677910169) (lf 105564659515420) (lf 106113677910169) (lf 106113677910169)) (node (lf 114912455614661) (lf 7674611224670521081870) (lf 114912455614661) (lf 114912455614661)) (lf 7047258181) (lf 3244349))) (node (node (node (lf 13745036271621) (lf 3391869) (lf 13745036271621) (lf 13745036271621)) (node (lf 1581201) (lf 100067638165556) (lf 1581201) (lf 1581201)) (node (lf 62128917192781) (lf 8560226090190170095654) (lf 62128917192781) (lf 62128917192781)) (lf 1080995317913796814)) (node (node (lf 44531361882121) (lf 13087703092) (lf 44531361882121) (lf 44531361882121)) (node (lf 1107989974220161190) (lf 954868682575216704) (lf 1107989974220161190) (lf 1107989974220161190)) (lf 1728663) (lf 8523800679)) (node (node (lf 10330573028832560988168) (lf 86871082516496) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 12953575585) (lf 8707718961494147710984) (lf 12953575585) (lf 12953575585)) (lf 15101305045) (lf 3293453)) (node (node (lf 352291) (lf 1116991671687872540) (lf 352291) (lf 352291)) (node (lf 13893214411) (lf 87970862792724) (lf 13893214411) (lf 13893214411)) (lf 9003074085041038983332) (lf 3342667)))) (node (node (node (node (lf 1597575) (lf 3490135) (lf 1597575) (lf 1597575)) (node (lf 1324114369164140578) (lf 11544018974) (lf 1324114369164140578) (lf 1324114369164140578)) (node (lf 112713566560397) (lf 855777398426681386) (lf 112713566560397) (lf 112713566560397)) (lf 136904835915977)) (node (node (lf 10403029131) (lf 89620398440472) (lf 10403029131) (lf 10403029131)) (node (lf 8929043885775664726162) (lf 131953878499386) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 123709085556881) (lf 8560172060188781084734) (lf 123709085556881) (lf 123709085556881)) (lf 1974511)) (node (node (lf 1220629) (lf 878307492533633076) (lf 1220629) (lf 1220629)) (node (lf 105015911276699) (lf 130856044986478) (lf 105015911276699) (lf 105015911276699)) (lf 14564368585) (lf 16712114393)) (node (node (lf 3959676955) (lf 819738698689249304) (lf 3959676955) (lf 3959676955)) (node (lf 117111478853765) (lf 8560027917512914272268) (lf 117111478853765) (lf 117111478853765)) (lf 15101272225) (lf 3522845))) (node (node (node (lf 4630814725) (lf 3342691) (lf 4630814725) (lf 4630814725)) (node (lf 1908873) (lf 8855274911780210950174) (lf 1908873) (lf 1908873)) (node (lf 1695823) (lf 1071964474192019524) (lf 1695823) (lf 1695823)) (lf 15906726059)) (node (node (lf 112711552835723) (lf 1597468) (lf 112711552835723) (lf 112711552835723)) (node (lf 3557072917) (lf 131955623329876) (lf 3557072917) (lf 3557072917)) (lf 1744981) (lf 16846332147)) (node (node (lf 954846693886673028) (lf 107214866989114) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 4362510365) (lf 666607515399782408) (lf 4362510365) (lf 4362510365)) (lf 614427) (lf 14093884496544365527102)) (node (node (lf 10551960982613777367054) (lf 6863008534118911098904) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 13893165191) (lf 9003083041655174840332) (lf 13893165191) (lf 13893165191)) (lf 1990887) (lf 3162411))) (node (node (node (lf 2617368583) (lf 3539313) (lf 2617368583) (lf 2617368583)) (node (lf 11611234445) (lf 16107536496) (lf 11611234445) (lf 11611234445)) (node (lf 53331750412365) (lf 1044925280483213348) (lf 53331750412365) (lf 53331750412365)) (lf 1080994218402152652)) (node (node (lf 113810124955787) (lf 819744752982736926) (lf 113810124955787) (lf 113810124955787)) (node (lf 34638307680279) (lf 8265006136212335362102) (lf 34638307680279) (lf 34638307680279)) (lf 974931) (lf 136905641205941)) (node (node (lf 12282175639) (lf 131954482593904) (lf 12282175639) (lf 12282175639)) (node (lf 11732417495893935570974) (lf 801715504221143048) (lf 11732417495893935570974) (lf 11732417495893935570974)) (lf 2056347) (lf 3252619)) (node (node (lf 123708011454623) (lf 12214255644) (lf 123708011454623) (lf 123708011454623)) (node (lf 128106595131529) (lf 8707718964792682594318) (lf 128106595131529) (lf 128106595131529)) (lf 7852564517) (lf 3440961))) (node (node (node (lf 13490004103) (lf 3359103) (lf 13490004103) (lf 13490004103)) (node (lf 131954281644176) (lf 113261777895476) (lf 131954281644176) (lf 131954281644176)) (node (lf 53331750363153) (lf 7674701312056231444522) (lf 53331750363153) (lf 53331750363153)) (lf 131957436235982)) (node (node (lf 1225023080250851336) (lf 12482797626) (lf 1225023080250851336) (lf 1225023080250851336)) (node (lf 9076653868811560468630) (lf 74772361183240) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 2023623) (lf 16712130791)) (node (node (lf 88520954929289) (lf 98965710602256) (lf 88520954929289) (lf 88520954929289)) (node (lf 1597507) (lf 8781587002582412951560) (lf 1597507) (lf 1597507)) (lf 794719) (lf 3375377)) (node (node (lf 1400995) (lf 1008906378532012060) (lf 1400995) (lf 1400995)) (node (lf 13893197963) (lf 6567779561946705330196) (lf 13893197963) (lf 13893197963)) (lf 7449927751) (lf 3457357))))))
set_option maxRecDepth 524288 in
private def p20773 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x7cc10147bd8f5a001c5a8803703e61ef41014d43806e35062ec8cba99db01446764d3f8352069c0144d3d83ee1ee43df8221000a092269dc6c10fd134e644088669a6f171433c47578eae003269acb471a67071c1b64d2d8c02087a691c1a7065d1a6630186990cf1344e0e38b468f8f072c07146478c8e1582217c42f07591e5e43887c68edb1db43cb4a658ab610e2427c3ad16f120fe1c383ac8fa301bc28247598eb2348a3b4c769109d1f2643887b88f7b0a9c5b3475f8ebe1ef23aec5b10ed220fa3adc633048d18fe34186788b5f197c31d863d0ac10fae384874c862718e433c42c58042093c15042878d821b9a003cb67058a2d0415b800680971eec43987c0800f08c41438b73000e2e042f9831303f6012c18a831716c20b1c689404b86260b145a0804b165a06c44ea404b96b20c4c5b3828716e60b740038b810be607d41628b4103f6012c10c823d058e2dec5b085fd022e34ca143cb5903ea0b145a0831316ce18fc5be828716ba0fac015804b00a62cb45bc84370362024c2ed840d14ca1f4405e8b610ee6045c16c831b0eb21f1c14143eb800e2e041438b5d0be62d640fa82c516820c4c5b381fb043208f41638b7b16c217f408b82d9063634ca143c007170218fc2f98b5903ea0b145a0831316ce07ec6968219047a0b1c5bd8b61022e0b6469a808d014e028459c8b2d00be00d41f587bb0eba1d6c3e4800d0b5e0a1a69acb4116c2045c2fe81f504aa0c54699c2830f921d743dd821e9a5b2df40258053165a2de421b840d14ad18fe5ac8007170217cc0fa831306f21aa4330862f0c7218fc5bf8b5d0c0234b22f7c7c10eba1eec688400796b2001c2f7823d16f534c669487728bdf0c4c5b382dd16e607d42fe873316fa17bc1bc86a90cc218bc31f8b5d1a5b10f459c80971a221eec3ae87c104911d8e1c380530bea0ea22eac38700a617d41d5400796b207d41628b4106262d9c11e8b7b0baa1c342fe8007097e13045bc838700a617d41d583c30c3a210442287590ec61ee43ea83eb00be2ce4698878b8d521ccc5be400796b208f45bd85fd16ce1c342ea86c7058a2d045838d2d16f20e1c02985f5000e186430e868307860eac1d4857b09a2148428e8b4706fa1d52003c70d03ea210442188450eb21d743b187b90f161f541f5830f0002001a696c23d16f617f45b3870d0baa07d41628b41007a34b434186191082210c42287590eba1d8c3dc878b0faa0fac1878007800e0d0c0964d2d858a2d0401e823d16f617f41898b670e1a07d469687590f72087a698cb67061e0dc421ec43d168d34b61c085d50fce21041cb86190806194c3328b7c9a5321c43df443d821209fa162c31316ce07ec027843d16fa17bc10c8231047a0a9416282cb16b22dec5b08b8103ea17f416c86b70d52198431f8b5d0636087c1428d258f7621cc3e44d21821a2d1a21ecd25009e0c4c0fd82190be61fa221bc43d0a9210da189c26504c609745be8b2d16ba18cc0498d2106262de4694823116b22d9c6968b411a62051426587e89a6307dc08a811b16c20c6c16c824b0f86219415387cb050534be29683e89a5b2d9c59681b1056e2772695c1c703d134a61898b790bea09945be8263165a09745ae8d210c660a946928b411a4e2d8416387e88eef20a43bb4d27806a06c41c3809303ee0c6c08b824b0f7e1d643b98789017a04b420184bf0759349616587e98e662e02189c263165a09745ae809304ca2df431981f70bb6103401c83130fa22d8418d824b0f7e1d643b980bd03621ccc5a082cb17011f4601c8381058a0b1c5a08b810362130405e83970eea21943f4431384c62cb401c826516fa10342ed838104ba2d7469080930c6608f45b38b7b1a4a1d643b987d10fce212405e8397072a19540d884bf06860d1430b8b41062605b40a34d2596fa2cb4049863303ee348e3df82489a43024c31981f703f6004c0158053042a013c5bc8b410702176c20681b1017a1dcc3ba87590ebe1efc3f4824b072e0c5418d84c116c22e0468fc6c10541347613f8d1b86ee2d1a68cc84d1a2f21943d84d158bba00ec1054d138d820a84009821890771d7c41d85b08ccf15dc28e85a28ccb19942da86669a2307dc02f82209a1f1dfc075c8810f4103a6074801901d5343615f8b4095a71b3c5694d0b80b617f41104d09815a1582683c6c10bca1b92682c0a70c7e096a340c6390d011fd642d87f49a07161c29284a50b4534062c384b70a3a141267fc587090e0fdc2294cfd818e15e40f74cfb8142097c0624cf98c8a19ea67bc31d0546171412d4cf5866633ce396872b0b9d33c666681d519df068c01443eb8bfa088a1f2c3eb09da0f92676c387099617c41d64ceb8c8619042b04ce98a5a0632673c82d19cb21e44074ce3834602ba670c56f098a06cc408879d90da1e7266fc5690366164466ec79b10f220b266dc3ed082133661ff8458901307ec0fe82408ed71dac4044cd78272062a66ac3f7086519fe322825a8cfb19fc2de867c99a71e84440878e99a314bc0c64ccf8e7a0cb63d488351111063e3248560830f063c278818686570cb42af832a999b05840d081d4999706940e74cc98a360c243894cc786a2330a662c57f0a12158c2c94cc382aa06ea660c57f090614542cb409f813e028c2b04cbf83ee0c641234cbd82360a7a65dc1f3040d) (ReplayFast.packedGroup 6 0x182434b822f0cf6006c03782a308a616dc2108662819b0324105802b0f5a21c43df800716a207cc31980cd011a0922066c0d9019a087c12986330192082c01587ad10e21efc0038b5103e62de2066c633000e2d442ee80c9041600ac3d88865109a1eb443887bf043e03640f984030caa1a0c1bc843d1672025c1258337067a275a064c21f01b22d9c0038b5103e60c5418e8b5d056a00ac3d687b110e221943df884d019a2df42ee86330496023404b8b39020a032420186550d063472129c0c9167103365848b07043e0c8418f843101b20332064c1051aba0322066cd210197032c00880cc843f087c5b980d916ce0dcc529421f86fa2d1a105cb67000e2d4415d82bd168213245c040d984a62d741308b7d0fd21b040038b5103e62d9c15a825316ba09845be85dd04be2cb401b820b0f6621443c680d902da0804302834706e60d0c5b9831d043d1816360800716a207cc5b382b504a62d741308b7d0bba097c596803704161ecc428878d01b205b41008315067a087e2648b41043e04ac08a82a289930804264434796ce094c5ae800716a207cc15a826116fa177412f8b2d006e082c3d888650fae0d1c0d88b4716820df41648a7a84a72d9c0038b51056a094c5ac802b0f5a21c46a58b7f04da09ac5b3800716a20ad41298b591a36169459c8243160e2c24695863904d202745a381c706da038c18f800f19fa33aa187c63904d1094e5b3800716a20ad40f9826d00561eb443887bf04a618241878b7f16720da631b8b7884a703640b68b67000e2d4415a802b0f5e21cc3e982530f5a21c43bd87bf04de09ac100822f00ae01ac59c860516e6025c0038b5103e6091412483150c5e18dc1b48cbf16fd181604b83490f75094e5b3800716a20ad416a82eb061a0dcc5b940d98402094c5ae860516b20364035826b04da1ef43e0c30f045d1ef63028b5904a62d745b3800716a20bac5b982b506e60c6453d828b15290c3e0358b67000e2d4415a802b0f5a21c43df85bf045218245bf863700762dcc18780211a250c3e100800716a207cc15183150496023468940d99672094c5ae80970c0a2d641878b670402001c5a881f3056a1eec175802b0f5a21c43df877b049209143198637062a2df45bf86970c1219ec117843f04d6015c06c81b506d100ae0038b5103e600aa3ddc00716a207cc5b98319048a1f0c3df886510e21ec43de8205165a17741338b7c8c0b094c5ae8b67000e2d4468d860516720ad42d2c05f03e61eec11085a50b5608146ad8b788f7707cc3dc87bb10e221cc3d687c1040a169c5bc4d1b800e2d440f98b7305ba0ad46b288710f5a00ae1028d4d040617745c0802b16f9181668d8605168d34ae34c82409a3f02a422680e30bf301a428244c982360b2468f430f84a62d745b3800716a207cc31785f9165a099c5be85dd056a0c3c5ac82050f5a21c43dc87bf044a2dcc2648b791672041468d8d3506ce07a45a34b79812e0922264c25316ba0c3c5ac8b67000e2d440f985f9165a099c5be85dd056a08143d688710f721efc1128b7304d62d1c317800716a207cc124875b012e0c54264484f8c0234f2112c2dd04490c3e5b3800716a217e459682b504ce2df42ee825316ba07cc102862f000e2d440f987ad10e21efc187824b062a1faa187c7af10e61f4c5b3800716a20ad42de8201012e2ce4035822f04d609bc16a82eb16e60dcc1f5830e8fd718bc0038b5103e6092c18c875916e517e6317825316ba2d9c0038b5103e600dc04982b50bf2351a3acc2eb085d18160848d2a8bf31d643d644c99672071c1b443ad8f1a21443d942c58aee134214ec7010a5618ac391425396ce08040038b5103e6098412f8b7d165a0ad42ee803704161ec43d9886510a221343c687eb1ac22d040d88d3b043e0a8c14e80210026009c08a82d304b619fc09685b50c5e2dfc25f82530caa1a14372871d16f5094e201840d109d087e16a825f165a2d040d8800716a207cc1308b7d0bba00dc5b382b504161ec443287750f5a21c43dc82011a5a0044012808d04a60b1405e82d3080610345bc85f1075a0ea42e784c90bf20ee41f48605043e2d62696c2d504be2cb45b3800716a207cc1308b7d0bba00dc15a820b0f5a21c43dc87af10e61f4c100867f16fe34b45b9837316ce0c3c3848b4706fa09bc3a64d2d85aa001c5a881f305d634b45ac4d6184c22df46b082c90fd135a610082eb054633dc2df8019045d087e0f9821e9ac3046c1308b7d04be2cb43f582011a3e1fa23f5c00716a207cc2ee803716ce0ad410587b510521fac3d888650fae0c5418e8b7306e60d1c39981b117022d04164811b027a05040288d609acf029c12c4d658f721efc1124d638bba32ea6b0cb79097e357e1c0840d072d35760078d139a26038a6adcd290f59356641487ea9aaf16cc33c4d558f921eb2218c421086215826a9c5fd0c3902860508254844b0c6412382450b5600141124d51885a15826a7c093017932fe33d81b5087e0362217c2010b7a1714117801b054500ee31b8cbe805717ac0038b51005600fc01d803716f22d045968387099610ba6a6c1f30bbe0b041024d4b8c0218dc69e4d0d8d06197a3dec7ad000e2d4401b87bd16c2351c6868cba9a93014426581449a1b0a940038b510ba2177c2f08b8116f21b0437584cb1a19351e0038b511a8b)) (q (ReplayFast.packedGroup 6 0x1aea410c8610d7516c641c85b0903f20f42d84543904e150a40ec8250a85206e41085428fef208c2a144e7903a139a3f7c81f09cd1d9e40d84e687eb1fdc1fa43b58fde0ed2006c76700191d863b0800c9ae31bc4394819f1ae1088e0fa82228b1f15fc2c74dab82aa06ee2c281ba9b5314542c8c57f0b21133628f857b09991d062c1874099931bcc6644cc78b0a331a5aec58716b9087e2c5821e84a7162c129436983ee0da26b3c1ff1acd34160ff8d0499b3162466c467f83fe19fa10cc1fb04310e961c383a487570e1c1d546c589761b1208ec4bd023908be0fe822e84ab07fc12a45a38b0e168a26ac4b709a9133e25b84ce89a712dc2694401871610021d3c387074d0ea61c383a888a7162422943c187120f0212dc1ff04b509660ff825888ab162422a44518b12114222bc58908ad11662c4845896a3001c5a84b6180562d82150c20105410a8e10082a2853f080414f429b84020a6a65ec2011979369e0af8cd083a7162c0e941cd8b160732665c58b1995073e2c581ce83a3162c0e84d9d8a4a36726bdc3671af533362c58ccc83ab162c0ea4da5837214fc2214491876e12441f44da387ee10e26d0cd4b0e25367e1b3816705f136762c38579092e168a6cdc19306593666400887c8ef70ec466d83d10ef61fea6cbc15f03151ea62bf87a89acb146c2ba8d648b2715fc2c94d9587ee15e424384329b2707643d8487f85160b323f9c585029606ea12bc25706e91f9643687f28f3f1f943cf48659102160c43f873c8f9721943e541998ad21ca40cc835b0c0b181426d84d9199d364605b8b949b1f1bcc38a44c5896613126c6c1250c190d1e2c283469aef15cc6bb4d8b8d2621ac43688569b1307ec1674765801a20a43b24d878ad2064c5bec58516f936160d483fb0ac1360e1608c5c998716141ae8cc2902b12cc08f84c6900320d440a47878fca1e1a0bcc881100105c60bc84db02e11b46259850d02521b442b784c6899b12dc2664d81816e118c07e420b896e082a42cc85b10b134d62878d3489a312dc2684d7186b6333e2c18cce8f3b146c6b847938f261e740d94d7f8a3615d425981250d9a131c6aecd5d0e25359625981251ac935f609d8135005135ee2c58167034a07526bcc50109fe0be26bbc0b7036535d61fb85609ae7157421d47d78afe159c39387d6901f15b44074d7182ea0bde064871285eb0bd428182f6901f1c9c37884b30a1a1b344074d139a261c3a667cccf037535be0af8d6d8a4606226b5c54b0a9a0cba6b4c4b31acb1b3426347b18b161ec21a3c1bb068e0dd26b0c6170ca6312a407c4c7101e205443c883510d2220c43e870f0e761a1439b4d5d99ca21a26abc4b3071e130a69ccd3905c91f3644087cc9a9b21a43894d399a721f326a5c7d310cd2066440881909cd1f863f083748f7315043dc47e38fca1f8a6a3c887100f216c4034d3d824a1b343064d3b80f205da69ac12502e90cb62c2835d06592e5e05b8b969a5b144c2b485928faf1cf43eb859289a304e42684d2b8a2e185c38a4d2185160b422c7c51108fa163a68ec28b05f5346e25d85609a2713841e94cfd8e4e1ee2675c07902e532fe2c58cbe865b1c9c1968cc299a7144423f8590997f0d8c66547a98ad21ea2162c4b705892df63d4814b106e06ec3d5c7e50f552d762bc849f0b451f3e43687ce96b315a428a87a902ea2ce64178b2d90da1e4a593c6ff0dfa173a196c32d0f71095e12b887e9613112c33d4b07896e15ec26849d7896e1342266c399099921de25b84cc906720d4419484f99a605d2408c6d90dbe173a3f8c28b06551fae145832e8c0b160c30247a18b160d940b381ce8c0b164c41588810f4221fc30247e98a5e10c2306c50f096618323f0c833106a1f82331c663101d1f5e41587d3910221fa3e0c0f103651efe38081670f7b0a2c17c47bb8b061be41a9873c8f73160c37c835d0e791ec61b3816719951ea628a85928f370edc1f4479590f221da3c5c0b700f22c9a3bdc8790fe1132629784c88d2f21b44084667896614242638ce71989198e43c88828c1b131c0ba860b901e21e43c846058376139439e44c983ae10f60ad81888863057c0c4442f906a1ea2210c8790f350d1e3d0825791021f72129c15b1995092e2c38666843f068c0e74207807e081a105c57b0732133a101c30b0a3605da06cc60d0c161412066c6450cf1032643788350f2902ee3cb87ac81430414062402b96ce001c5a882b5000e2d440508b2d006e087c06c81f300560c5418e8b5d0406024c3d687b110e221943df8775049618bc319863716fa2dfc34b80c9080602ec0778d1c8193355c331402b80561eb443887b9019a03245ae40cd843e0364100800716a207cc12a82570042029c2e282a31ad22ce416a8b5900be0872064c21f06f200ac3d688710f7e028459680d9000e2d440f9809301921e2c34f8b8116fe132431b8b41049606c419b89d68193087c1bc802b0f5a21c43df800716a203640f9827f168e042459c85a506d22d645bf82eb085e182433c40a18402036406480a116ba03345be80c9041600ac3d68871043e08041298105068e2dfc31b884f16b20bac03587c0868f041410f80d90d2e347215dc6030481094e0668b7d0192082c01587ad10e21efc10f80d90402001c5a881f316122ce404b85a516b20bac3f5836916fe) (q (ReplayFast.packedGroup 6 0x133a677c1cf03a607440b28cee9673027407343ef88f6392a1dacb391a69017629c83ed07de206440f805d076939de39984148c37186c73ac8230f6d39ce2ad84329cdb06940e84087810e0f8a608c5d9197635541104bf597ea0abc7364bf597ea0afc60841cf834205840e746d58daa199a6ddc5631b7539c61b181d09cdf1b1c3ce4db582ca36d25bcc47307da0ec45bc49c98a1a145c4e44d5d8d9a35726c6c56f029a36326aecd5d098539b61568bf29be30ec46f84e6b9a2e1dd2734c04f0be60862733ce67144a0d6c5444e6786b20d74513484f8296213c3f94e6580a220fa6f8c0791be105060a085909cc705340ba4e618de237da72fc38f098939761ae8a8c9b431c9c6d0873c9cb7146c4108b2d0e2a13940ba4e598d8632f272bc5350a66333a72ac2510b9d37de28686cd0ada37da619c38f1865394e24185948603048c180414786c20a2c6b5414190ca20aa009c14700260502728c479016e2142112c1250449393e36687129c9b14ac31383e08f830df4529460d824a18323cfc14b0326143c092856f0c16131c406881701d61e7c3e081b880e71d1c530400d8eba01cc0064ddb86ca376a724c1251c91392e32984149c930c243064a6f867a29ba723c233059d0c0618081748ce719cc4154e4585ca1f343c7448989121152721c047107d39062f986e49c7f052417c4e3d906e1e1c07f4e3b8ac61642064c0790c2e032271cc4f109de0d843de419f833e0d6c39486049c6f1c9c37887370e1e1a1439d4dff81aa37fc2224e3581aa03ea719c0d5037138c610487ed0f6d38be0148dfd8346037c0e64db98cda1c9c3e98dfd0e7e033c1a481d287830f042824cdb8ad6336c6dc84c29c571f9427383d3029238aa701ce0303712e765d382bd173938b61fd843a99bb33742c9430386061c4a715c071031938a60af818c9c4f0edc2284e258a7a1052711c8210fca0f3a6e7c6531b9e103a710c5030311387e2ae84389c3b17c41d54e1b8ac61424238838f1b6d36ee6dd84c69c330eac2f6843899ab122466a4e178106063214bc2970d89385627685010315384e37c8db09c230fd40064e0f8c4a173a706c52f0315382e2fa883e9c13140c0c64e07900e20c2702c15b0319380e27184429b570d5c0cf8daa9c0319b4223844509c637fe29f81b89bfb1f4c0bc8dfb8e4e19b439d84e1088d33c61c686c710ed2ce659c8cf09bbf02dc6ef4df9829a0c2469a4df79aba131a6fac6690e7536666cc87368fdf160c0a686f90fde222439d4df38882351c39d4df1829603540b98def965a37426e4c48f1b9137b61d880d51bda3742305c60b098d37b63f283d287a31f941e84deb882a373e29e873689ab19b433e8c4e87ab146436384d5071a0f546e783d09bd3156c21d4de38e4e1bc46f14de7900e1e9a40ac6c710293796393873a9bc719b439d4de1808e010421b4ddf8ae610843fd81b30a7e10426eec703051e1b12661c53d0e751ee62a0873c8ce703ac3e987b919850ff61fe867308a1376e0d2828b1af60cbc195872d1acd209631885d30c36195441288429bb31c9c6e3c6f10e750ca619485608193371c0648d8e9baf06940ea4dd5871a0f826e9c5bf0dc937463d2880510c5194632887369b9f138c38681769b9b138c1e84dcb8de21cf26c7c3091b1d37261db84529b8f053418481769b8b1bc43eb4d138c2e344a6e1c3f90ac1058e0b481629b83052c0c981b899cf158c3668cc519ce130a6dfc5690b26064c41580eb03711246043852b0c5612426dec4c51b77339441685929b731ffc4094db7898a339441685908ed71104346876b10b936d60b080289b671bc46d8c7270e790dae0e681a506d536be329868e9b5b14542cb4cdf8a5618ac66f83e69a9b17c41d446ed87ee1142374c6ed0b6e1ba2306c50f0d9a15b4263860d19ca13946a64da58a7e110a6afc609045d34b626a876305a5349e3b2881e800f00ac00382ce9a2b179c1d447898a3604946b2860b8c1605ca1e7c3cf0e1d1d5e3ab8788879f13841e74cf787da1102678c5691b51338614582f499bf13fc3914cd790ee275c09d83a899a71c8c1c68611079d2de6336844096b318ac1f248818e021c8a43cc6c70e6d21ce0218047099d21c6033850490db0e8443b416382c600a2435c2af1a4d218e2c08da4844b15fc5ac41f783ee0892430c58b19e1216e2598ce090a315fc66f46678ac6199a425c20119ed211e2bf8cd2840f1784103483d8afe34b241cc1f516f120d62ed8d5e8eb707dc3ad482983e63452413c52319ad06f62c281bc843b07d410e45978afe165a142c1f905090a260fc8288850707e4141422183ea0882124c1f7049109160fb8244848f07dc123424d83ee09321cac38107290e5e1c08396840b07cc10244438b02110a263c4b3098d130e25984c28b2b15fc2ca473d8b061cf20e0c585038106e62c281b8837f16140df473f8b061cfa39dc5830e75111e2c084468883160422044458b021112104c1f304111fbe41a87ee8f0b20d43c247af90e61eba412c87310951ffe42d87fe8f07216c3c146bb90da1aea273c86d09cd2086436886a903721e441047f790f21fda3fdc8790ff51f6e440881a87eb1f6c1fa48238fb6211a3f6c7db0fd90ed641483b48edf20a43b747d590a21f523c6c8510f1916c643885b08eaf21c43ab46bb90c6) (ReplayFast.packedGroup 6 0x1c52432c14b0de2219407587d31db50d1e0a5830b068d323e6478c2c8a6714cc7124ef38e0a0ef468048658616146c433878f0e260b0c58a43478de20d541ba83470fba15044324edb86aa372e6e585410fe538861a782571db5323e2d08c8e95c31bcc3788ae09c2f0e2425c8504823b0a440ac811c946f13bc71048d1840207f417d48c5869a28da461c4b30ad61fda38bc8d111a600a2388c8c5118600a226cc71109b21c5a470c15f1c2d237e46f88e100513bc604481868ed7194c30b847307da0ec43b54eef8a4a12342d14eed89da168a72fc56b1cbd28de1a5834f146d39ee2b483829b1f1bc473d4301829a0c02673c50919cd1aee28d8d8e896b12d435d481b896a206a1fac38507e925f62f8897c9dc31c9c3dd4ce387fe338a4e4c51b1391081e053825483e707cc1034835807220d2407c583101d36de28485631b6d3b660ad8ed895fb147457e4e69859639a276dc729069e372a69ec5751a793a260af8e889c9719b429e873e8c0b1c9c1aa86049627115c22a83bf1c95084e145821304222c4a76cc1d7197d3b5e16982cd0d821b92769c479082e33ec71d4ed1834a0732761cec305720b046304ec399360ad46384e4d91061e5439b4e438a3a15dc43b4b1d870e0e2c2bc849f0865021e1c383890a4a1294043449b89362c72707c3870b9616e429184cf10ee04e4373417d82fa14126d7c67908b1366648a8d0b8cda24620ddc4e503750c8e191856099f71ffc4184b1d870e0e24042852d07c52c6e1c383891c992c6629084ce962f14bc25c83890e02057c2824b1586163a0a589c2f5044e08a469f8cf3065d2c4610682ce81b7036c1ff8452961f15b46cc84c6961711ec6d74afd8aee133a4bec4cb07551d763108e0e89f313e452c44fb8326181227cc0d512f509ee299854116f903b611782408093162c1b880ed09f613e44be8ee31da209ec1b7875d05160b340248cfa92fb0dc44be823109f60dc41638ed694e308040ff833292d3192c2e741f583ea342a05dc0bb051113f673a861889f70dc42c5836d1dc613e607683710b0e162c7614439846a0bf2085c10b03dd03b621c896909f22c3458a837109f613f42c58ed306de0a2c17d80ed0eb925a621c83711dc23b6c0848373161d258e08480e8887313e421c476f85160dba1d6c12b075a0b8a27cc37109f23b6a2a7c76f0f6913e61b8827b1da110e64b180cf06e23b7c2a785870a8a1d3c3a8897512d225f427c811308721b7c3708e4292fb13ec2c384eb0e9e1d44357872292eb161c359875092d3161c354875092c7258c59083711dbe1a7c13f496396163b7c4b18b1089f32c5c585854f09f2151427586af0d521acc58d83e1163a10ec58c83c7081a29c24b1c58709fa162c275823b031a2bf458980f106e625d44b4897d1b0e258a588c3711dbe2c4476c86a904fd3bae1f6872708813ba633689e89dcf28a455480d513093b9631886548fd70d541ae8a8a8aa7272c4f9819f13c115462a985510fd53b7e1358ede9dc72c54770c37316253b6658e86311da21a0c76c4edf84de3b4276ec35506a60d3c5194edb8b0e162c0f74ed98d663aac2058b189daf154c2a884fb09fa162c19782fb06dd3b163938604845b08b417d435b952a28a41ad8ab280b7016c7624ed5812e0922769c58b06d9088e02d82229da3161c3a84ecf81de03a2766c5890cf93b2e31b82489d6b03bc063475d8b163ad41b7400b8512002c3ae4ec98d3e19f2102c7c30bba345c1024ec78d3619f2762c60104413ad675a836c9d8704340f74ec18d063a8a75fc6570b9d3af602f85fd04413aee34e867c9d73029c33f4eb7832615a40d94eb58aa6154475a4d8d8dc2363271dc5091c753ad614583329d671624758c6830cf90b8e01b8d4481db16242c580a700d603b2170c2e309ca0b82757c03119753ab6037806b08a53aae2ee8ea71a321952754c5fb0bb2186c7534b098c72182434a8b089d4f00dc65d4c079d4e301c15f8c569d4f0abc1568c0083c714a40f18b5c9d4b0ec423284429d1314a40f2818895f3144c2888af8853f1b0414f40418082040c7444ea38c72197a33ac675077a1142671c0df19c536362978139160e36342694e3588c638d2750c51108ca1642711c119014a00a2703c5170c2e388a220c46b0cda3a8439d84d909c2164470384409d43221c44488071066110426b85909d3f18943914d8d8e02057c391818b07bf011c2f383df075104460858111086924c64ab89311166363446b4e878a26165c74388309d3b0b4c08d82a29d37003c00d813e9d33070c05280e29d2f1e1c41b4e9580fa00a2749c4451d2314c42c84e8d8a0205840b28e8d08a53a3e0708e8d81be00a2745c04d1d130274063404f809e014c2674e578b82171c33d47578b6a19ea339c1550de6144c1ae8e57070719cc2c9402f805e1fcc0df853b032606740cd805909ce04b41c1875685cf07d40fc82e69d0f21643474e858f4e201c3d2858501aa0ec4273853908853a0e28d81748193146c0644cf18ae233c229ec53d088133c639386530a3a15dc125845b07da378c44187fb0f2a103c67887369d031b042f586e69cff14742bb887713ae014409e4e7d8a9615341984e7b8e4e1c4c6a5873a9cf3333473c81d510c215741df84529cf314040b284531c970ffc014420b8a3e082a69ac049009a)))) (q (q (ReplayFast.packedGroup 6 0x37d422c4ca3994a328c3428ca08d5b1824066453581aa11b435685970a6a14c426b81bd1bce3c12431c0a7081d202e26d880a908f14d42ca480b81aa202c22246ad88da165467d882a8d471c8c35686a3086d110e23680d50a22211c1d8882b088605e44314e4b81d61f4c39f87410a8206ea720c5f30dd53866395872d0eba33cc37f87229c131d042708e4a9c0701c466f4ccf877a114a13dc51502960d7437c838304f614d46674b078a422c1a40fc6cb0da6207a6d2c01f004a0e24071845299f705e407580d5037e06f42718da4882733ec2094e01841a0b326ffce41059937de24185968d1b185c3464deb887610dc1fb84ae9b9f0fdc22a4da980e2062a314c62907c112261fb84889aeb16246ba4d698746133a6aec0d51c01349608f8e6e9a37035468d4d1380f2344a68dcdff09c6111a3ecc83b0fb133761fb84851c4d110e3d380eb100e20ac74884429993162433a8cc78b9e33cc68d4b7d87da03547014a19837237fc29a8179105636a2507c7a701d6201c4158e9287a311941e88ea093f315a466e8eb693830ef428249a786722a524d2c4ef1c11230e09284c6880f101c46149a38bda20fa4d0c307061627024bec05112f90476098811c869b0d541a6499f823e34823d2c1271a4d0d4610081ff06550abe66387a506160abc1a8499b8bda17ac43b480b90161eac0dc4961805e09b452942e78b1a0b9a437c96110dd25c6410870e8cc736cc3318f2492c320cc78d45f980da17e236dc6db1bb923062b38b7c90ff1abc3aa485b8a1a393a1e7c6cd079d1fce2b88dce8f9f02dc1c7885a8e2714a4790411d834e04722d4ce19086916160408137030d122e24f824a81b7122c06d43c58e2606f21c0c3431e510d460a58dea805f00bc1b882e78e121d3a0aac33d136d00f62ec8208805f3c641528585005e05b429481550de23494441888519ca2084796834300c20b9c259850d0ada1b346b484c3007a1c3c08f84310312052427383c51de227e2173c34305ce092c4f542e786860d441738a0e86a3128c294857702723534439818685cf12a42498971199228520aac34313e501862bc849d0b4500f6366856d0a1a12cc2c286f3060e0d440aa86b71aba37dc4338381007a03ac3e68819198e06fc1738060868f04e412585770a522bf44eb85f11e1a061a101c24f0665066e14485a9041100be10183471342080c6928889085e22143e78b2d06aa1bc478c82a503360c2c0a58761005e3a0c3f986c705ce047c0c98d211181066e1018f1906e21c2443f819b1e4628620cdcf19040621fc79683430336269c12584931346258466489a483373c64101887f06e21c240cd8a1890ff3494442882111063394286856d0d9a35a41a186b7023e267c43f820d133528661a189a693430d0c4d049ab8bc208224d0c3371341080e10189bd13e60c2c0a58d3d1585080e79683710e12092c0cd845b0926128c4d5834312e628641018a0c93570d0c4d54f2d86e20faa795c34313cd3ca619b89e09e4f0d444ef440f80d6038a0cec40f033a1cda78dc5131e353c862bc8f209e4b15b46b44f219e42168a791c24b1e4312743a6484f8616213a776c579090e3bb43764f1f890e168a78ec5290b450e861d08e4287a30f444174f1b8ace164a101c14b04053c661a08e45868627721e7c473079d37ae379835103e9372e1c78dca879f15ac1c78617079d372e286856b09850f3e28b83ce8feb047c16943cf8986204c67287f510d20f3a664c0d507da0d5469288871112201c2178cc909c606fa200c649080134961aa8db29a1f0a2c5884cc988c6110a162c51d05892c5629283b7091a0f8a3dcc47502011e763fd87951bd51e3e3ef8374840701e406a83b11bde080a3b0c30b0a361bc41aa87b88e27343c07e46bb89ba1fda0cec38d0d8e390a0cdc24b09521d32030c061033606743b0878d02551ade37983070e250b963ef81f58616208459687cf0d76332458a820305ca0ba435b8117051234940fa476f86661dbc19842af86a21bcc0a582af05860ac47228e82855f1bcc0a58cc9055e1e72017c30b0296146c2c286f106aa1c9c39e8dcb110a2224433878f085e1c4c10181750d9a00ba6e5c0eb0fa6372a159c6f30a361f743ef87cd10422cb41728cc9056605d278bc2bf18c53c262d98f089e2b17042e587071c2d3c4e2dc85c10c5936be2e083890b8e0e2c6d74d39813a3c42157c2af1a713c4603180e29c17014c70547b98e26219c07587d30f721fca787c20d05a53a7674e82ce9cd339a43b18e429a9b14741628d4d15f93c361ee88730751105e056825a8827104c29884169a2b0f6c68a4d698a1a35a231ec5ed0c7a197a785cd590f6a07ca784c5bd0cbd3bde27884ef05f6234477b479d82961e72783c5b50b8a1b9a782c0d5088539363938e4c9e0716d42e286e49df316dc77c4f01829638ca726ce4d1b6513ae27585609dff1b0476d45b78b6e171432f4efd8d2e207277dc24f06613be62f586e485030c2437988210f9e332417286c705020b4207cc78301f13bde11380289deb352c6d94edd8bda3992181c6f3060510163ca8ce50ae2143436684c3080a230a76dc5f30dcd34b622a8459076e12c228fc51f13ad101620287368a3f147c696434d86a20d3456d48c59dba23145204e25801e00440714d8b8a4a12343cd47159b16) (q (ReplayFast.packedGroup 6 0x398e0c98a0f941e35da675c51919d537be06a84690762052c6f787f69cbf14646f6c0791bd91f462c6807287831f441e043358e0214120c7c18f0669131e2b684c68a1b00cc2864e4d810607ba0b5c01f004e05ac70b44c78a16131a71ac1b91056136c2c84e318a2a0c02717c1df0f6103a60e480a5198603a23aac6b30ea9028604e80a08ee31fb43b8807a9bf703dc4cc496d8d9e25b26d0c3c301150b960418cd085670b940a682b29ae3056c2c28493031a0624255807d026238ba6a5c13905891e9e3d5888b0f4e201c06a8dfa80ef01ac073400d80ee003268dc1f103de056c6eb4d119b6a1412223c3b108d2111a674c6cd0de236825bec125098925860f6896086531b346dd4327864e0ca2461c56f11851dfe05b8b7d0efe38d25f6c6e1160d0f561c68dde82e315bc09281b282df0f5408f817102e61c340b74605832618125f1c08103152cee37084d094bb01c47064a0f96fa1e623c7cb2d0f1d267e2138e8a90cb112c33e484f840207f417a450d8bae1432002c6010c6e001241cc7c91a5234442d588388f7f2fb45f183cb16751d862f1865e89270224674449185160d846708231059d10f6078817286af056c0e642af952a28a41ab8a8a80e7297403982af135e079421e42f7826e0152157ca5d055e287c03981df08790abe4ea82f714c201cc0c98a630f82052c6b88a510a3621943b08355055e2934363884f133e293a245c34314a50bde3a3843c83c70d9c3df407385ee078c0398a610a4e1d1c5ae827e80e70bdc52f8073091626ba17bc1e300e626bc03087490e8613c428e8a5314c6298452d802f06161bc450f885b1a363bd20f1c073135e078c3a18a6305ee29820f1c073135e078c5308a5f0917298c2458a0e83c712443a38a5280e701cc0f18a6080e7124c0398a5e89271d2421ec49314a501ce21e807314c5078e3a18a5f14c601cc52981e3092312446a541a38346073226ac03f1c620e52161c4d505863c5a62bc2c118ad0ac61588c5a9c5700a469f8efa92c7071c4b14d558062088c6aa8cba9c4717747534dff83be39c26e2c15b03b23b4227cc66d09f2378a6e1c66d08de1c9c585885319ef05e43e98cf709c21cea6c5c70105f129d63298a749b0315e478f4d2b8fd2369c0218144997b1bf465e4b97861234aa277c4ef172d35f62898dc492d3370c2e747bd890e373a2f7c7010f7905d60a6830902e90f4628883b107a116b605f80c30051091e2f78838800709141238003001202ee2d385ad0176082225cc4b9097615542ab89688f9718cc76a419b8f86345c3e5819a983f0c5c18d8c1e9a7718cc1264d198cb610da652cd1904110dae1b5836e8d0f1a1c7724005844200141244b79994a168461d4803860a398a3fbc5191a75137e0d081cc835f194c1f685750cda1c9c2c183b116f237cc40184df0ff61fdc0d7841496fb05e4075819316f9322e2b48eb7084220b42ca4c639d2e03f24eec33d13b92e5e0c6818900c6010c7114927897a12dc0a244f99a8e111a1e9cd7d058905be28c84e302de0f4a268c52309a1122e34187090e9a01cc4d7848b09f2287a245c48b12f62e5c4938a54972f092c6ce848d172d249e0648a4f0f622754346c33d14a113e63418727141e15dc245824b12f6116c27c8eef124e121c52a866914ae371c329888710b21a3227cc1b50d0619f407484f883f30d840fc412d836204b262dcc6318b60ad46454c63854e0ab4631444582f21f4c2224cc388a211541df80e2817300d40d880b8878303641e0477b83b2056c1b5877a981702246c5484786e22582222c447088a1384661453188da165c41588470a61300606a819303721e9c3c18d808ef7056c0ec81d28d6f00b42e9840d0a1b0f2c1ca44d598160b0460044938686275217bca570d6e25ec28686f10a3615c426a8a5b0496147425184930e92295452c8a5300f20c2c3bd838d099e390c08f86c705ee05c23bdc0790ef602dc4ea450d8aee296c26ac4d50a191ade248850d8e92294a26ac6cd0a1a00bc19b84d5143d12461b88a63092229844b08a1f0e9a12a41258a5b0a1a0cdc36684d594a21ec435b8a4e8923295c3a18a5f0cca194c26a8c4508e6118452a849114b1135652f8a570ca6298c6a5849509aa29626a5c37104fd078e1b881e304fd346e1a4834f1996294267ec1e111c10b466ff82d099f708d40c64cf18ad2164a35bc6b71a963b8221ec7090d061d32109c341149901ce03987270b0614a4378843d14b6092c22d8cf11b3a121c52a8a590c2e19b46f183b1110a37cc29c821299e310f452d848b0d06295c32989d50cca295c065897a887b15b429486cd101e143408f8e89149e33c421e8a1e99e31bc41ae8cfd1c9a2214329882114ae1c3c6ce861714a9122e125848b092a2e5e52b8cf114b1283e52d880f024a2752493ca5f01de3bb452b86650ca62754065c0cb172d13e627c8a590cda2f42462c9271017057c38088d08b2f05e40758d1a89af1e9c507880709ae111a298c5950b2e14c4405486d8ace165229accfb105614d2324c6dd0a4221b21a6c34d11890a5e38182968c7b107431e45378a16397a20bc649082d017629b805c8427145c71541f983f6084a005c1f9001518162b386049cdf11a4742460b8a1e182a3bdc45d0ef5393e038862b07cd37d616386eb8d821baa6f3c3af09c2) (ReplayFast.packedGroup 6 0x9400f815682a311b400b8027004a007c0a881578e220d0c49441518a1212cc393858d11aa165441587d30e7619c4337873d02f220bc297858106fe1eec447894107623a9440c83f305be05440ab81eb1b6e0f4408f8da883d70e441c987651a4e207c25a4123914a245c0918049003e04440f580251e421454487846d0b1a23542c8882f165a20ac00b80271a1604fc024801f011616041af8683095e0ed40a6891109660fc446783b100f21fdc40c82db16c10fc60a6882f165a20b4672882b0fa604944618ceb0e5e0d744a743b5802e009c012801f12561c444968079024a2d021afc017004e04fc00f808b0b1a00941af8a9112561c444968079024a2cf43a281f086bf1454236858d11aa16444178b2d1056160400b8027004a007c0a6835f0e2e233c25983b110321be446c435f829a14541af81251296255c3fb83050e8a25121afc14d19d6200c4a687451281048e48b81eb0a2a243c236858d070e0e2429582251cbe23546858591105620bc3e98b2d06be235c5488123029a393c0b9435f8a2a243c23689170b1a07ac2958e5f076a23542c8882f165a20b4672882b0fa601240f883711a1606d446984451bc619b428a837f002e009c012801f0e4e37941ae84410dee1bd4388888d125a0d7c1f888c30da61f62222c515070e256446c8933024a230c0a686c71c0605ca221ca9112be1eec4a343b583d614ac72f82250a2a243c236858d002e009c012801f11aa342c2c8813f10561f4c1da812311ae1c4422188d8824708940928957125a048c221c66d0df237921dac90f1cae36645fd41ed8cda24520f5c0490b1a243c00b802711aa342c0f5813f03da08941da88b711d604943eb43b58a2a11b42c688d50b2220ac07584d7029638cc0c988d70cda23620f6c51508da164441580eb002e009c09f858d03d6007c04581ed029638cc2218193119d07b647488b711d601e40f6435d8cda1be439d422589322c6a0f6c12516790126024811191a62402024c8bf044a07b4088852f19fa0122088cb170a8a057c297838707161fa4088818a8093089402481ed162e151424d83870716047c1ae84350162242c645435d8b1a12843a841ed921e163445c88d5009222fc491882d19ca20ac1ae81ed002e009c685813f044a24641da846b1216129c48a43b5876a19b478643b59c9611140db8911114a142446183b50d8e0ae469088f686bb005c0138d0b027e243c2e385c106ba128433b88bf123224543368bfb1e2e22921aec017004e342c09f858d0092235448785c70b82119433b8605124620b44178421165a0d742358bf9188e19b409188b486bb22cc1ae89568c0b316c46c88d70cda311a232cd0b0b1a235445f8923105a20bc2108b2d08ca0d744884465916a18143a288aa86bb14240c9814b02e204946df81730162033c0388112809322e4112890f002e009c45b804906ba228c68588eb027e04943eb84a7094223a42328bf88faf23bc48785c70b8219dc77a88ec86bb14bc47040499172089402488b9116e089400b802703c2228c685851511d604fc1a281251b7623743638d20809322dc2c688e703da2c5c024833f11b908962c6890f002e009c012801f11aa08943eb8c5b11b21c441ae86f90e4e05042888e348faf08940c98919065a23e2112c58d11aa22e44878017004e009400f88b711de237c37c822511ce1f5c3a288ec8faf19b46f2888910661ea42c788a3093623a2112c6f906a6089424d88e90a221f5a112c8b71146342c0a68305044a23aa685c387002e009c290857b10ee3bc458cc57b163122e648788b90f6223e475088bf1a1609dc4a44d0b8df21c9c4848ed9114a1ea441587d30e76342c7864ea1868622fa71ac8cf0a2a126c45048b99172076c68cc58d0ea122e61c38d1903b6294c1c38d19068622e2491c7a91d41134e3e98ee08247048c2698922893f0e1c1c5849f0af210d250cc1a51bfd135e0a580d508da135c50c45978ad2064c23680d509ae165c71a4f2181ce35ea78fc36502ce074c13b80e68cc310cc21a80c181821982469c33d117d1dfe4698987129601e43bf4d7f8d9a255a657cd0b12bd256e44d808712b5313665785a1189903161c38017071600940624d198942030468c449d83ba12a41258d7f128903162bc849d0866031421a4629870e0e2429284a30c51031632d80c49e2f04944884c23983e308a269c387023e0494269895898b7119423588cf094e235a62bcc5b18ae0ae462d4f0d8e8a245246ac5670aea2352782c74712113bee4a181e711313a867508595115a116c2358b1b1165129e2538b1a9deb19b45fd4ef18dc204f2269c5210dc2134a742c6e11d093bb629184ce8653144c08f83289d2f144c1944e93802e009c744849102893a462bb8e0e9d0b148c7424e5f8e02162c0b38e169c43052c72f4df58e021d4a3ffc5f31be910463ff841099d30c246744d6d827235b26e3c33d1541242e4858465121d0b960ad82e48f1f19b467b4177829a01e428c83050f1e05da159c309029a1bcc1a98e2105660dd229ec3b108ce19b429e8dc69d0b04e42694d2b9a560a546c54e8399f63382738c13917d9382637082c49bc71f4c0bc866d08de38223bfc4630efd1aee39386f108c20fb46f1866d1be61aec441460d86161832737c125101d30060a58c008a7739bc273853b1c65))) (q (ReplayFast.packedGroup 6 0x874025875a84931c041b7405b8c6e024c02d804b04910b9e1928322855f046c09f41eb8d9a372a083c8f104d607aa03bc09d020e112c03b412d869a0aba01ac03502590b7e284835e82eb146c0ba41518a32054216dc50f16f9049e2f08126852f041c4cf4103820634e2140c50f1185096615f882882930e2c0a442259b5e005a056c0ad080107d62bd864880bb0e1402e41dd8a2e344a0d9c14d050105ae2378d5c82af159476941499b4a005a093c03f072d044639d8d47088d03163958296818318cc04987e70fda34a43bc824d067a02f205ac57b1ad1022e0ff8011004a029c67740878ade02d409381b2802f3a8400b890880c309f43a540498b8e172c01285b906c2051c1458e0f06561b94013c28b1622096200bc04900c2044445f80170326009c045892f065a2572013c027068a23da013c3610b8e0094145832b04d6096200bc2770b9616e40248709002e1b9c1c386e515fa047c0888e910a3a1b1c03088bf032606d448785c7071200942e0801f01ca1d2433b802704960dec44980d5010e257c060832d07c20f8c548823919c1021e2378156804f22fc030858d03260124487845b004e125c04388971136227428b861707261bc44b84087818a021c060c8b301822532062c94f116a030628b8150810f035427c87a709c638ca013c45b117e01840c98049121e12ac013814b010e38cc73187ab03ba25544458dd8810f16044ad8899113a15d435d40278326224450788ae802f0304024890f00c2044445f8017004e1b3400f81b5004a1c243a4808701ca14942c385c70b9617042dc87070cee05ac0f28d9d17a6314c0ee865f01aa3144329889a818301244878061022222fc00b80270d9a007c0da80250e92021c07283871c86171c2e08e930cee030444e879f1169030636680c1112239bc44d40c181aa1e7c5f8866d1165009e3a48087070e390c0c98957130e11bc013892d1d26256445887a71e01009e0c980c0802f0e1c7218061117e064c0888049121e005c7498027125a03061968958804f01240308111117e243c00b86cd03ca1d2448785c70b8219dc6cc8c52802f0e1c7218017004e04fc06088ad05b6252c092879f17fa079c44b40c1870e390c0fa80c50e9227246bf861708ce1b344a888b1029603046f689868183171c2dc80c0818b0e1c1b8838b0b8e16e40a482df0af21d24112845b0cc2031216fc017070e390c013813f115e04943cf8efb17f9089600b83871c86009c09f87091e260894459814b024a1e2460683cb181d089630b8c4c82930e1c72187090e92255c7898617029107d61d883871c8627242c0845d03ea089445883450efe24840f384911646312449684a90de60c241bf893110ce2e5a112c45d002e0e1c7218027027e0e3c66d8c41181a02dc0f38125112107d636684030e12171c2dc88b10efe079c3a4865f1afe3c4c6b041dd92a619b44aa415188d237c20a4c4671899022e47c86731231018603088d300920544173893b127e2324453808b12721834737837d126d022e4698061121e01240a882e7127624fc46488a70a360e1c72186c70116234c17380611276054445388db0092009400f830b061224dc49281df1e3d022e1a18d8f126e19b41be40618722236c012801f00c21ec40ee8d7a80c3236c0d28025003e022c0fa806107d60122045c0611d42243c469804911b60544112814909e22d740438d9904ee250c4a3876b12810186750804911b605440308749115624a44668ae106121272030c04911b605440d2822509e2234c0a48ea100c2009400f8629011607d60738dfe8117005c00f808b004a031c4558943119a22543c58940829305240ef83b503ea0d0c45041f5870e0c2c0fa82df12662bf472186f31a4907d600b8027004a007c0fa83430e2107d6378834106a63b840fa8884876b077c1c388ab1252233437983091a7a251457e8d251c8507760ee80e6844b236c0a8858b00921c2478a85070a4a14747508225197e332c4558929128a25241a48ce8844b07740ef8895115624a44a28941119a01e40a68788818b119c11284691132031444d415191b6162c024870902b605441c885291b263c521c8c2e71225054646d82e711a624ec4698049072205421c9c805110a14f21c8c15b0b1614a470b87090b96170449f87071d223a2449c811f101e0df63a4893c85cf236c17388d306fa24021bfc6f3029a20621bec37d06c6009400f8e6d01ce163413e80490e121d2a1afc1251b750b9e173804885bf25244ac88d90c1a22d216dc6cd12950b4614582d081832c74060849e844b118c22e889683db064c0de412388de1e9a024c049122e3a8478289128093012448681ed122a2464091890e83db245c3a281eb9d42242207dc8370f0e03ea0abcd9917d1054649b83431191048e2b28eea8093245c0248893121e245c024858d024605440ab81eb03de07b446c85970e8a32ba0f6c04902ae16340a881eb03de1d1448781ed0a6107ae0a888da82af243c0a88157003e012401280e50b822c3458b822f1786236c47c846d178e0b7429a415781aa236a0a8c1110092243c012801f02b605440738ed082a3246476c846d0b1a23542ca882b0fa6162c297815b1c2e1bbc72f83870e4e1cf439d83490cda346c22180cf044a05440ab87bb119a251458c8139068a247a0abc017004e) (q (ReplayFast.packedGroup 6 0x150439484e50df2070454e8a8f0f6228b209fc6990b6a113c2c4860304962c54316871b0e3a1c842d185470a0a072c1a68e2506de0bb46d38b11027e0b0c124ce4514f5088e06c82fe843b144c367886f0605084e1e082fc837706ec6d841bf8bba329432a41bd89ea13dc17c419b862a34120a4c4f509d21c8a084c6951d4502ee05d819b049903a602389a2815318e433d40a180a204fa036c37906d500b627484ea803f071c1bb836f05aa071c1bb810903d2258c0a481ef0b420dfc2cd8e250142007c354869f005a02a40468da31e22103c6a6826f1cd2090200fc37701d21d344b183f7038e0ddc1b7810903d2057c0f78ef3096e0db42cd8529003e1624124880b03ea33cc03640e9838e0ddc1b7810903d2057c4b181ef1de612dc1b681490b420dfc2cd8529003e38942c48d4d03022024074824907261c8c03686dd19e503a61bb874c805b071c1bb810903d2258c0f7836d014212dc0a485a106fe166c2948e250d521a7c3a1802d0152368c6a681391e0e03a42ad8393070e1af476d8181048103a6054801f0b12330c07482e7004633242f982690426294a054ce25013a330c1fb80c6805b0ddc08481c703de1d0c34f86a903d2258c05081490b420dfc2cd816d058a390c2688181005a027474583f7198500b66d1868306da0c541b78e2507521d8c2e8802d037a02a45d58ba716522e6c19f8ba8815302a40df8c5d169e317c19083cd15a502a65b78c97192602a41e68dfa837f06fc5b68b6b16ce102c10e41bf84460c8407b81be8447324464685fb1aaa3a9c63987ad0d921b3c1758797050a32220dec36d062a0dbc11181bd0e1a0af4155803704121eb4694830d195a32ac5bd837b1a7631dc4318c80861b0af401b82090f6e1da43d987d50e1a0df407b831106190df65c1840b0d0e2e12188c34312d90aae15e870d165e2ee4757837b0f5a1b245d18797050a0bac5d241bd85560c440de8bbf16622eec19fc5fb1d5e0f3430d41bd881632e45c381bd196d0c4665a8b81176e32cc753837b0f5a31f4694840f1a76029c64342ab837e0aac65a8bb7043a32ca155c2ab177e2cc45dd8bbd0bf60f3441242ab81ee2e1c10e8b888447088c3868b55174231b463880f7079a102c4cc4223973e319c5a98c6f01ee102c0dfc96f132a0cfc4c7402d8d0606fc016822305560c442058ec286230c4415c8ba086230c4415e8b3086233abc3d987b70faa208c18882bd177e2eec2fd83cd0c39088e1118bb7173a0aaa111c36f0446313463382bd05572b441a189f684471a0c11185fb196a31ac15e826f14cd088e30c8841108621143e487af0faa3a9c1888c6d16a20aac1118c5905d63152016c37d174e32445b38c5d191a00b42fd84fd19750df61908b2917520f34505834315d50c862058c9916d6325463081bd879a3aa2054cbad1936102c64940a1838e0ddc1b7836d0212258c0a481e903de16842cd8529015202840de41bf94220d0c57740a18d3e1aa40af837f1c4a09bc05081bf09fe0bbc1fe84511ace156c2ae8332837f007c712839311a219d42d4837d19e60e9c19085f704620bea0dec74d04921c8a054c1c70212258c0a4837703d207bc2d0837f0d8e0dbc2cd85290b120d2406780a908060ed43a181bf0ae60f141a18af515ee06f41c243c5878a0d0c2b98403070a07b40de87a3085e2baa1c2c385148d0f161a18aed1492265c0c980b708ea0f120dfc1bf04de276a0dfc9eb07a203ac3e98db109ca36cc0df89d087a315ac4068400876b389470e86c7019e09fc1da80a507a20fc41f989ea885f33940f543f38ad60fcc200c1eb13c90fce393880d0d2e03ac3e9887b1b621cdc2728653037e273a1f8c40312e6283450d8a1d08f60e3c3298b25195217ac2d743d18ae60d0c55283d103d62aaa1e8c80d01d607b451440a9838e0424712896302920ddc0f481ef0b420dfc1b7859b0a520f441f5827f076a027405485a906862a9a1f5c26f09150f464b181c7021238941bb81ef0b3616840a481e906fe0f4405089d907ee16a21e8c3770212071c0f781e90a5205241e883b506dd0f460e3810912c605241bb81e903de16841bf859b1c4a027405485a913cd0ed61a68e251e22103c6cb8241041a0512036c5050ac201b474c43938b12155468f437d88a203a41be43918b6616d433c4387821201ac2078e9901520df4228401f803e009407141eb8a16355a0decdb311062224672842f037a06fc0c984db1406281c0f586cd1402130c1db8dd4870b27345248a451486160c6d987270cc6220c0d6840486ff14b4044879a86fb1624279844d0ac105263578148869b006c01080e285630ac462b430f8cf2033418742c385860adc15a82b9180905261bb8109047a08fc13f8963038e07a40f7852906fa062c27b80691d32038c04e80a7015209a42f1834d02910df61be83770212071c11e827f1c4a258c1bf809d014e029405482690bc60d340a485570ede249a1bfc3770212071c0f4817b06fa07bc11b838506fe13d468e836e86ff071c08480e300da0ddc0f481ef0a52258c2c4837f0a090e16071806d003638940a28d0106ff09243a6437d86ee34ca0a4c1ef0b120df432b84870af205242288cc3077a008c663836c86fb07bc2c4859b0b5d0dee3008d5486bf356c126434d8c721a62191c5a7049908763188eaa8097) (ReplayFast.packedGroup 6 0x145c0b741dd890207721fec4691c410fee0e9821f01cd063e0d285770a3a161c25b828b02ce0d9c1a8818f0e561b6a111c02901be21820c7c18f0e0a088a1f9c1a907f6331a1d0c6e3074102d609d80b487bf0d641df8d3e82d305a411382fa831f33cc0c785ce86a714bc37081391ce23a140c38a3707bd095e1a9825687bf0f7c39141f581b212dc0fa857b19e625a214ecd750e5a33cc59389c084271c0429084b7053a084a1f8c4b7133616ba1e8c453002d01260248abc878b020c702436386c60b3a116c251049e173c014870504590f067268d96842b04dc10a82cc876b151c2aa843a872b1c0429786a28727041c014437f87062a2211cc70102be08e21bec11f08610dc61068b1106c720541664311827e0b4a17cce590a09080e0b481631a7e080a14ac50b0f9d09ee32e8ebe83cf04dc5f141e58af2121c6d141df82521b52070cdfd01c200a20dec5a11919051e1a181459556032e4f5814501960f4414a4145828a051c065829507e22ae40de857303260ed456141bd82be1d140308987016e11e4645811f07260d8414582d1035f1c0c17c40618e8a01820a3c393052a032c76c8a2b035e051c0a241af852a032c0a2858d02be0d842f7874a828f0f045614145828e0a540658145035e1d1c76c83f3149506be0a280cb052a057c1b085ef037a07941ca4145828a032c1e2829482cb05740c6414581960a540af836102ca0c443a585291d1238a4021814482cb032c0f28abc828f1d2455e40cb93d609ec3a48abf13760fc455c8277130e11ec065829504f6077c1b187d1028e166473e825f1b21051e14a827b019628640ef83631996059413b83f11572261c05b81470e8e38bc7778a8d07fa2b020a3c3710cfa2ce45cc40cb828e09ac0654147945609ec14a81af1586079c6cd8ab5151a340c1a28147150106be13d874703ce0a541f88ab9158606bc24a8abf14562ae42398d9b0ca6311454683931df212420d7cabf035e2aea1b8cac306e22aea0d7c461035d0dc63368abe84f727ac4dd837104f60dfc55e437193760df43a283f115722af452d8271130e11e405b87a9105a1e543fd85150ae608345618727157e194c20a87370a7e1b1c3fa8e508197261c1f88ab906e2199453a87c101950df613c874a80bb17fc02e427b880209ec1be8392872b0d1456a427b93760e5455e827b15850e561ca827314b5103e2ad855d065d0e561c9840106c21fc46708351072a1d2a200c9eb052b0cf454d4145828a0a5467d82f487fb032455a43f395c6366c57d431186c20c421f8c26b0fa2100c55e804913d50dde2898376847314bc391818b04720bf21c3c5691ca50c362c6874a80930cf402489ea837b057c6954049953601241c341018bd217cc39140499572040476c8a2b07e20f141b0884f02be0e4c14581471c7233846bc81bd06560be4186855101b21c0c0f082d10092047c0c0858d1582144c4fc80b114b609442e782170cba0b3c2f285f104e60f9c6f540618b1a01821f8c3c502be0d842f78392878b2b0c76c83c514550f4676c8a2a878b064c1968a8c878315a40c983b59cba3b12080c9eb070e040454d41db905a33c2080c1010b1a2ae41b083b50f6235ec0ed839303c60a2c0a38ddb1b3e0cac17a82510e06029c035802701ce1b942f885eb19aa1d2a1dac10113762ae41c98ac314560ed43d4882b01d637040a587d30b1a2b046ec874b0cd2033c0c980eb09122aec719827d130d0ed61b0884f05160bd419583958bde0a2c0838a5b04a2093c0b18215059e08a44084393868a2a02080cab9020227ac1c3c34315550e1608f8cea82032a344f589bb15861ea441b8787105e2cb441587d3029a1be4393873b0cd209e455f835d1576337455a847d04ee261c03c8ceb036204021bfca8d0f5220bc5968e31150109ee13d837f146909ee13d8a2a86ff39746c3437d84d6376a1bbc7e11bed095e3dd830504ad0dae6f985390fdd067633687270ae2194c1f68cf70ff221d40ce43598af235d2093cf0b024d0d361a688c7068624d21a6c337067a232a12ac3890716114400b41eb8522348a0c1c56b03d505f60c1892702f9081e12a82070156073219fca7906b229da190c5b31ba50c7e2418c6319810c4671c830d82be3a0a181c5791e390bfe2df8d3685db0bb460982bf17ed0bb615a82b717e50af615e82c10572304a15ecc31056a30620d3c55d034e352421d42a9982e30a41548c24855f308c60f831918390aae14986c484ff15ec29088768397168c293874c81f703ec71d41c18a9234b20d9c4c10e6d05d659681b3023e05d209fc013055e0b3a082c6851dc903762ed80390729031e0828b38805b1a6c4328699027e0374082827f06f21a6c04e81c1009a08dc083801f005a07241a6836f06da0c7c77b82fb0b4637d2016c01f027e179c06e810504fe190c320802d0b461a6c1bc809d009a031c15584b703960eaa155cd750cf909fe2168e8a81bb09fc1bc813f0d36007c136867d01ba0aac5298a1f108e2982155c2ab0ea109fe1bc869b04fe08f4301830e8557092c2f385270c56168c2bc83a4850b148428241cb8c561d4a09fc13f0b1a1a6c1bc8750838301a43e3413f86f204fc1368072827f3b1c34d86110cd2007c067834904fe08f411f813f158a26243a98ac716b22adc240869110a603ac3e9873f0e82))))) (q (q (q (ReplayFast.packedGroup 6 0x26d20aac225019614240d68cc502aa09de4178b2d105a108441580eb032604940a58dc1087a05c2112c26b044909ce7098a24844b005c50f41ad868a09dc0d6897e83b733144178821105a20ac0c985091cf6246c48e812083732b5c73d8aca835f2a1c73d8a76835b032c2a281ad044a076c139827d035e263428481b8835f0d840af81af06520b4213ec1ad044a262a139c273044b09f411241db83b63314416882f19ca2cb44c582d71bf2259216bcd6512cd076e284856903f233940ed41f9851607e2141c04500860b4a0fcc363020e07e2112c30d035b1d14065854504ee263413985690a1233140d681b99cf626020d6c82d19ca20ac075828b0e0206e41b180cf044a07e2090c6f10fa6142425985690afe1b3474b8dd919ce1c9c38781210bf6175c3ed81ad0c6a21243cb85b10506206a14dc34514f10a3e00b8a2284e7005c4bb421f802e28ba10ec345146108463698650840f148c41381e71d29075e09b821081c304a470d401781c2005c1f540fb823e297407d41d382421e920e7c2011b11038600b8d1880c30ce44ee4017867a075c00b80611db203840e9801700c23b640e740e180c23b6407087451b8d075e030833d1db22a8c0308ed9002e075c0ad8d6d0196038419e87451542081c3788cc510561f4c6be87271bb223ec47f82d6840f09cc53441d3959e087456d41cf839e087419f8d7c839f0d1456441c1950e087454940e186f201840ad81d70926038476c81d3019e09ac103821f00e208fc11d81cf0f0620c42b481c10b260e1c57c41cf81fe120c23f8a72838301840eb815b03a6033c0e780171db2132408f81c1051e0a6c157834515990a3e2978d6d0196199c36387230dfa3a7210fc06103ae056c668830c83830e1c2418e3c81c30c3407080611db211aa070c06103ae0b9200bc3450916018400b81d702b60d9409b81c0802f09dc0eb87a102b60d9410f81d3039e213c00b810701c1070651b8439030d01861a181c1080a0a3c3d480610a2a0c02030c58d00c207040f887b1078210160e084048543333415041c1868a0704245c26b14990b5e41e882f104220b43ca85130ad2339c366885b0e1e1cdc0d682d70bf6175c318884d096a20ea1e0c343134d0c064178b2d0601018603081c1068a0f02202c1c107810186030840486030c04545440584ee3462147c1c1068a26ca0e0c1c104de0a3a0e0c1c11a310a3e0e0848a835f0a3c0d741c184f20702108c21105a506b678d882f104220b43ca85130ad215fc3668e970e6e1c3c0d684050209147e19e8ae88a0f09cc528446b867a260a233c6c70fe907062c681c088c311843c743f58d0611aa184c9a106110e2e1c58e7887e70d0c79343df83b2141a116c1ff04590a762c4829c87ab008c1f9438987120f7a0d3c54d034d05f6021817c86bb0aac3ae8722863f0fd43be41c1838209ac52f41c184ee1d2c2a7854903820b7e1358a6283831ea44178b2d10561f4c41682df0a2a1c9c2a884830aca053437c835d1bca19a40e0817319d601c41358a55063e337c1ea8a56863f296466e8a5483830b7c08f82d3041a296416f811f03620494233831f0196147c06781c08acb09ac527455184d625ea2a7c26b135d15260f1854584d61a3216fc6c70dc20b7c065454195be0d0c4ff453d93a60d0c52444ef82be17ba00bc01701ce01ac277453b8a9a35ca277c84f09de0bf229cc1070eb914d63708521110111a636c8ddc83bb1484669827e836b06d44b0416f890201e441087e5165a05bc0ee4411902614fc20843fd80f21ee217dc70102be0bea1b5c72706d503561d884690b02146c0a580d51bde0ff46e8870b0a75019e0338cfe80cb01940338d008a63143c09281728a330d0c4f045178aee2cea0f6c5291c5106e60c981ed03720d2471f450b8cfa2d2a283c5291c0911ae2358ab289fb1c74120434f86860d3a27cc34313dd00be0178343139513c61a189f086ab0d544e544eb86862792274c4df172203dc5f444df81ea03c45da43d1829614546df4309938a0c2456f416182c2137a1c5c38907160f42224c5010c1d02b622480ac88a3294c137845089630f0c25844db930a0d0c4b5445188a227ba26bc06510e113062a58a648957152c6f444a98a9a387a20fc41f1aa1129e556834313d912863208678843317d4029826f04310a161fb8eac818f01ac0634185896e0a120bfc18502fe1412066c6030199127e2c58d10893b36d40ea446d88da272a002cd290009126e1e184aa87530f0c1d440e381de038a123c633048d12661108e6b1d4d088601b8d4e80030004110449590721eb40f94491889633e21a5c9e313c20d2c4ef448993c60d3e4f0834f13e511ce77489f288db25ac06a89e8882f105c32344659a623b2a0b5c0790a321f9459684648247048c3368e3302d6139440388871bc911ae557866d15511106679844088cf047c0928b07019511966e68cea83eb12dc0fa436b88ce146437c836a833b11840ce436b8cda0ec41b5445d8f2233aa228c343155d0f061a18a7a86ef148c1e08d6e80f700c403d854f08290c1e1838376889b15bc2b98ab886e30a2c1b84445985e1684648444383b21c4a220ce550661095612a8b12885f1b7c74f41058ba6041220ac0311a81037620680dc85571cac1554401858e3bfa16dc56f05b50f161e28d7082df) (q (ReplayFast.packedGroup 6 0xe4a1bcc1391dd90dc6169835c85df0bbc383436588a611541de83638d3e19e21b0cbdb17b21a245eb435d85860922019c3cb0a1a00cc3b8408b9996022c10e43559c8a27d2108c1b304210bd62e682f4820f06cc083435381de11b219fc2e913c50ce601f89aa85cb07f4172432f84021b040e941f583fa07d2194c4f307110c7e2398274861f198c1b98e60840f0574103430d8d5201ca180c2c30562004c08d8e7e85eb077c15542e986860d544f942e5813a01ac1c942df83f20cca16bc28b00c1019e031806685ab2acc5458d9b14510b466ad8eca828714bc0a14285850a08ba15ec6fb0bfa0ba2124c1ad04910ae630781d28203040436f82ce82c71fc4127816280c338040304087810e0182014c02900c109ce1398060804b00940304215842a018214fc37100c108b61168060846708cc030429d9a1e0182101c20300c10a6e787806085330c3c030428f8cae0182132c26500c1098e131806084cf099c03040c38186018212ec25d00c10986130806084bf097c030425184a2018205fc0bf00c10836106806084df09bc030428d8cb6018213ec65d00c1083e107806084f719640304217842e0182136c26d00c1093e127806084f339dc140427589f206b455741a383460e4a083c2230e4500163e48004810f041c0434029820e00a2139c1070b5909c60838e8e840f041c103426b820e0d72134c107093d095e083849c83eb041c0fa4239820e0f520c7c107031d08b6083822c8467041c13d4203820e080a112c1070539088e0838b26843f041c1e2421d820e36d2109c10707a508460838e188417041c6634163820e058a0fcc1071a7d07860838e8c83bf041c40841dd820e33ca0edc10719e9074e08385ce8383073c6c18c92827b0a9416182b10236070409e41cf856a0ae463641c1858605ec15e41bb82b2057c14f41b98a5e1c8a0dbc6090d0106ce0d78343117506be48281ad84d601820ccc1ff04020cac47e41858b661d5a0b5c54b1ce5032e1e38b7481671c9c12b407384d2018603989d5002e287c4ea834314a6018452780cb13a9021e0ff8e5480df005c253406180c2021c037406184f20c34030806f04d60d14526406f84d62752030c5210e0212dc3708535039e01842c5836502ce397c6c582fd0a0a0a34037823304260b4c09d822280c302cc030816a830733942108171080e0b6a062c6d7018905ae2b3855282cb1b8413f41578ad213ea0aacc07056a0adc1538bfe82a72d7c1568b4e829f060c2338e1a8283105c12d402999e634fc014832f05321102090c07d02c903ee0a6860a81b70ef466c40d785a6046c16740d19426194c50e4025804a0064008802101a1034e5a68733169103461a88e2a8197366c53140b386c20a2c17a86e11c8e14d2030c33d0a0e0c3419e80cb00c2005c513834501650186065833d00c2021c00b80d106a63a143a281e1071a035c06d8d9b147628fc069897881b72b9457380d31325035e56c8a911322034e23b8653070e02dc20940d18e8a032c19e8061002e15a40688a3b148228cc4d68a3f0e4e1be428a84771cce0502068c33d0196064c06888c11546005c73340cb867a0a6c19e8061010e2a643a28d8d136e14d454f87a91062216430884770ca61a4a059cacf1b362b22030c34500c202cc53c406180c202ce13c80b3010e032c738833d15422a7c41e882f010e148c09c857b09a2082c267838d0d8e120c7038a9681971634065874a81a3270c6cd89be819702cc04386e117da09fc19e8087099a047c1c6826b136229ac5368cc1090605ac41740b381660cf44c1827514a102ce0598709061902ce05987450a3e02cc3a280ca816702cc28f80b30197087c0cc8aa08167032c059833d04e2264a065c0cb01a2066414d40d18196066454f808717da047c37084cd0ad2032c0cc8403152e14442c7847d13f220ac41787e501a20774380827c81a31f4c2888727032615a42bf84e309ba13841d883b31b7e1f6c39d808f01ae18d418f40cb8166021c2bd8017067a25e40658b3b0439032e00b8a3f010e26b428a87a9105620bc3e987e504e60d1451886e1099a28e423e85210dc202d476f88e511c61c040ee83af0762061451e80db02c502ce53780b303322942059c017067a2882043c0cb03be032c28481f9010e06cc2a283150e8a02cc0dc81db038102ce16a8a87032614242b48593105e2084416882b11ea23cc0908a84810f089406585090ad206cc2c9882d03f220bc410879510561f4c0d78a83010e2a143668e37150d021e0aa854506c206cc0d680cb0326055c241815f087e14242b4859310622164417882d0f2a20ac3e980eb096615fc47a88f3150e29f439381bb07ee021c06780d301a206dc6f384e70dee1bd439c80b30cce1ccc34740b38422047c0e982390c9e21e2043c5090ad2164c41581930afe12cc39387db02ae120c4168421010e1f4c6df84e502a6053c6f2863501f602cc70840fb8a1203ec4284225835a06cc0fc819314fe2a0c0918a8683f30a3c0d9c1b305bd055e24185090ad2164c41687fb016e194c29981568367151411280cb0ad214242c9882d19ca07e41c1856482af14242b48593105a1e5405b865302ae06cc728427d86fe2a8a139ce6704e505560658509035a0894662827702aa26cc2b480cb0a1206b46628277105a33940fc89bd0706) (ReplayFast.packedGroup 6 0x2c61241a389b6097460b8c4500be2d1c08a8c470d06033208ac5dd0d0a310c11b871d183630a427c837b05b2092c6838c248227033c078811280bf097412f8c45182e2e5411f82351c46310c60d87ad0f92017c75e8bca80bf097c26d825d182e30a46228b951c4608fc6218685188e3ae4038826d019e03fc3c1883110da194c03180a701c61ec43db8823046a306c2898de108a2017c08a830905b904c615a8c288237194c13a411580fa022402fcb95182e00dc0778115014e2f2c11a823f1836310c02f81a2822b05b460b8b9503fe0e4c08a83ad17f2046c09882a904910eb601b82bf03620eb2271c24b096905660988159031112c6271848a855f0abc195c32b06490f8625183e08277147c07a85a280ab0fdc258404f9a6a04ec439804f073e01521d7c3af07d113ee291851489c317c41d54217842e0e6c2fb44db84de09d21f0c3b907c1115e1db8456899f0edc1f444b1876e114a077c0ef1b41126e077849a895b03bc25843c381de0f0a116c0ef0959039607780e481cf03bc07341ef81de07ba0f8c0ef03e107a607781e88227044c1164085810a08b2086c10d0459043e087822c84db09b411644af8ae21e721adc1b306b50c061528300887f14242a4406f80de04b2177c6c305dd022e0ff808a85eb1bf417a42778a1e09da0b1c01702c50f9602683e487870f0c25743a587860e921d5c3c307550e9e1e183a687d30fa421f43e187c210fa1f1c3e3087d0e7e1cf843e890b121421f448f891e10fa1edc3db087d0f761ee843e87330e6421f439d873a10fa1ebc3d7087d129e313843e87370e6c21f44a38c3e10fa207c623087d0f661ec843e87770eec21f43b9877210fa1fdc52b087d0f460d981d2870b133c1a189fa86ef136c1a1889e854f13841a188bc83eb14840fa41b58f86345c19c41af98ba0a9c62c416386860b542c681630826058c2348f1b105e2cb4114858d06860d14253828b035e124c0da8d8707a2052c1168349019e13ec2078dc9087e0e1416b41af8b1a0dda0b1c229068606bc0c9856907f611fc76283490a4a1484380828b02c6128c37081011ad602d466b43fb8b1a12d2114c3430915089e0fc822903b5059e0b3824b1a2a090413682eb044e0fea252c62b087d128e3138534892f10fc252822c840f128c21f40f78036081a041c083045903d624b843e81e703d459580f3166d03d607a80f71719153e5ee8baf01e22dca2a2ce7505b90c7e18f8274856f0adc2a282b51805151615b8c0885f30ac409e82f88a5b15145a24507884a268a1f2c427107d0f2e1f283ca89a30dbc145836c86ef04e41bb448d891a10fa0a1c11b02861c8c4408cbc828714840a143c98a5a10fa16fc1d303ba0b7a0efc1df04460f22014c351005112ee1a185070976300426840cb819611aa2a6c1dd09cd138e271847e870702041c145498ac636f2239c9e9068611ca18fc31f06860fd21f3c3e7087d13362668343142d11f6384847c834717f4608416182b605840d143d384960f4a2a2cbc901e22e4a1e5c3cb087d1506697843e80ff01fc21f453d897a09a229bc7e11b590ede1db843e8a67184430b8c0b087d14961a282488a3f149421f4519851a12e219dc33b0491145609c8d96809316346cb811f02723a5c02445139e56127a0d6c1d91e3901be0d6806e869706b41a54355835a0d52288c1ad0ea90cfe0d6833e8a1b06b42a04507835a14f20dac1ad03690fd60d683f4861306b418444fb835a3b9a244c1ad09110dde0d68376869b06b41a641cb835a072a096c1ad025913e60d6887e89e306b43bd44eb835a2312273c1ad0edd13960d6897489c706b43f541ef835a07ba270c1ad120d13760d6890283d306b40f444db835a22a2268c1ad15e1133e0d68adc899b06b457944c9835a2bda25dc1ad138d12e60d6874c896b06b43a8436d835a0db2253c1ad14f5127e0d68aa6893b06b45564493835a26e2245c1ad14510dbe0d6836e88ff06b4559429588ea0a5216fc29305bd11f60d6874e88e706b45544085810a10fa236c1df110111ae1f2843e85ab06b416a4089811210fa234c4f10881119e6ce843e888706b4221443d835a10f222ac3f71c4e10fa228c1ad04de15e40e5431796e60c5c5b04441835a2ac2192c1ad0a322a5203bcb0900ed08b60d684da8407058c145832508d2080c116416382c617ba14fc50f0ada0a7a21fc4eb035a2a9221ec26f0e9907c60d681f084f315d43fc880d04f10a560928294876706b41d94439835a28142378a08821706b408542d3835a2a2a13fc2d304fe04fa189c34f0626373a20bc1ad094d104e0d68752882306b44f1435b8a72088c0dc434f87ee333a1a5c34f06b50ade15f82b718b90b762ec8d5280970c6416e804a800317f468b875f00023502037c06f06950e0e08e8382881b1a8443240778c1201dc2488072880f0f0c4be42b989ea0ae2202cb6b16ca103459443eb843a3b421eacbe9003e311a1e6c6250bed0636294818c87930aac0e940cb81962dcc64e83cb1941032e0658b71079a327a065c3c901950f4e7058d9d0ba90ae627984bb05710f165e68bd10d0a2f3a1e0c1ad08a10ece556801713c50a866bd82a08763121c75d40ab815634221c4c6c705350a5605b8573052a14dc1c78410870f3b5c374438380fa0e4a1bfc4f309ea183c25c40af815e))) (q (ReplayFast.packedGroup 6 0x12600b8577096e069432980b708f6161c1a1856108fe0674239848d07fe012202ec0171c1212e2024ceb517650036003851300e2136c024834302220a9c26e82d3029a11fc37c85830a1e049405b847b0ade12cc3298727161e1b2c369805d0a7e06540cb827907de1f4c40c87fd1bca17fc596866b001a14c202ec7270b06143c2b784b302e2060c3cc879111061d9c3ed853100ba3792038c00701d601c4042c3430926051414a849e80e301c436384db0902001c0758049002e14742bb89d71c86047c1c6834309260b4c24f814d1bbe1172038c113000e03ac26d8049034a01c41a1849f002e15dc28e84810d06161c1f88653010a005c3708cb30b423142038c00701d6012422680fa800f01c400b80c9000e15d40758049016a382407dc3430926051409280fa816b0124075857500e2001c08f833d064a02d407dc34309260b4c0a2807901f5001e08984db01d601c41c486c7009202d424080170686083418880430926042c03c8487000d02d626d80170192149c03880eb009212dc05a83a1034a005c29385790366042c24383f703c20892064c10d00e10216064846880e3005c0388129025e11a40428146825f005c038812901ea147c26d80490686051c097838d073a0e6c089811105b620343e981b305a611fc37c8e131bca0d2410881eb07ea09c402a412f80e2044c0d2801701ea147c1f08579025e0a3c13e82f507a104be0b5843314e20fe40ef840f042d04a61cc8e4280e301c426d86830686051437084b880e31b1c00b80f50a3e01241a184b3010a11a438e8111024a0a04287880d102e1db4169847f029a1be42c18173103201c41d7411181d60d0c249408581d60d0c249804906860212086c46909b603ac02480c98686124c06482d282170d0c24982d308e60d0c1b5847e81d7136c3418049002e0d0c29481d905a603ac18180f51b0211cc23f84f1063e1be439380cf022103ae1a1849f016e136c23d857302b6005c0ec80eb08e60fb41f787f91b7211fa075c1b302b6005c0ec85291bfa161409081590725021672482d2809301240f18112809315d423480490686124c28d8085028a3594366880d19ca1a5c3e9886910f611fc71b83c0810b005c07586e3010903ae19e80e1853a0c92042c18f0225020e2d180050902147a024c0171b26044a00bc343093a04bc070834307660b541a1849d0766122c0248cc5105a108400b8493010602c4085837d1d6d020e1a1849d0766021424f8049198a20b467285090ad2005c249808303de10c408f8667098a3c94363838d08d20e5425a4049809203861a18017092614bc23e844080930d0c24e83b30916005c24980850ad20d14124847f05aa067c393815700920c941a484ef08d1021600b834309260ecc245849d01c2116c23c847708e2117c0428275079211cc1db83e307d20e342538441107a03ac673814481c30d0c24e812f06860ecc2458193093a15a42ca882d0842339400b849301c20924106814f01120432070c1290da203846bb8469010a14bc28485690252038433384c5094a1b1c1c681b909fe0f9a086c10d023e35dc136410d830e07bc13640eb905603ac1a18163064a36ac16984fb0675005e20b80170686122c086812f828a058c089c33d064904363d4827704d903ce22d848108ae03a6237847280630cdc01840b981e6153a054c26f015206dc15d405f84c604340f781e90a52062c02f824902aa06ec161405f821a07a40f78529031605746cb826f04ea098c13380e90482017c6af848106de02e465140e984de0a6c38e84b881730ba4258405f83de07a428f8e1507d101065ee8c6518fe169463a402d87720fa2005cd290f9500161378275005a30f400581a3182e30841368005188e02e460d849517960134020805f0c22180c348829910ba02c43c280fc808301c402080ff00e61e1c326885f0d1d02e601680b8800b068c60b802d187a002c0f987ad1842001460d80b9846e08d402f404d88a212d2018c33d082100b600581a3009a305c610823f046e2d1c6148c1b00620ad42d28d4517961eb43e48d29000a07dc623802d186901360d18c17188617640058c2104de09d4097804d00e62e542f68093006e04c411d82090f6a1ddc09d883f1cca03a4007801117f22d1c05c81131796039c1db83e90a3e0fec209413b8016068c0398b951886092c0d18c170bb200dc10487b710463a8c2098c470e1217ec30e4131809a068c0058073188609bc13a812f085604c2026cc4304de09d4097804d085a04c609d84b4809b09bc1338c4502620134271883e8477068c60b82c1057e31246768bf8826317c43998c48825f068c60b85d90c2e04bc0d18267188a013460b813108d21ccc62481b18be20eac3708248825f002c0d18c17184201cc5ca85ed01263a9c3d687b30f6a34a43c68777025e100c24c833d048904be0d18c17006e002c610809307520e940288047097e2fe45a382bf036202e403c812e834708ec0d142a98d5e09d20d1c23d00be0f4c08ac26f0969017e6218b47079630f2005c26104ba305c12f8b95188a388c3da8d5904be2e5402f8b4702262f2c05384db04ba305c62285dd0d061ccc3278c49022a311c33f83150346310c35b8c3d0be212d4322825d0d06092c00586ad09f9002e3d687970f6e11a437483210dca184c152832f0d6a) (q (ReplayFast.packedGroup 6 0x193476a85ab0b4212b430e8e87082d000e136827504c22d6c5a7800116de0b042ef8267165200dc104816b08f62d9c0018b6d089602a2001c26116b6099c594809300022dbc5a782c10bbe00dc16882088003000c5ad825d169e002c3da877704be2ca401b800116d600e405e808f001100e6205865316ce00d63598274801300045b5800b0f66000c5ad825d169e00e459f82bf0e6a1cc43db87690f6a1ddc3c6825f165200dc2ee86c704da2bfc58180bd001202540488035025620742a1850f0d2e1e0c07f84c308b61a1c1c6816d019a2db201cc00b0f6a1ddc3d6879700062d6c12e8b4f04be2ca401b81ff04da2c1458080390be20144265840719da00ec2018b5f02a602f40468009011e2cd401f831504a20a2435a86e5010e0fec11183b9094600b42fc8269090a039201fc00316b6097c594825d169e00dc00587b50eee00e46768403017a023c59a808d09961edc3b4800100a62daa01cc11f00161edc3b487b51ab21ddc3d6879700062d6c12e8b4f04be2ca401b800116d61b1c57f8b0316ca101406e8835017a12fc0468009012a02440478b35007200ec5af8153007e0c54029ceb904b62db478181050e3a2da201fc2890d721cd477e84c680770b24375403980062d6c12f8b2904ba2d3c01b800b0f6a1ddc0008405017a023c59a87b70ed22dac2d985e516d205b40828b6d0d421242005c00316b609745a7825f165200047118b6a800700045b582430c6600e45a780730bba000c2f8800b0f861f1468b876904b22cfc2658ced07ca100c5b386550d0e1a2c5b68b690e3a3c0c34c400b80022dac3e58b3500760c640058b628077090c000803900e602c45b5826d15fe2c0c69d809901361cc439a80f90a85002e00f8b42800700045b58b65000610245b38039169e00fc01d800b16d100ee0008b6b16ca000c2048b670d62046a001cb65007200ec001400b8d6609d4342824116da358c03b87ad00162cd2001cb4f16be054c18d83390f5a34a4001403b80722d3c5b2803f00022dac2ee863304da00ec15281bf0672135434187ad0f6a12046948d5916ce0e5c25f805316d21a141208b6d00ee1f2c59a40538e3a341a01dc03b0093179438e828680772d945b48039169e00045b5826f024e09d425f86850dd60e445b640398002098c01d8b65080a00e201dc03b00022dac1318b290be618cc0298ced07522cfc4358b5f058e100410c84a5046209d45b48b570d1617f4342824716ce2db42068b34807700045b5826d080600e45b2803b058e1ffc10c823d04620e6413a8b6916ae12042fe8685048e2d9c5b68b350762012201dc40300722d94029800116d6098c59485f303f618cc1218b5f063621ac1928b3f0596132c72081a70b7e076a01cc00116d6098c5948093007203040a388350ee612fc69487ff02d234ea000c265000209845ad4001969e17ac1338b29006e024c0008b5f02a60c6c05d8117167e00ec0b881450806197c676862f16ca06d412641718eea1dcc68b8d290646082201dc6a50d560a34676816c80032d3c2f5800102e21aa45a78b690bb2099c594865f08060542000c2671652024c317863916da00045ab823716d2350c3d68d29049a00ec18a875916c5000631c8b6d04ce2ca40498ecb0f86345c0008b6905c60a9438e8e8082e31a945a782671652024c2f586990cbe2db42018465028905be5a782671652024c12187ad0f6a34a43bb814508060c347518ecb16d905b65b38b6916ca0f1c235416b8f6a1ddc0a28b2904ce058a066c69b019905a618d8b5e82c71ccc5b54157966a2d6c1b48b6c82ab008c0734007800e10e20a8c0070931053e00383528297001c19f40d1800e03420a3c0071a9d051600382208277001c244412b800e04aa05ec007017904d600389de8263001c4fe412f800e2852094c0071339049600389a88247001c50d4113800e27ca088c00713d5043600389ca821712b41fd84a507ce33b4391406980d2038a07dc26d0902073c64940eb8a7a0e4a06ac51f0a3a0eaa064c00706aa0d0420840b78902101c15b40b597d22f943428be6810b1204002c1f10009004e0038355002607c45fa4071800e1042024c69d08960f0a003c0070a49005e1378298800f001c1a1848b04de12e40388049010a005c293834309260b4c0af870103ce10bc19e8325023a0a2c10182fb02d2089a042c34309d60dda038c3431b3611fa024c26d02da01242018071010a0d0c003848b00e209b402480b70ae6005c0c9814b016a382408f879319d502d6136800702da07a400b8577009201c423a80050d6609d405b846902de1e041fe407184da012405b85730806001c0b681e9002e01c4239846307da0014103827509760fbc39384610ff101c6137848d04ea11ec002404984da001c0b681e9002e0d0c03884db016a11a4136804901aa001c0b681e9002e0d0c240800508e6121c24f40b584da001c0b681e9002e0d0c29380b50a2609bc6c0827508e6122c00b826d0686064c0a88123023e049470484c8816b09b4003816d03d2005c1a1807188ce127a02eca7103bd013e1fb8da304fa10d402383aa809308a4003c00704d900360d98392800f001c1a1849f09b6003400b80710a3e001c3418587067a0c940d281470aee013c1f8805d026a01242ad8017068606cc23f819d08e612341db827108a5) (ReplayFast.packedGroup 6 0xc9203ac33106490196149832480bb0c7419240538d0612e2022c683096900f618a836c80670a44192402186ce0c92009c6b3002609f40198013000209f401080a704ba00f41e684b8807b12e4009826d000209f401084e5076a1c7c38c85f901ce121c25a4033841e01ca010c0210b4200f2010c6b3002609f40108001006601142fb85110dbe0322022c62509f100ce009827d008a179411f803301a501160388001002609f42bc8e2d090e03d40108073076a14ec136858704ea06140a083c5029e37140e887b102520d240bb81348043083c009c0130079007600e8154802716840098021006703d4136807500f209bc13a84870002116c201831f0cfa01140198c3e808b01c434888530226134c09481ed02690086009826f090e0c7c2854013847e0114009826f051e09b407a808f001216742d084870af2161c11a826500420144008804310e600e4032838707620c7c0388341066e092419281df05ae183c2808ed100da053c029402181ea09b411a828f011e0ec415c40138b3a1684022828f090e03d42c3801309ee13d427985570ab208fc11a8261031200840be83b1020e0b2415c83330699004e11f826d01ea121c022828f0b421674040807d04c200840838719002600e40388341066e0924192838306a23714405836e804309bc13a826d08d2110c30b814f1d9e2f32009c023004209bc13a826d0836193424380f50af2161c000845b0e460c7c363868f10a621540bc879500e20d0419b8249064a05940098d85019e1c9422387370ada04ba022c0450af20004716853b04de121c13685a104ea00e41ab8ebb029e00e411f83c4808b03d4136823f011e15e4000843b07f21554716853b095609bc13a84870b0e16842ce800900a2010c4398045046a01cc01c8065070e0ec41e2814f00e20734224805c811f007400a80ee811b18540a8408b89c2016a03dc7f10649017619b8341064a0924128805c80ef0944192406f8a8e155421a406586e20c04021824900b60194109405b827e0dc202cc24f0649014626b80ee807f082c1b6402799460c646418c810d0a3212009c1f9015d00060138001040e123433e80270002081c1ed8051007e168424b848d01ea01c40948275066e0c9418f80590f62313c617865300250166767814f078900fe013800101ea00fc00085a100e217b402c80270002081c07a85870c7a197c31d805b0b32158202dc5ed004e000410380f50cbe18bc2db826104ce125c24683db07ba002c02d839f00de3b3c03181c9034a0abc0b382a280df0cdc19281a5029e2f345998bc517162f0420a809306bd016e0138001040e03d4784826104ce125c24683dd1dba141c007801101ce0d0419b8249064a0b5c0d2822f029e2f0c5e88b33178a016c5c540598002009c103848d0b420c7c33e8b1e80a3000401380f507b60f74005805080a7052c5f040518482014c0af815d045e16cc02885a1030d0146028817b19da39941a3813d0491014e2d0818c8003009c1ed83dd00160e34136826f000201c402981ef02b6105c02c84691c1a047c21f811100a204e4265824902860ac202cc41700e2014c0f7815b07ba0f64384818b036607bc0ad858b07b60f5c1ee83d9071a047c028843f0482044425b83990272132c099850501b208b412482b10d8609c404682ef0541014e20b83dd07b238a4029827507ae0e3402c8469030e269408f810b087e0e640884059860e04d2029c34900de094c048400180e2022c01383dd07b6002c120826d03e2014c1378275070200046138b45187230dc60a8685056a30ec1248077179214b402c842704be194c03d87f100270c141c2400184da07c4137800100261624766831f16410006045802707ba0f6c0058241043609b40f8805308b601846098375011e00043ee850d04921f3415682e080c304a41828134800307c40008c2b182630b41ba808f0ba610543ee87df024a14343db87cd029a05d441182bd0c39004e01383dd07b6002c120826d07ae0f6417882eb05e6141425e84b700260284030408b804e002c136805300e207c41a48ee301160ba2048c3f30219022e1a4809100de332c73684f7052e01cc0458051073e0e7417680ad04920b342be832681231ec409d408f8a6e04a2034c21d00d1023615282f90585014e0138053091e12d2031c0a5003606840714053884a09b4353822c807f17b4084403d8d6612d2013c6b3004e12d201acbb117be03c45bb4027806a009c212842708461064243800b00e61a0c18f867d00e2161c22d8337064a16842228373163e0b9c5bc403b814e00e603180e6804f009c22d80390be20e943638051071a032470484691c0e1ff443d87f30a2500e6013805100160d74028829a804f116c00583a9074e16d42f685f10aee14744eb803900e601c41a0833704920c9409c824f004e144c3298129026a0c146474039875217c41d38d150d06043c14b849b1d6a147434184b90e4613fc1c88cd8806f01e4094400b841a0322004c2230971000e241846f099900060008b6f169e0b04001800916b6002c5b5827b04ce1a945948b69006e05bc01e400b80021ccc5b7400980022dbc1308162800700045b7816304c200045b78b4f0582177c1338b29006e08243d68d290006055c31c826d0d322da459a8b4316b60da413a816b08f62d9c20187b71046)))) (q (q (ReplayFast.packedGroup 6 0x167c009826d0abe075400e82330d7e1c8c21e402b801a0014001802708a2001c1368481005607946e786ed04fa070c0e384f3077a0d6401c8037062d00e60cc8094805709b42408005001a04ec01b8b7e803f00140158003005600142bc801f00ce00e200fc02b0016007c029800d004e001c13687190e021bfc37e8371060206cc1198043049201cc25480d7059e033c01d80591096095a00fc5870056002c11a80070026003421e85270e4600f4007807f09ae007c037403d800a09b4029813b0e1200f40748007002600346568c6b176a31ec2a28d42807b001c009800d04da100c24080ef195a31ac5da8de10c2a05441308c848073001c006826d07ee11540278435074603ba015c00b011201140068579035a00cc1818235005500ce002800703ca00e2015c18106e200341368481056e092416686c10366001401980070026100c13e828f0466098415c800902fe0ef4767814f17ca2f545eb808d171d007e006826d001602dc0d84005808a3ac42bc8007001a0fdc0f2843504fa001402380d50b4600f400f802a807b0034003812503c900ae0158579001a001c1fb843503ca09f4002804701aa019c005828f04da113c0cd863f021e170c303801b007a01346718026805715e400381e5000a00341fb8435008e09f406a802b089e168c759801f0af2003400383f7086a079413e804701aa168c033828f04da0664004803d00b20094671855702fe009a01ec0eb01c500ae0068124800b00342bc8005069e03fc00f800703ca00342bc804104da1204024826101fe0cac01e802b029601e40ec8128809315e4006800501fe001c1a781e50336007c087803c8083004c006851f099d00f600680070016004c13680b90036113c28f83e88037001c009800d04da100c2408ca1175e31fc0468c64800b001c0f2828f0c7d000e006826d010a001422a8002800f006c00681150af2001c0d684db04ce02fc01c80290dd900e6009800d04da3b3c0a780f3016900a613687bd077e038a00dc00d022a15e40038303035a136c061801b1d92007c1fb8cff069e0d94095803d0b92041a00dc4db1d62045400680070af206b413180bf002609b41fb801b01c6040c75682408037045400684db017e030c67f834f077e006c07880288037045426d826d001a01542408cff09fe140400383030af206b412f8263003608d40c082fd056e0374020401b822a003467f84f30a020d3c2bc8007035a14a405f80691aea024408c818a800f045426d858701860034136801b004e11440038cff0f7a01541a784ed0a0213fc279848100a200e41c580bb062e01e41bb403989b607140958358800f006c26d825f04ce098c76480070062003413680f302760f546358c85196201c404b864f0682081412640079d920454013801b09b6097c13380bf0186001c05d81990439009e26d8579001a012c1364007801a004c1368007004d006e00d805704c602fc009826d0072090200dc1150af2099c05f80c3001a09b46ca801b0b66170c1de80d500921bb42d184bd0c0e09a40f4401b822a006c25e81b30091006e08a800d00360124228801f020a0662024c4db0af2030c006826d04e2012a00dc11504da099c6ca85870186003400d8063083e114400f806908aa03bc02440698256136a024c00d09b6097c133801304da1154240802700920caa02bc11509b6161c12f826704c602fc0618013001a09b40fe80c700d60b940348d9501c612f40d08451083e007c02b82850256115402984810116009c062810a80af161c2d980d501b10136009800d01121502025c1e90105001e19b8006809300dc01540138062004a019c5870089004e154826d0026120425280528027004c064820104c60124124803304e6015c12f826701621844006826d015a012c6348c830d2621743c2823718f2169407e404b809200343998c93190e31b4006823718fa16940258beb194e007c02640c98026098c0248249059e02b638e805280930a9400680ad18ba0b041568c9300923222056c2a5001a0ad40e78049035d004e009864d0c220034005869310ae208405680c90e3a0702064c2a5001a11a436784d9056a073c74081ae815b004c12485190e361c740d980f9051e14e2009c00d04da10dc005807300ee179c26084a9015a014c25286210272092405b80fb0e663b0a006c4db00a6003408a84db01ea121c0098429018602fc000826d02763ac412f8263019206cc13f86df0a4e161c2d0871d0e3204fc12080c70f7e01c40a78337023904fe11a837f00a1003606481150b42004c08a8529018602fc0ac8121001900263418008827b1534192413b8d060c7a026c683009904e60ef832482670b7c192412f862a0d2a096c383064904ae34184a0800f1a0c0034127853e0c92092c683062504761f5832482370b5c19240c5818a0c92043c087064900a6014832481a31a0c0684025804a0c9208bc26b0649043e18a813a821707d4192410984720c92083c3290649041618a834c81ff1a0c0e540f985560c92078c6830721039634182fe81bb0c5409640d38d0616ba067c3151d390336341821e81831a0c3b040bd9b8a0c9205dcdd7064902be2738324815b29c419240a9823a0c92050c1f90649026e73e8324813335ac192409583ba0c92049c72d0649024618a81aa811f06a41924081834a) (q (ReplayFast.packedGroup 5 0x97c00180190022027409980db017a004e021814f17dd000e19b8f19041a00340038115025a000c1ef8585026e168402f40099e32001c002801d066e02a4106800d003e0454294807300b204b41ef82e900120e4c071821500ba00d2004c43d0012045c09c822b09f900362dd8023002a07fc2e48003003a01ca005c00b0b8617241b1400b800a007c01e8027066e19a401488550076001c78c801b022a002c00681d30c0632ac2d08c4a801b00f4106801f003616f403b8017016212bc36381d70006023c04e80bd0279002e3ca87fb007600f4764820d003e006c2c38611008a11a428b800b0b7a024c00b80b1095e1b1c0eb80e1037205240018503013e0274012859b00d9002e2b8801f03a60d6c30486c70482008439b8089071e1c9c09140078252044c003861100163c6400283370ae2007c0598727022a149c01580130d8e1cdc43e88010019004e440829b0e461bfc009402b8a6a04d2009c20d00b63a6c14180ec801b04d4093811080173c6401c84690616003408a8013191e098419b800b03d200ba009c469026a0acc0894007801a045419b8129000e11a4185851b1e3200e4009802b10ae1bcc4108e5b09b2047c36386cd02360b140984007801a001c0098039803e0012003cf1910aa33940038129066e038409386e10221001e08a8129001a0cdc78c803f0026217c3f1806106ea0d240cc80070132026c03280770a72011a003c115001a04a401f801310be1f8c0308375066e0d2464782610296001c0408587191e00e43128046807f00fc00f80b30081011e0de8c2a8013002426d40458a66136a001c0031d69010e09d84da8083000c1c2403f8006034426d403d81e2136a01dc0e509b500e626d800301a500de1e784da8067136c00180cc8063000c06084da805b370c26d402b8e2a136a014cb0b09b5009e26d80031d8100863f984da803f194c26d401d8006343426d401b88f6136a009c69309b5003626d847b0009002e010807a800f155c2ac8074800b144c001c4db0006004c022800d000a1bb41de84551b9e0fdc2c480070af207940d6827d051e00a40058023014a029c084803f025e006a009c003001a09b40098ecf008a15e40d64013808a0034136800501e6001c00984030af206b4019814f00162e3c5f28bd504c217640a883608007007c002800700260034136800b0006161c2bc84510b3e00ac22a83e909e60eec00e8073098202ac07380f3016a04ec26f8b7e803b007c0028003004e0034228802b08aa00c4009859f07d213cc27f850108d600b42bc8587000e09b420e8561003a071c09d80f309d22dfa018c03101010076006802708a2) (ReplayFast.packedGroup 3 0xe4c00981d919c600cc00ac043188d004e00880071e32002400185eb053604546a5820d059e17b401885b3001a001429482e909a210f4236822f048202240c08c330221004678c820d000e002400185eb059e17b401881150a5201f409083df05d213442d080ca80073c64106800d000e001400f81150a520cdc001807300b204b41ef82e90022038c03582410c4a10f2008c03509a20dbc21e87010201000e78c8007000a0cdc054820d001a002c00f81150a52097c0018011011e028c04e80bd015e152c009825508b2000424684ff06f210bc23480370221002678c820d001a002c002801f000e045400e83370012))) (q (ReplayFast.packedGroup 2 0x2c0048003066e16f42da85c5010e04f4047812d0ab2064429485870022057407b818b023e044c0168111021a11cc187832d077e11a419a81348023028409e40098a52056c0ec81e7024205640b080330726037c00a40039e320834006800b000e001400d81150a520024001826704c217ac0eb80d70022) (q (ReplayFast.packedGroup 1 0x3400185b50b7a171400482e9066e0254043813d0aba023c325812d04ce0044007821505ee038c2688001017100460038f19041a003408a80050036) (ReplayFast.packedGroup 0 0x4da01c4002801b000e045478c820d0016))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok20773 : (runProg 6 (evenMask 217) (s20773,get4 s20773 0) p20773).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1_H2_R1.H2 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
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
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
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
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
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
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1078 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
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
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1308 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1319 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1320 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1326 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1372 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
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
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1525 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1526 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1529 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1535 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1538 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1540 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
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
  have Z1593 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1610 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1626 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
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
  have Z1745 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1746 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1769 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1770 := (m.upC 33 1 [35, 37, 1] (by decide))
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
  have Z1793 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1807 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1874 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1898 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1904 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1905 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1913 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1980 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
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
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2035 := (m.upC 38 1 [36, 34, 6] (by decide))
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
  have Z2078 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2079 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2083 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2084 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2086 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2087 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2088 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2089 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2090 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2091 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2092 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2093 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2094 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2095 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2098 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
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
  have Z2217 := (m.upC 42 0 [40, 58] (by decide))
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
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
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
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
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
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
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
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2640 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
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
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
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
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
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
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2911 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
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
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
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
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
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
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3926 := (m.poolC true [26] [16, 32] 0 1 (by decide))
  have Z3934 := (m.poolC true [31] [16, 32] 0 1 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4141 := (m.poolC true [13, 26] [16] 0 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4369 := (m.poolC true [22, 25] [16] 0 0 (by decide))
  have Z4371 := (m.poolC true [22, 25] [32] 0 0 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4377 := (m.poolC true [22, 28] [16] 0 0 (by decide))
  have Z4378 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 28] [32] 0 0 (by decide))
  have Z4380 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4381 := (m.poolC true [22, 31] [16] 0 0 (by decide))
  have Z4382 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4383 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4384 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4421 := (m.poolC true [25, 26] [16] 0 0 (by decide))
  have Z4423 := (m.poolC true [25, 26] [32] 0 0 (by decide))
  have Z4432 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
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
  have Z5553 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5968 := (m.poolC false [3, 15] [46] 0 1 (by decide))
  have Z5989 := (m.poolC false [3, 27] [40] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [40] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 27] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 15] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 15] [46] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 27] [46] 0 1 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [15, 27] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [15, 30] [46] 0 1 (by decide))
  have Z6268 := (m.poolC false [15, 33] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [15, 39] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [15, 51] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [15, 53] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [15, 54] [40] 1 0 (by decide))
  have Z6284 := (m.poolC false [15, 54] [46] 0 1 (by decide))
  have Z6285 := (m.poolC false [15, 57] [40] 0 0 (by decide))
  have Z6630 := (m.poolC false [33, 39] [40] 1 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 30] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 30, 53] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 54, 57] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 30, 53] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 30, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [15, 24, 30] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [15, 24, 39] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [15, 30, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [15, 54, 57] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [20, 30, 39] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [30, 39, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [30, 39, 57] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [39, 54, 57] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [53, 54, 57] [] 0 0 (by decide))
  intro h16 h22 h23 h30 h62 h64 h78 h84 h87 h88 h92 h126 h127 h128
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u20 := (R u84 Z989 84)
  have u24 := (R u88 Z1201 88)
  have u94 := (R u30 Z1519 30)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s20773 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3680,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u113 (R u65 Z876 65) 113),(R Z5148 u78 78),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1939,(R Z7192 u92 92),Z1939,Z1939⟩,(R u49 Z2588 49)⟩,⟨⟨(R u84 Z181 84),Z3881,(R u84 Z181 84),(R u84 Z181 84)⟩,⟨Z1254,(R (R Z5515 u23 23) u87 87),Z1254,Z1254⟩,⟨Z2068,Z7618,Z2068,Z2068⟩,(R (R Z2839 u87 87) u127 127)⟩,⟨⟨(R (R Z379 u16 16) u24 24),(R (R Z4380 u23 23) u87 87),(R (R Z379 u16 16) u24 24),(R (R Z379 u16 16) u24 24)⟩,⟨Z1416,(R Z5990 u92 92),Z1416,Z1416⟩,(R u107 Z2239 107),(R u107 Z3035 107)⟩,⟨⟨Z602,(R (R Z4814 u23 23) u87 87),Z602,Z602⟩,⟨(R u49 (R u1 Z1688 1) 49),Z6872,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,(R u45 (R u43 Z2393 43) 45),Z3394⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3733,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R (R Z959 u20 20) u23 23),(R Z5211 u22 22),(R (R Z959 u20 20) u23 23),(R (R Z959 u20 20) u23 23)⟩,⟨Z1979,(R Z7326 u16 16),Z1979,Z1979⟩,(R u84 Z2663 84)⟩,⟨⟨(R u65 Z226 65),(R Z4052 u78 78),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1305,(R (R Z5539 u23 23) u87 87),Z1305,Z1305⟩,⟨Z2091,Z7803,Z2091,Z2091⟩,(R u88 Z2876 88)⟩,⟨⟨Z466,Z4448,Z466,Z466⟩,⟨Z1505,(R Z6284 u16 16),Z1505,Z1505⟩,(R u107 Z2271 107),(R u128 Z3095 128)⟩,⟨⟨(R u109 Z657 109),(R Z4910 u78 78),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1774,Z6944,Z1774,Z1774⟩,(R u128 Z2481 128),Z3460⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3793,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R (R u84 Z1039 84) u92 92),(R Z5267 u127 127),(R (R u84 Z1039 84) u92 92),(R (R u84 Z1039 84) u92 92)⟩,⟨Z2017,(R Z7381 u16 16),Z2017,Z2017⟩,(R u113 Z2718 113)⟩,⟨⟨Z289,(R Z4141 u78 78),Z289,Z289⟩,⟨(R u30 Z1325 30),(R (R Z5574 u23 23) u87 87),(R u30 Z1325 30),(R u30 Z1325 30)⟩,Z2175,(R u113 Z2928 113)⟩,⟨⟨(R Z508 u78 78),Z4556,(R Z508 u78 78),(R Z508 u78 78)⟩,⟨(R u62 (R u30 Z1532 30) 62),Z6758,(R u62 (R u30 Z1532 30) 62),(R u62 (R u30 Z1532 30) 62)⟩,(R u45 Z2311 45),(R Z3236 u64 64)⟩,⟨⟨Z750,Z4997,Z750,Z750⟩,⟨Z1833,(R Z7053 u16 16),Z1833,Z1833⟩,(R u113 Z2513 113),Z3519⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3835,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u88 Z1125 88),(R (R (R Z5428 u22 22) u23 23) u87 87),(R u88 Z1125 88),(R u88 Z1125 88)⟩,⟨Z2052,(R Z7449 u92 92),Z2052,Z2052⟩,(R Z2782 u126 126)⟩,⟨⟨Z344,Z4208,Z344,Z344⟩,⟨Z1381,(R Z5671 u127 127),Z1381,Z1381⟩,(R u43 Z2222 43),Z2988⟩,⟨⟨(R u107 Z551 107),(R Z4733 u78 78),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1599,Z6833,Z1599,Z1599⟩,(R u109 Z2328 109),Z3323⟩,⟨⟨Z820,(R (R (R Z5104 u23 23) u78 78) u87 87),Z820,Z820⟩,⟨Z1884,Z7149,Z1884,Z1884⟩,(R u49 Z2532 49),Z3618⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3686,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R Z907 u20 20),(R Z5153 u78 78),(R Z907 u20 20),(R Z907 u20 20)⟩,⟨Z1955,(R Z7251 u92 92),Z1955,Z1955⟩,(R u113 Z2614 113)⟩,⟨⟨(R u84 Z187 84),Z3885,(R u84 Z187 84),(R u84 Z187 84)⟩,⟨Z1279,(R (R Z5521 u23 23) u87 87),Z1279,Z1279⟩,⟨Z2078,(R Z7691 u92 92),Z2078,Z2078⟩,Z2846⟩,⟨⟨(R u88 Z387 88),(R (R Z4384 u23 23) u87 87),(R u88 Z387 88),(R u88 Z387 88)⟩,⟨Z1423,Z6008,Z1423,Z1423⟩,(R u43 Z2243 43),Z3052⟩,⟨⟨(R Z614 u92 92),(R (R Z4821 u23 23) u87 87),(R Z614 u92 92),(R Z614 u92 92)⟩,⟨(R u113 (R u65 Z1720 65) 113),Z6881,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,(R u109 (R u107 Z2419 107) 109),Z3412⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3756,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u84 Z971 84),(R (R Z5225 u23 23) u87 87),(R u84 Z971 84),(R u84 Z971 84)⟩,⟨Z1985,(R (R Z7356 u16 16) u92 92),Z1985,Z1985⟩,(R u84 Z2673 84)⟩,⟨⟨(R u65 Z233 65),Z4082,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1309,(R (R Z5544 u23 23) u87 87),Z1309,Z1309⟩,⟨Z2095,Z7819,Z2095,Z2095⟩,(R u128 (R u88 Z2881 88) 128)⟩,⟨⟨Z478,Z4476,Z478,Z478⟩,⟨Z1510,(R Z6721 u92 92),Z1510,Z1510⟩,(R u107 Z2275 107),(R u45 Z3121 45)⟩,⟨⟨(R u109 Z664 109),(R Z4916 u78 78),(R u109 Z664 109),(R u109 Z664 109)⟩,⟨Z1780,(R Z6996 u92 92),Z1780,Z1780⟩,(R u49 Z2492 49),Z3465⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3810,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R (R Z1065 u22 22) u23 23),(R Z5276 u127 127),(R (R Z1065 u22 22) u23 23),(R (R Z1065 u22 22) u23 23)⟩,⟨Z2026,(R Z7386 u16 16),Z2026,Z2026⟩,(R u113 Z2726 113)⟩,⟨⟨Z296,(R Z4148 u78 78),Z296,Z296⟩,⟨Z1343,Z5587,Z1343,Z1343⟩,Z2195,(R u62 Z2947 62)⟩,⟨⟨Z512,(R Z4588 u127 127),Z512,Z512⟩,⟨Z1572,(R Z6775 u16 16),Z1572,Z1572⟩,(R u109 Z2315 109),(R u128 Z3310 128)⟩,⟨⟨Z764,Z5023,Z764,Z764⟩,⟨Z1850,(R Z7060 u16 16),Z1850,Z1850⟩,(R u113 Z2517 113),Z3555⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3859,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R Z1146 u94 94),(R Z5443 u22 22),(R Z1146 u94 94),(R Z1146 u94 94)⟩,⟨Z2056,Z7475,Z2056,Z2056⟩,Z2787⟩,⟨⟨(R Z350 u87 87),Z4220,(R Z350 u87 87),(R Z350 u87 87)⟩,⟨Z1385,(R Z5751 u127 127),Z1385,Z1385⟩,(R u107 Z2226 107),(R Z2995 u126 126)⟩,⟨⟨(R u107 Z558 107),(R (R Z4753 u22 22) u78 78),(R u107 Z558 107),(R u107 Z558 107)⟩,⟨(R Z1619 u87 87),(R Z6843 u92 92),(R Z1619 u87 87),(R Z1619 u87 87)⟩,(R u45 Z2333 45),Z3328⟩,⟨⟨(R Z824 u78 78),(R (R (R Z5108 u23 23) u78 78) u87 87),(R Z824 u78 78),(R Z824 u78 78)⟩,⟨Z1888,Z7160,Z1888,Z1888⟩,(R u113 Z2552 113),Z3635⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3710,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u84 Z923 84),(R Z5169 u78 78),(R u84 Z923 84),(R u84 Z923 84)⟩,⟨Z1965,(R Z7296 u16 16),Z1965,Z1965⟩,Z2628⟩,⟨⟨(R u1 Z199 1),Z3976,(R u1 Z199 1),(R u1 Z199 1)⟩,⟨Z1286,(R (R Z5528 u23 23) u87 87),Z1286,Z1286⟩,⟨Z2082,(R Z7756 u92 92),Z2082,Z2082⟩,(R (R Z2865 u24 24) u64 64)⟩,⟨⟨Z397,(R (R Z4400 u23 23) u87 87),Z397,Z397⟩,⟨(R Z1437 u20 20),(R Z6236 u16 16),(R Z1437 u20 20),(R Z1437 u20 20)⟩,(R u43 Z2247 43),(R Z3074 u64 64)⟩,⟨⟨Z618,Z4838,Z618,Z618⟩,⟨Z1745,Z6898,Z1745,Z1745⟩,(R Z2457 u16 16),Z3433⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3761,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u88 (R u84 Z1016 84) 88),Z5236,(R u88 (R u84 Z1016 84) 88),(R u88 (R u84 Z1016 84) 88)⟩,⟨Z1989,(R (R Z7360 u16 16) u92 92),Z1989,Z1989⟩,(R u49 Z2682 49)⟩,⟨⟨Z247,Z4100,Z247,Z247⟩,⟨(R u30 Z1314 30),(R (R Z5548 u23 23) u87 87),(R u30 Z1314 30),(R u30 Z1314 30)⟩,⟨Z2101,Z7837,Z2101,Z2101⟩,(R u88 Z2885 88)⟩,⟨⟨Z488,Z4500,Z488,Z488⟩,⟨(R Z1516 u94 94),Z6729,(R Z1516 u94 94),(R Z1516 u94 94)⟩,(R u45 Z2299 45),(R u62 (R u30 Z3167 30) 62)⟩,⟨⟨(R u30 Z688 30),(R Z4955 u22 22),(R u30 Z688 30),(R u30 Z688 30)⟩,⟨(R u43 Z1789 43),Z7012,(R u43 Z1789 43),(R u43 Z1789 43)⟩,(R u49 Z2505 49),Z3491⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3823,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1077,(R (R (R Z5420 u22 22) u23 23) u87 87),Z1077,Z1077⟩,⟨Z2043,(R Z7393 u16 16),Z2043,Z2043⟩,(R u62 Z2745 62)⟩,⟨⟨Z302,(R Z4166 u78 78),Z302,Z302⟩,⟨(R (R Z1356 u92 92) u94 94),Z5614,(R (R Z1356 u92 92) u94 94),(R (R Z1356 u92 92) u94 94)⟩,Z2204,Z2962⟩,⟨⟨(R u43 Z528 43),Z4628,(R u43 Z528 43),(R u43 Z528 43)⟩,⟨Z1578,Z6787,Z1578,Z1578⟩,(R u109 Z2320 109),(R u128 (R (R Z3314 u126 126) u127 127) 128)⟩,⟨⟨Z774,(R Z5070 u78 78),Z774,Z774⟩,⟨Z1859,(R Z7065 u16 16),Z1859,Z1859⟩,Z2522,Z3581⟩⟩,⟨⟨⟨Z141,Z3866,Z141,Z141⟩,⟨(R u88 Z1241 88),(R Z5473 u22 22),(R u88 Z1241 88),(R u88 Z1241 88)⟩,⟨Z2060,Z7484,Z2060,Z2060⟩,Z2804⟩,⟨⟨Z354,(R (R (R Z4316 u22 22) u23 23) u87 87),Z354,Z354⟩,⟨Z1403,(R Z5767 u127 127),Z1403,Z1403⟩,(R u107 Z2230 107),(R u43 Z3005 43)⟩,⟨⟨(R Z586 u16 16),(R Z4762 u78 78),(R Z586 u16 16),(R Z586 u16 16)⟩,⟨Z1625,Z6856,Z1625,Z1625⟩,(R u62 (R u45 Z2337 45) 62),Z3359⟩,⟨⟨(R Z829 u78 78),(R (R (R Z5112 u23 23) u78 78) u87 87),(R Z829 u78 78),(R Z829 u78 78)⟩,⟨(R u45 Z1904 45),Z7170,(R u45 Z1904 45),(R u45 Z1904 45)⟩,(R u113 Z2556 113),Z3653⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3716,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z934,(R (R Z5177 u78 78) u127 127),Z934,Z934⟩,⟨Z1970,(R Z7305 u16 16),Z1970,Z1970⟩,(R Z2650 u20 20)⟩,⟨⟨(R u1 Z211 1),Z4020,(R u1 Z211 1),(R u1 Z211 1)⟩,⟨Z1299,(R (R Z5534 u23 23) u87 87),Z1299,Z1299⟩,⟨Z2087,(R Z7763 u92 92),Z2087,Z2087⟩,(R u128 Z2871 128)⟩,⟨⟨(R u65 Z437 65),(R (R (R Z4420 u23 23) u87 87) u127 127),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u30 Z1468 30),(R Z6272 u16 16),(R u30 Z1468 30),(R u30 Z1468 30)⟩,(R u43 Z2251 43),(R u128 Z3079 128)⟩,⟨⟨(R u45 Z628 45),Z4868,(R u45 Z628 45),(R u45 Z628 45)⟩,⟨Z1768,(R Z6929 u16 16),Z1768,Z1768⟩,(R u128 Z2475 128),Z3451⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3765,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u84 Z1025 84),Z5259,(R u84 Z1025 84),(R u84 Z1025 84)⟩,⟨Z1993,(R Z7373 u16 16),Z1993,Z1993⟩,(R u113 Z2708 113)⟩,⟨⟨(R Z268 u22 22),(R (R Z4132 u22 22) u78 78),(R Z268 u22 22),(R Z268 u22 22)⟩,⟨(R u30 Z1320 30),(R (R Z5560 u23 23) u87 87),(R u30 Z1320 30),(R u30 Z1320 30)⟩,⟨(R u109 (R u107 Z2139 107) 109),Z7849,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,(R u49 Z2911 49)⟩,⟨⟨Z501,Z4532,Z501,Z501⟩,⟨(R u30 Z1525 30),Z6742,(R u30 Z1525 30),(R u30 Z1525 30)⟩,(R u45 Z2306 45),Z3229⟩,⟨⟨(R Z746 u16 16),(R (R Z4969 u23 23) u87 87),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u107 Z1818 107),Z7028,(R u107 Z1818 107),(R u107 Z1818 107)⟩,(R u113 Z2509 113),Z3498⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3829,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R Z1091 u87 87),(R (R (R Z5424 u22 22) u23 23) u87 87),(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨Z2048,Z7438,Z2048,Z2048⟩,Z2773⟩,⟨⟨(R Z326 u23 23),(R (R Z4188 u78 78) u127 127),(R Z326 u23 23),(R Z326 u23 23)⟩,⟨Z1362,Z5655,Z1362,Z1362⟩,(R u43 Z2213 43),Z2976⟩,⟨⟨(R u107 Z542 107),(R Z4692 u127 127),(R u107 Z542 107),(R u107 Z542 107)⟩,⟨Z1585,Z6800,Z1585,Z1585⟩,(R u109 Z2324 109),Z3318⟩,⟨⟨Z810,(R (R Z5094 u22 22) u78 78),Z810,Z810⟩,⟨Z1874,Z7102,Z1874,Z1874⟩,(R u49 Z2526 49),Z3609⟩⟩,⟨⟨⟨Z159,Z3875,Z159,Z159⟩,⟨(R u88 (R u84 Z1245 84) 88),(R (R Z5510 u23 23) u87 87),(R u88 (R u84 Z1245 84) 88),(R u88 (R u84 Z1245 84) 88)⟩,⟨Z2064,Z7553,Z2064,Z2064⟩,(R (R Z2835 u87 87) u127 127)⟩,⟨⟨(R (R Z374 u16 16) u24 24),(R (R Z4376 u23 23) u87 87),(R (R Z374 u16 16) u24 24),(R (R Z374 u16 16) u24 24)⟩,⟨(R Z1409 u92 92),Z5811,(R Z1409 u92 92),(R Z1409 u92 92)⟩,(R u107 Z2235 107),(R u43 Z3018 43)⟩,⟨⟨(R Z591 u16 16),Z4773,(R Z591 u16 16),(R Z591 u16 16)⟩,⟨(R u128 (R u88 Z1660 88) 128),Z6863,(R u128 (R u88 Z1660 88) 128),(R u128 (R u88 Z1660 88) 128)⟩,(R u109 Z2357 109),Z3380⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z5129 u78 78),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u109 Z1924 109),(R Z7182 u16 16),(R u109 Z1924 109),(R u109 Z1924 109)⟩,Z2575,Z3671⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3682,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R (R Z904 u20 20) u22 22),(R Z5149 u78 78),(R (R Z904 u20 20) u22 22),(R (R Z904 u20 20) u22 22)⟩,⟨Z1943,Z7196,Z1943,Z1943⟩,(R u113 Z2602 113)⟩,⟨⟨(R u84 Z184 84),Z3882,(R u84 Z184 84),(R u84 Z184 84)⟩,⟨Z1275,(R (R Z5517 u23 23) u87 87),Z1275,Z1275⟩,⟨Z2069,Z7619,Z2069,Z2069⟩,Z2840⟩,⟨⟨Z380,(R (R Z4381 u23 23) u87 87),Z380,Z380⟩,⟨Z1417,(R Z5991 u92 92),Z1417,Z1417⟩,(R u107 Z2240 107),(R u107 Z3041 107)⟩,⟨⟨Z606,(R (R Z4815 u23 23) u87 87),Z606,Z606⟩,⟨(R u49 (R u1 Z1694 1) 49),Z6874,(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,(R u45 (R u43 Z2394 43) 45),Z3395⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3735,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z960 u20 20),(R (R Z5222 u23 23) u87 87),(R Z960 u20 20),(R Z960 u20 20)⟩,⟨Z1980,(R Z7345 u16 16),Z1980,Z1980⟩,Z2668⟩,⟨⟨(R u65 Z227 65),Z4056,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1306,(R (R (R Z5541 u23 23) u87 87) u127 127),Z1306,Z1306⟩,⟨Z2092,Z7804,Z2092,Z2092⟩,(R u128 Z2877 128)⟩,⟨⟨Z471,(R Z4468 u127 127),Z471,Z471⟩,⟨Z1506,(R Z6285 u16 16),Z1506,Z1506⟩,(R u107 Z2272 107),(R Z3102 u92 92)⟩,⟨⟨(R u109 Z659 109),(R Z4913 u78 78),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1775,Z6954,Z1775,Z1775⟩,Z2483,Z3462⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3794,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1042,Z5269,Z1042,Z1042⟩,⟨Z2018,(R Z7383 u16 16),Z2018,Z2018⟩,(R u113 Z2719 113)⟩,⟨⟨Z292,(R Z4142 u78 78),Z292,Z292⟩,⟨(R u30 Z1326 30),(R (R (R Z5576 u23 23) u87 87) u127 127),(R u30 Z1326 30),(R u30 Z1326 30)⟩,Z2176,(R u113 Z2934 113)⟩,⟨⟨Z509,Z4560,Z509,Z509⟩,⟨(R u62 (R u30 Z1535 30) 62),(R (R Z6769 u16 16) u92 92),(R u62 (R u30 Z1535 30) 62),(R u62 (R u30 Z1535 30) 62)⟩,(R u45 Z2312 45),(R u128 Z3307 128)⟩,⟨⟨Z752,(R Z5011 u127 127),Z752,Z752⟩,⟨Z1837,(R Z7054 u16 16),Z1837,Z1837⟩,(R u113 Z2514 113),Z3521⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3837,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u88 Z1133 88),(R (R (R (R Z5430 u22 22) u23 23) u87 87) u127 127),(R u88 Z1133 88),(R u88 Z1133 88)⟩,⟨Z2053,(R Z7451 u92 92),Z2053,Z2053⟩,Z2783⟩,⟨⟨(R Z347 u87 87),Z4210,(R Z347 u87 87),(R Z347 u87 87)⟩,⟨Z1382,Z5693,Z1382,Z1382⟩,(R u43 Z2223 43),Z2992⟩,⟨⟨(R u107 Z554 107),(R Z4736 u22 22),(R u107 Z554 107),(R u107 Z554 107)⟩,⟨Z1601,(R Z6840 u92 92),Z1601,Z1601⟩,(R u45 Z2330 45),Z3324⟩,⟨⟨Z821,(R (R (R Z5105 u23 23) u78 78) u87 87),Z821,Z821⟩,⟨Z1885,Z7155,Z1885,Z1885⟩,(R u113 Z2549 113),Z3619⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3688,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R Z908 u22 22),(R Z5162 u78 78),(R Z908 u22 22),(R Z908 u22 22)⟩,⟨Z1959,(R Z7255 u92 92),Z1959,Z1959⟩,(R u113 Z2616 113)⟩,⟨⟨Z189,Z3886,Z189,Z189⟩,⟨Z1281,(R (R Z5522 u23 23) u87 87),Z1281,Z1281⟩,⟨Z2079,(R Z7695 u92 92),Z2079,Z2079⟩,Z2852⟩,⟨⟨Z390,(R (R Z4388 u23 23) u87 87),Z390,Z390⟩,⟨Z1432,(R Z6040 u16 16),Z1432,Z1432⟩,(R u43 Z2244 43),Z3061⟩,⟨⟨(R Z615 u92 92),(R (R Z4823 u23 23) u87 87),(R Z615 u92 92),(R Z615 u92 92)⟩,⟨(R u113 (R u65 Z1723 65) 113),(R Z6885 u16 16),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,(R u109 (R u107 Z2421 107) 109),Z3413⟩⟩,⟨⟨⟨Z35,Z3758,Z35,Z35⟩,⟨(R u84 Z972 84),(R (R Z5229 u23 23) u87 87),(R u84 Z972 84),(R u84 Z972 84)⟩,⟨Z1986,(R (R Z7357 u16 16) u92 92),Z1986,Z1986⟩,(R u84 Z2674 84)⟩,⟨⟨(R u65 Z237 65),Z4084,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1311,(R (R Z5545 u23 23) u87 87),Z1311,Z1311⟩,⟨Z2098,Z7833,Z2098,Z2098⟩,(R u88 Z2882 88)⟩,⟨⟨Z480,Z4480,Z480,Z480⟩,⟨(R Z1513 u94 94),Z6723,(R Z1513 u94 94),(R Z1513 u94 94)⟩,(R u107 Z2276 107),(R u109 Z3150 109)⟩,⟨⟨(R Z665 u78 78),(R (R Z4920 u78 78) u127 127),(R Z665 u78 78),(R Z665 u78 78)⟩,⟨Z1781,(R Z6998 u92 92),Z1781,Z1781⟩,(R u49 Z2495 49),Z3467⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3811,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z1067 u22 22),Z5298,(R Z1067 u22 22),(R Z1067 u22 22)⟩,⟨Z2032,(R Z7388 u16 16),Z2032,Z2032⟩,Z2731⟩,⟨⟨(R Z297 u78 78),(R Z4150 u78 78),(R Z297 u78 78),(R Z297 u78 78)⟩,⟨Z1353,Z5595,Z1353,Z1353⟩,Z2201,(R u62 Z2952 62)⟩,⟨⟨(R u43 Z519 43),Z4600,(R u43 Z519 43),(R u43 Z519 43)⟩,⟨Z1573,(R Z6776 u16 16),Z1573,Z1573⟩,(R u109 Z2316 109),(R u128 (R (R Z3311 u126 126) u127 127) 128)⟩,⟨⟨Z767,(R (R (R Z5059 u23 23) u78 78) u87 87),Z767,Z767⟩,⟨Z1853,(R Z7062 u16 16),Z1853,Z1853⟩,(R u113 Z2518 113),Z3557⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3860,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u88 (R u84 Z1238 84) 88),(R Z5455 u22 22),(R u88 (R u84 Z1238 84) 88),(R u88 (R u84 Z1238 84) 88)⟩,⟨Z2057,Z7476,Z2057,Z2057⟩,Z2789⟩,⟨⟨(R Z351 u87 87),Z4232,(R Z351 u87 87),(R Z351 u87 87)⟩,⟨Z1397,Z5758,Z1397,Z1397⟩,(R u107 Z2227 107),(R Z2997 u126 126)⟩,⟨⟨Z559,(R (R (R Z4754 u23 23) u78 78) u87 87),Z559,Z559⟩,⟨(R (R Z1620 u87 87) u127 127),(R Z6844 u92 92),(R (R Z1620 u87 87) u127 127),(R (R Z1620 u87 87) u127 127)⟩,(R u45 Z2334 45),Z3337⟩,⟨⟨(R Z825 u78 78),(R (R (R Z5109 u23 23) u78 78) u87 87),(R Z825 u78 78),(R Z825 u78 78)⟩,⟨Z1889,Z7161,Z1889,Z1889⟩,(R u113 Z2553 113),Z3639⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3712,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u84 Z924 84),(R (R Z5171 u78 78) u127 127),(R u84 Z924 84),(R u84 Z924 84)⟩,⟨Z1966,(R (R Z7297 u16 16) u92 92),Z1966,Z1966⟩,Z2633⟩,⟨⟨(R u1 Z200 1),(R (R Z3996 u23 23) u87 87),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1287,(R (R (R Z5531 u23 23) u87 87) u127 127),Z1287,Z1287⟩,⟨Z2083,(R Z7757 u92 92),Z2083,Z2083⟩,(R (R Z2866 u24 24) u64 64)⟩,⟨⟨Z401,(R (R Z4404 u23 23) u87 87),Z401,Z401⟩,⟨(R Z1439 u20 20),(R (R Z6256 u16 16) u92 92),(R Z1439 u20 20),(R Z1439 u20 20)⟩,(R u43 Z2248 43),(R Z3075 u64 64)⟩,⟨⟨(R u45 Z622 45),(R Z4858 u127 127),(R u45 Z622 45),(R u45 Z622 45)⟩,⟨Z1746,(R Z6924 u16 16),Z1746,Z1746⟩,(R (R Z2458 u16 16) u64 64),Z3434⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3762,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u84 Z1019 84),Z5247,(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨Z1990,(R Z7370 u16 16),Z1990,Z1990⟩,(R u49 Z2688 49)⟩,⟨⟨Z249,Z4108,Z249,Z249⟩,⟨Z1317,(R (R (R Z5550 u23 23) u87 87) u127 127),Z1317,Z1317⟩,⟨(R u45 (R u43 Z2103 43) 45),Z7838,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,(R u128 (R u88 Z2886 88) 128)⟩,⟨⟨Z489,(R Z4512 u127 127),Z489,Z489⟩,⟨(R Z1517 u94 94),(R Z6732 u16 16),(R Z1517 u94 94),(R Z1517 u94 94)⟩,(R u45 Z2300 45),(R u62 (R u30 Z3176 30) 62)⟩,⟨⟨(R Z693 u16 16),(R (R Z4966 u23 23) u87 87),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u43 Z1793 43),Z7023,(R u43 Z1793 43),(R u43 Z1793 43)⟩,(R u113 Z2506 113),Z3493⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3826,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1078,(R (R (R Z5421 u22 22) u23 23) u87 87),Z1078,Z1078⟩,⟨Z2044,(R Z7395 u16 16),Z2044,Z2044⟩,(R u62 Z2748 62)⟩,⟨⟨Z305,(R Z4168 u78 78),Z305,Z305⟩,⟨(R (R Z1359 u92 92) u94 94),Z5617,(R (R Z1359 u92 92) u94 94),(R (R Z1359 u92 92) u94 94)⟩,Z2205,(R u62 Z2963 62)⟩,⟨⟨(R u43 Z530 43),Z4636,(R u43 Z530 43),(R u43 Z530 43)⟩,⟨Z1579,Z6788,Z1579,Z1579⟩,(R u109 Z2321 109),(R u128 (R Z3315 u127 127) 128)⟩,⟨⟨Z775,(R (R Z5072 u78 78) u127 127),Z775,Z775⟩,⟨Z1862,(R Z7066 u16 16),Z1862,Z1862⟩,(R u49 Z2523 49),Z3582⟩⟩,⟨⟨⟨Z146,Z3868,Z146,Z146⟩,⟨(R u88 Z1242 88),(R Z5477 u22 22),(R u88 Z1242 88),(R u88 Z1242 88)⟩,⟨Z2061,(R Z7525 u92 92),Z2061,Z2061⟩,Z2816⟩,⟨⟨Z357,(R (R Z4369 u23 23) u87 87),Z357,Z357⟩,⟨Z1404,Z5769,Z1404,Z1404⟩,(R u107 Z2232 107),(R u43 Z3009 43)⟩,⟨⟨(R Z587 u16 16),(R (R Z4767 u78 78) u127 127),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨(R u30 Z1626 30),Z6857,(R u30 Z1626 30),(R u30 Z1626 30)⟩,(R u45 Z2338 45),Z3372⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R (R (R Z5114 u23 23) u78 78) u87 87) u127 127),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u45 Z1905 45),(R Z7173 u16 16),(R u45 Z1905 45),(R u45 Z1905 45)⟩,(R u113 Z2557 113),Z3654⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3718,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z936,(R (R Z5182 u78 78) u127 127),Z936,Z936⟩,⟨Z1972,(R Z7314 u16 16),Z1972,Z1972⟩,(R Z2651 u20 20)⟩,⟨⟨(R u1 Z213 1),Z4036,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1301,(R (R Z5536 u23 23) u87 87),Z1301,Z1301⟩,⟨Z2088,(R Z7764 u92 92),Z2088,Z2088⟩,(R u88 Z2873 88)⟩,⟨⟨(R u65 Z440 65),Z4421,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u30 Z1471 30),(R Z6276 u16 16),(R u30 Z1471 30),(R u30 Z1471 30)⟩,(R u43 Z2252 43),(R u128 Z3083 128)⟩,⟨⟨(R u45 Z631 45),(R (R Z4906 u22 22) u78 78),(R u45 Z631 45),(R u45 Z631 45)⟩,⟨Z1769,(R Z6936 u92 92),Z1769,Z1769⟩,(R u128 Z2477 128),Z3452⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3769,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u88 (R u84 Z1027 84) 88),Z5260,(R u88 (R u84 Z1027 84) 88),(R u88 (R u84 Z1027 84) 88)⟩,⟨Z1994,(R Z7374 u16 16),Z1994,Z1994⟩,(R u113 Z2712 113)⟩,⟨⟨(R Z270 u22 22),(R (R (R Z4134 u23 23) u78 78) u87 87),(R Z270 u22 22),(R Z270 u22 22)⟩,⟨Z1321,(R (R Z5566 u23 23) u87 87),Z1321,Z1321⟩,(R u109 (R u107 Z2140 107) 109),Z2916⟩,⟨⟨Z505,Z4536,Z505,Z505⟩,⟨(R u62 (R u30 Z1526 30) 62),Z6745,(R u62 (R u30 Z1526 30) 62),(R u62 (R u30 Z1526 30) 62)⟩,(R u45 Z2308 45),(R Z3232 u64 64)⟩,⟨⟨(R Z747 u16 16),(R (R Z4973 u23 23) u87 87),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u107 Z1819 107),Z7029,(R u107 Z1819 107),(R u107 Z1819 107)⟩,(R u113 Z2510 113),Z3500⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3830,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R Z1094 u87 87),(R (R (R Z5425 u22 22) u23 23) u87 87),(R Z1094 u87 87),(R Z1094 u87 87)⟩,⟨Z2049,Z7442,Z2049,Z2049⟩,Z2776⟩,⟨⟨Z330,(R (R Z4200 u23 23) u87 87),Z330,Z330⟩,⟨Z1364,(R Z5662 u127 127),Z1364,Z1364⟩,(R u43 Z2214 43),Z2982⟩,⟨⟨(R u107 Z545 107),Z4696,(R u107 Z545 107),(R u107 Z545 107)⟩,⟨Z1588,(R Z6808 u92 92),Z1588,Z1588⟩,(R u109 Z2325 109),Z3319⟩,⟨⟨Z811,(R (R (R Z5101 u22 22) u78 78) u127 127),Z811,Z811⟩,⟨Z1875,Z7104,Z1875,Z1875⟩,(R u49 Z2528 49),Z3613⟩⟩,⟨⟨⟨(R Z165 u20 20),Z3876,(R Z165 u20 20),(R Z165 u20 20)⟩,⟨(R u88 (R u84 Z1246 84) 88),(R (R Z5511 u23 23) u87 87),(R u88 (R u84 Z1246 84) 88),(R u88 (R u84 Z1246 84) 88)⟩,⟨Z2065,Z7554,Z2065,Z2065⟩,(R Z2836 u87 87)⟩,⟨⟨(R Z375 u16 16),(R (R Z4377 u23 23) u87 87),(R Z375 u16 16),(R Z375 u16 16)⟩,⟨(R Z1410 u92 92),(R Z5856 u127 127),(R Z1410 u92 92),(R Z1410 u92 92)⟩,(R u107 Z2236 107),(R u43 Z3019 43)⟩,⟨⟨Z592,(R (R (R Z4799 u22 22) u23 23) u87 87),Z592,Z592⟩,⟨(R u128 Z1661 128),Z6869,(R u128 Z1661 128),(R u128 Z1661 128)⟩,(R u109 Z2360 109),Z3382⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z5130 u78 78),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u109 Z1925 109),(R Z7185 u16 16),(R u109 Z1925 109),(R u109 Z1925 109)⟩,(R u49 Z2576 49),Z3672⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3683,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R (R Z905 u20 20) u22 22),(R Z5150 u78 78),(R (R Z905 u20 20) u22 22),(R (R Z905 u20 20) u22 22)⟩,⟨Z1949,Z7200,Z1949,Z1949⟩,(R u113 Z2605 113)⟩,⟨⟨Z185,Z3883,Z185,Z185⟩,⟨Z1276,(R (R Z5518 u23 23) u87 87),Z1276,Z1276⟩,⟨Z2076,Z7620,Z2076,Z2076⟩,Z2841⟩,⟨⟨(R u88 Z382 88),(R (R Z4382 u23 23) u87 87),(R u88 Z382 88),(R u88 Z382 88)⟩,⟨Z1419,(R Z5992 u92 92),Z1419,Z1419⟩,(R u107 Z2241 107),(R u107 Z3045 107)⟩,⟨⟨Z609,(R (R Z4816 u23 23) u87 87),Z609,Z609⟩,⟨(R u49 (R u1 Z1697 1) 49),Z6875,(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,(R u45 (R u43 Z2395 43) 45),Z3397⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3737,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z962 u23 23),(R (R Z5223 u23 23) u87 87),(R Z962 u23 23),(R Z962 u23 23)⟩,⟨Z1981,(R Z7347 u16 16),Z1981,Z1981⟩,(R u84 Z2669 84)⟩,⟨⟨(R u65 Z231 65),(R (R Z4068 u23 23) u87 87),(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1307,(R (R Z5542 u23 23) u87 87),Z1307,Z1307⟩,⟨Z2093,Z7805,Z2093,Z2093⟩,(R u88 Z2879 88)⟩,⟨⟨Z472,Z4472,Z472,Z472⟩,⟨Z1507,Z6630,Z1507,Z1507⟩,(R u107 Z2273 107),Z3105⟩,⟨⟨(R u109 Z660 109),(R Z4914 u78 78),(R u109 Z660 109),(R u109 Z660 109)⟩,⟨Z1778,Z6987,Z1778,Z1778⟩,(R u49 Z2490 49),Z3463⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3797,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R (R Z1063 u22 22) u23 23),Z5271,(R (R Z1063 u22 22) u23 23),(R (R Z1063 u22 22) u23 23)⟩,⟨Z2020,(R Z7384 u16 16),Z2020,Z2020⟩,(R u113 Z2720 113)⟩,⟨⟨(R Z294 u78 78),(R Z4144 u78 78),(R Z294 u78 78),(R Z294 u78 78)⟩,⟨Z1341,(R (R Z5577 u23 23) u87 87),Z1341,Z1341⟩,Z2177,Z2942⟩,⟨⟨(R Z510 u78 78),Z4568,(R Z510 u78 78),(R Z510 u78 78)⟩,⟨(R u62 (R u30 Z1538 30) 62),(R Z6771 u16 16),(R u62 (R u30 Z1538 30) 62),(R u62 (R u30 Z1538 30) 62)⟩,(R u109 Z2313 109),(R u128 Z3308 128)⟩,⟨⟨Z753,Z5016,Z753,Z753⟩,⟨Z1840,(R Z7055 u16 16),Z1840,Z1840⟩,(R u113 Z2515 113),Z3525⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3854,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u88 Z1134 88),(R Z5435 u22 22),(R u88 Z1134 88),(R u88 Z1134 88)⟩,⟨Z2054,Z7462,Z2054,Z2054⟩,(R Z2784 u126 126)⟩,⟨⟨Z348,Z4212,Z348,Z348⟩,⟨Z1383,(R Z5731 u127 127),Z1383,Z1383⟩,(R u43 Z2224 43),(R Z2993 u126 126)⟩,⟨⟨(R u107 Z556 107),(R (R Z4737 u23 23) u87 87),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1604,(R Z6841 u92 92),Z1604,Z1604⟩,(R u45 Z2331 45),Z3325⟩,⟨⟨Z822,(R (R (R Z5106 u23 23) u78 78) u87 87),Z822,Z822⟩,⟨Z1886,Z7158,Z1886,Z1886⟩,(R u113 Z2550 113),Z3620⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3707,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u84 Z920 84),(R (R Z5164 u78 78) u127 127),(R u84 Z920 84),(R u84 Z920 84)⟩,⟨Z1962,Z7276,Z1962,Z1962⟩,(R u113 Z2617 113)⟩,⟨⟨Z194,Z3926,Z194,Z194⟩,⟨Z1283,(R (R Z5526 u23 23) u87 87),Z1283,Z1283⟩,⟨Z2080,(R Z7754 u92 92),Z2080,Z2080⟩,(R Z2861 u64 64)⟩,⟨⟨(R u88 Z393 88),(R (R Z4392 u23 23) u87 87),(R u88 Z393 88),(R u88 Z393 88)⟩,⟨(R Z1434 u20 20),(R Z6108 u16 16),(R Z1434 u20 20),(R Z1434 u20 20)⟩,(R u43 Z2245 43),Z3067⟩,⟨⟨(R Z616 u92 92),(R (R (R Z4825 u23 23) u87 87) u127 127),(R Z616 u92 92),(R Z616 u92 92)⟩,⟨Z1731,Z6893,Z1731,Z1731⟩,Z2435,Z3417⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3759,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z982,(R (R Z5230 u23 23) u87 87),Z982,Z982⟩,⟨Z1987,(R (R Z7358 u16 16) u92 92),Z1987,Z1987⟩,Z2675⟩,⟨⟨(R u65 Z239 65),Z4088,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u30 Z1312 30),(R (R Z5546 u23 23) u87 87),(R u30 Z1312 30),(R u30 Z1312 30)⟩,⟨Z2099,Z7834,Z2099,Z2099⟩,(R u128 Z2883 128)⟩,⟨⟨Z484,Z4492,Z484,Z484⟩,⟨(R Z1514 u94 94),Z6725,(R Z1514 u94 94),(R Z1514 u94 94)⟩,(R u107 Z2277 107),(R u109 Z3151 109)⟩,⟨⟨(R u30 Z677 30),Z4926,(R u30 Z677 30),(R u30 Z677 30)⟩,⟨Z1782,(R Z6999 u92 92),Z1782,Z1782⟩,(R u49 Z2499 49),Z3488⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3813,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z1068 u23 23),(R (R (R Z5418 u22 22) u23 23) u87 87),(R Z1068 u23 23),(R Z1068 u23 23)⟩,⟨Z2035,(R Z7390 u16 16),Z2035,Z2035⟩,Z2734⟩,⟨⟨(R Z299 u78 78),(R Z4152 u78 78),(R Z299 u78 78),(R Z299 u78 78)⟩,⟨(R (R Z1354 u92 92) u94 94),Z5604,(R (R Z1354 u92 92) u94 94),(R (R Z1354 u92 92) u94 94)⟩,Z2202,(R u62 Z2958 62)⟩,⟨⟨(R u43 Z522 43),Z4608,(R u43 Z522 43),(R u43 Z522 43)⟩,⟨Z1575,(R Z6777 u16 16),Z1575,Z1575⟩,(R u109 Z2317 109),(R u128 (R (R Z3312 u126 126) u127 127) 128)⟩,⟨⟨Z772,(R Z5063 u78 78),Z772,Z772⟩,⟨Z1856,(R Z7063 u16 16),Z1856,Z1856⟩,(R u113 Z2519 113),Z3572⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3861,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u88 (R u84 Z1239 84) 88),(R Z5460 u22 22),(R u88 (R u84 Z1239 84) 88),(R u88 (R u84 Z1239 84) 88)⟩,⟨Z2058,Z7477,Z2058,Z2058⟩,Z2795⟩,⟨⟨(R Z352 u87 87),Z4240,(R Z352 u87 87),(R Z352 u87 87)⟩,⟨Z1398,(R Z5760 u127 127),Z1398,Z1398⟩,(R u107 Z2228 107),(R Z2998 u126 126)⟩,⟨⟨Z565,(R Z4755 u78 78),Z565,Z565⟩,⟨(R (R Z1622 u87 87) u127 127),(R Z6845 u92 92),(R (R Z1622 u87 87) u127 127),(R (R Z1622 u87 87) u127 127)⟩,(R u62 (R u45 Z2335 45) 62),Z3339⟩,⟨⟨(R Z826 u78 78),(R (R (R Z5110 u23 23) u78 78) u87 87),(R Z826 u78 78),(R Z826 u78 78)⟩,⟨(R u45 Z1892 45),Z7164,(R u45 Z1892 45),(R u45 Z1892 45)⟩,(R u113 Z2554 113),Z3641⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3713,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z926,(R Z5172 u78 78),Z926,Z926⟩,⟨Z1967,(R Z7299 u16 16),Z1967,Z1967⟩,Z2640⟩,⟨⟨(R u1 Z201 1),Z4012,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1292,(R (R Z5532 u23 23) u87 87),Z1292,Z1292⟩,⟨Z2084,(R Z7759 u92 92),Z2084,Z2084⟩,Z2869⟩,⟨⟨Z406,(R (R Z4408 u23 23) u87 87),Z406,Z406⟩,⟨Z1466,(R Z6264 u16 16),Z1466,Z1466⟩,(R u43 Z2249 43),(R Z3077 u64 64)⟩,⟨⟨(R u45 Z625 45),Z4860,(R u45 Z625 45),(R u45 Z625 45)⟩,⟨Z1754,(R Z6926 u16 16),Z1754,Z1754⟩,(R (R Z2459 u16 16) u64 64),Z3437⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3763,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u88 (R u84 Z1021 84) 88),Z5252,(R u88 (R u84 Z1021 84) 88),(R u88 (R u84 Z1021 84) 88)⟩,⟨Z1991,(R Z7371 u16 16),Z1991,Z1991⟩,(R u49 Z2693 49)⟩,⟨⟨Z258,(R Z4120 u127 127),Z258,Z258⟩,⟨(R u30 Z1318 30),(R (R Z5553 u23 23) u87 87),(R u30 Z1318 30),(R u30 Z1318 30)⟩,⟨(R u45 (R u43 Z2114 43) 45),Z7840,(R u45 (R u43 Z2114 43) 45),(R u45 (R u43 Z2114 43) 45)⟩,Z2893⟩,⟨⟨Z495,Z4514,Z495,Z495⟩,⟨Z1518,(R Z6738 u92 92),Z1518,Z1518⟩,(R u45 Z2301 45),(R u62 (R u30 Z3178 30) 62)⟩,⟨⟨Z724,(R (R Z4967 u23 23) u87 87),Z724,Z724⟩,⟨Z1807,Z7024,Z1807,Z1807⟩,(R u113 Z2507 113),Z3495⟩⟩,⟨⟨⟨Z87,Z3827,Z87,Z87⟩,⟨(R Z1089 u87 87),(R (R (R Z5422 u22 22) u23 23) u87 87),(R Z1089 u87 87),(R Z1089 u87 87)⟩,⟨Z2046,Z7405,Z2046,Z2046⟩,(R Z2757 u22 22)⟩,⟨⟨Z309,(R Z4172 u78 78),Z309,Z309⟩,⟨Z1360,Z5638,Z1360,Z1360⟩,Z2206,(R u62 Z2965 62)⟩,⟨⟨(R u43 Z531 43),(R Z4648 u127 127),(R u43 Z531 43),(R u43 Z531 43)⟩,⟨Z1582,Z6791,Z1582,Z1582⟩,(R u109 Z2322 109),(R u128 (R Z3316 u126 126) 128)⟩,⟨⟨Z776,(R (R (R (R Z5088 u22 22) u23 23) u78 78) u87 87),Z776,Z776⟩,⟨Z1863,Z7076,Z1863,Z1863⟩,(R u49 Z2524 49),Z3585⟩⟩,⟨⟨⟨Z148,Z3873,Z148,Z148⟩,⟨(R u88 Z1243 88),(R Z5495 u22 22),(R u88 Z1243 88),(R u88 Z1243 88)⟩,⟨Z2062,Z7540,Z2062,Z2062⟩,Z2819⟩,⟨⟨Z360,(R (R Z4371 u23 23) u87 87),Z360,Z360⟩,⟨(R Z1407 u92 92),Z5776,(R Z1407 u92 92),(R Z1407 u92 92)⟩,(R u107 Z2233 107),(R u43 Z3011 43)⟩,⟨⟨(R Z588 u16 16),(R Z4769 u22 22),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R (R (R Z1650 u16 16) u24 24) u64 64),Z6858,(R (R (R Z1650 u16 16) u24 24) u64 64),(R (R (R Z1650 u16 16) u24 24) u64 64)⟩,(R u62 (R u45 Z2339 45) 62),Z3375⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z5117 u78 78),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1913,(R Z7177 u16 16),Z1913,Z1913⟩,(R u113 Z2558 113),Z3656⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3719,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R (R Z957 u20 20) u23 23),(R (R Z5189 u78 78) u127 127),(R (R Z957 u20 20) u23 23),(R (R Z957 u20 20) u23 23)⟩,⟨Z1975,(R Z7321 u16 16),Z1975,Z1975⟩,(R Z2652 u20 20)⟩,⟨⟨(R u65 Z221 65),(R Z4048 u127 127),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1302,(R (R Z5537 u23 23) u87 87),Z1302,Z1302⟩,⟨Z2089,Z7797,Z2089,Z2089⟩,(R u128 Z2874 128)⟩,⟨⟨Z455,Z4423,Z455,Z455⟩,⟨Z1503,(R Z6280 u16 16),Z1503,Z1503⟩,(R u107 Z2269 107),(R u128 Z3089 128)⟩,⟨⟨(R u45 Z633 45),(R (R (R Z4907 u23 23) u78 78) u87 87),(R u45 Z633 45),(R u45 Z633 45)⟩,⟨Z1770,Z6940,Z1770,Z1770⟩,(R u128 Z2478 128),Z3454⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3773,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u88 (R u84 Z1028 84) 88),Z5261,(R u88 (R u84 Z1028 84) 88),(R u88 (R u84 Z1028 84) 88)⟩,⟨Z1995,(R Z7377 u16 16),Z1995,Z1995⟩,(R u113 Z2713 113)⟩,⟨⟨(R Z272 u22 22),(R (R (R Z4135 u23 23) u78 78) u87 87),(R Z272 u22 22),(R Z272 u22 22)⟩,⟨Z1322,(R (R Z5572 u23 23) u87 87),Z1322,Z1322⟩,(R u109 (R u107 Z2141 107) 109),(R u113 Z2921 113)⟩,⟨⟨(R Z506 u78 78),Z4540,(R Z506 u78 78),(R Z506 u78 78)⟩,⟨(R u62 (R u30 Z1529 30) 62),(R Z6748 u16 16),(R u62 (R u30 Z1529 30) 62),(R u62 (R u30 Z1529 30) 62)⟩,(R u45 Z2309 45),(R Z3234 u64 64)⟩,⟨⟨(R Z748 u16 16),(R (R (R Z4978 u23 23) u87 87) u127 127),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u107 Z1827 107),Z7032,(R u107 Z1827 107),(R u107 Z1827 107)⟩,(R u113 Z2511 113),Z3501⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3831,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u88 Z1122 88),(R (R (R Z5426 u22 22) u23 23) u87 87),(R u88 Z1122 88),(R u88 Z1122 88)⟩,⟨Z2050,(R Z7447 u92 92),Z2050,Z2050⟩,Z2779⟩,⟨⟨Z335,Z4204,Z335,Z335⟩,⟨Z1365,Z5664,Z1365,Z1365⟩,(R u43 Z2216 43),Z2986⟩,⟨⟨(R u107 Z547 107),(R Z4708 u127 127),(R u107 Z547 107),(R u107 Z547 107)⟩,⟨Z1591,Z6812,Z1591,Z1591⟩,(R u109 Z2326 109),Z3320⟩,⟨⟨Z812,(R (R (R Z5102 u23 23) u78 78) u87 87),Z812,Z812⟩,⟨Z1876,Z7146,Z1876,Z1876⟩,(R u49 Z2529 49),Z3614⟩⟩,⟨⟨⟨(R u84 Z175 84),Z3878,(R u84 Z175 84),(R u84 Z175 84)⟩,⟨(R u88 Z1247 88),(R (R Z5513 u23 23) u87 87),(R u88 Z1247 88),(R u88 Z1247 88)⟩,⟨Z2066,Z7555,Z2066,Z2066⟩,(R (R Z2837 u87 87) u127 127)⟩,⟨⟨(R (R Z377 u16 16) u24 24),(R (R Z4378 u23 23) u87 87),(R (R Z377 u16 16) u24 24),(R (R Z377 u16 16) u24 24)⟩,⟨(R Z1411 u92 92),(R Z5968 u16 16),(R Z1411 u92 92),(R Z1411 u92 92)⟩,(R u107 Z2237 107),(R u107 Z3028 107)⟩,⟨⟨Z593,(R Z4808 u22 22),Z593,Z593⟩,⟨(R u128 (R u88 Z1671 88) 128),Z6870,(R u128 (R u88 Z1671 88) 128),(R u128 (R u88 Z1671 88) 128)⟩,(R (R Z2381 u78 78) u126 126),Z3390⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z5132 u78 78),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u109 Z1930 109),(R Z7186 u16 16),(R u109 Z1930 109),(R u109 Z1930 109)⟩,(R u49 Z2579 49),Z3674⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3684,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R (R Z906 u20 20) u22 22),(R Z5151 u78 78),(R (R Z906 u20 20) u22 22),(R (R Z906 u20 20) u22 22)⟩,⟨Z1950,(R Z7238 u92 92),Z1950,Z1950⟩,(R u113 Z2612 113)⟩,⟨⟨(R u84 Z186 84),Z3884,(R u84 Z186 84),(R u84 Z186 84)⟩,⟨Z1278,(R (R (R Z5520 u23 23) u87 87) u127 127),Z1278,Z1278⟩,⟨Z2077,Z7621,Z2077,Z2077⟩,Z2843⟩,⟨⟨Z383,(R (R Z4383 u23 23) u87 87),Z383,Z383⟩,⟨Z1420,Z6006,Z1420,Z1420⟩,Z2242,(R Z3047 u127 127)⟩,⟨⟨(R Z612 u92 92),(R (R Z4820 u23 23) u87 87),(R Z612 u92 92),(R Z612 u92 92)⟩,⟨(R u113 (R u65 Z1714 65) 113),Z6879,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,(R u109 (R u107 Z2409 107) 109),Z3399⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3738,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u84 Z970 84),(R (R Z5224 u23 23) u87 87),(R u84 Z970 84),(R u84 Z970 84)⟩,⟨Z1982,(R (R Z7354 u16 16) u92 92),Z1982,Z1982⟩,Z2671⟩,⟨⟨(R u65 Z232 65),Z4080,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u30 Z1308 30),(R (R Z5543 u23 23) u87 87),(R u30 Z1308 30),(R u30 Z1308 30)⟩,⟨Z2094,Z7806,Z2094,Z2094⟩,(R u128 Z2880 128)⟩,⟨⟨Z477,Z4474,Z477,Z477⟩,⟨Z1509,(R Z6715 u16 16),Z1509,Z1509⟩,(R u107 Z2274 107),(R u62 (R u45 Z3108 45) 62)⟩,⟨⟨(R u109 Z663 109),(R Z4915 u78 78),(R u109 Z663 109),(R u109 Z663 109)⟩,⟨Z1779,(R Z6995 u92 92),Z1779,Z1779⟩,(R u49 Z2491 49),Z3464⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3800,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R (R Z1064 u22 22) u23 23),Z5274,(R (R Z1064 u22 22) u23 23),(R (R Z1064 u22 22) u23 23)⟩,⟨Z2021,(R Z7385 u16 16),Z2021,Z2021⟩,(R u113 Z2725 113)⟩,⟨⟨(R Z295 u78 78),(R Z4146 u78 78),(R Z295 u78 78),(R Z295 u78 78)⟩,⟨Z1342,(R (R (R Z5580 u23 23) u87 87) u127 127),Z1342,Z1342⟩,Z2178,Z2946⟩,⟨⟨(R Z511 u78 78),Z4576,(R Z511 u78 78),(R Z511 u78 78)⟩,⟨(R u30 (R Z1540 u22 22) 30),(R Z6773 u16 16),(R u30 (R Z1540 u22 22) 30),(R u30 (R Z1540 u22 22) 30)⟩,(R u109 Z2314 109),(R u128 Z3309 128)⟩,⟨⟨Z758,(R Z5020 u127 127),Z758,Z758⟩,⟨Z1849,(R (R Z7058 u16 16) u92 92),Z1849,Z1849⟩,(R u113 Z2516 113),Z3553⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3858,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u88 Z1137 88),(R Z5440 u22 22),(R u88 Z1137 88),(R u88 Z1137 88)⟩,⟨Z2055,Z7474,Z2055,Z2055⟩,(R Z2786 u126 126)⟩,⟨⟨(R Z349 u87 87),Z4216,(R Z349 u87 87),(R Z349 u87 87)⟩,⟨Z1384,(R Z5749 u127 127),Z1384,Z1384⟩,(R u43 Z2225 43),(R Z2994 u126 126)⟩,⟨⟨(R u107 Z557 107),Z4739,(R u107 Z557 107),(R u107 Z557 107)⟩,⟨Z1610,(R Z6842 u92 92),Z1610,Z1610⟩,(R u62 (R u45 Z2332 45) 62),Z3327⟩,⟨⟨Z823,(R (R (R Z5107 u23 23) u78 78) u87 87),Z823,Z823⟩,⟨Z1887,Z7159,Z1887,Z1887⟩,(R u113 Z2551 113),Z3632⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3708,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u84 Z922 84),(R Z5166 u78 78),(R u84 Z922 84),(R u84 Z922 84)⟩,⟨Z1964,Z7285,Z1964,Z1964⟩,Z2626⟩,⟨⟨(R u1 Z195 1),Z3934,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1284,(R (R Z5527 u23 23) u87 87),Z1284,Z1284⟩,⟨Z2081,(R Z7755 u92 92),Z2081,Z2081⟩,(R (R Z2864 u24 24) u64 64)⟩,⟨⟨(R u88 Z395 88),(R (R Z4396 u23 23) u87 87),(R u88 Z395 88),(R u88 Z395 88)⟩,⟨(R Z1435 u20 20),(R Z6132 u92 92),(R Z1435 u20 20),(R Z1435 u20 20)⟩,(R u43 Z2246 43),(R Z3073 u64 64)⟩,⟨⟨(R Z617 u92 92),Z4830,(R Z617 u92 92),(R Z617 u92 92)⟩,⟨Z1742,Z6895,Z1742,Z1742⟩,(R Z2456 u64 64),Z3432⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3760,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z988 u87 87),(R (R Z5232 u23 23) u87 87),(R Z988 u87 87),(R Z988 u87 87)⟩,⟨Z1988,(R (R Z7359 u16 16) u92 92),Z1988,Z1988⟩,Z2681⟩,⟨⟨Z244,Z4092,Z244,Z244⟩,⟨(R u30 Z1313 30),(R (R Z5547 u23 23) u87 87),(R u30 Z1313 30),(R u30 Z1313 30)⟩,⟨Z2100,Z7835,Z2100,Z2100⟩,(R u128 (R u88 Z2884 88) 128)⟩,⟨⟨Z485,Z4496,Z485,Z485⟩,⟨(R Z1515 u94 94),Z6726,(R Z1515 u94 94),(R Z1515 u94 94)⟩,(R u107 Z2278 107),(R u62 (R u30 Z3165 30) 62)⟩,⟨⟨(R u30 Z679 30),(R (R (R Z4952 u22 22) u23 23) u87 87),(R u30 Z679 30),(R u30 Z679 30)⟩,⟨Z1784,Z7010,Z1784,Z1784⟩,(R u49 Z2502 49),Z3489⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3817,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1076,(R (R (R Z5419 u22 22) u23 23) u87 87),Z1076,Z1076⟩,⟨Z2041,(R Z7392 u16 16),Z2041,Z2041⟩,(R u62 Z2736 62)⟩,⟨⟨Z300,(R Z4156 u78 78),Z300,Z300⟩,⟨(R (R Z1355 u92 92) u94 94),(R Z5607 u127 127),(R (R Z1355 u92 92) u94 94),(R (R Z1355 u92 92) u94 94)⟩,Z2203,(R u62 Z2959 62)⟩,⟨⟨(R u43 Z525 43),(R Z4620 u127 127),(R u43 Z525 43),(R u43 Z525 43)⟩,⟨Z1576,(R Z6783 u92 92),Z1576,Z1576⟩,(R u109 Z2319 109),(R u128 (R (R Z3313 u126 126) u127 127) 128)⟩,⟨⟨Z773,(R Z5069 u78 78),Z773,Z773⟩,⟨Z1858,(R Z7064 u16 16),Z1858,Z1858⟩,(R u113 Z2521 113),Z3575⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3863,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u88 (R u84 Z1240 84) 88),(R (R Z5463 u22 22) u127 127),(R u88 (R u84 Z1240 84) 88),(R u88 (R u84 Z1240 84) 88)⟩,⟨Z2059,Z7479,Z2059,Z2059⟩,Z2801⟩,⟨⟨Z353,(R Z4252 u127 127),Z353,Z353⟩,⟨Z1399,Z5765,Z1399,Z1399⟩,(R u107 Z2229 107),Z2999⟩,⟨⟨Z573,(R Z4760 u78 78),Z573,Z573⟩,⟨(R (R Z1623 u87 87) u127 127),(R Z6846 u92 92),(R (R Z1623 u87 87) u127 127),(R (R Z1623 u87 87) u127 127)⟩,(R u45 Z2336 45),Z3357⟩,⟨⟨(R Z827 u78 78),(R (R (R Z5111 u23 23) u78 78) u87 87),(R Z827 u78 78),(R Z827 u78 78)⟩,⟨(R u45 Z1898 45),Z7167,(R u45 Z1898 45),(R u45 Z1898 45)⟩,(R u113 Z2555 113),Z3649⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3715,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z927,(R Z5173 u78 78),Z927,Z927⟩,⟨Z1969,(R Z7301 u16 16),Z1969,Z1969⟩,Z2645⟩,⟨⟨(R u1 Z206 1),Z4016,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1293,(R (R Z5533 u23 23) u87 87),Z1293,Z1293⟩,⟨Z2086,(R Z7761 u92 92),Z2086,Z2086⟩,(R u88 Z2870 88)⟩,⟨⟨(R u1 Z414 1),(R (R Z4412 u23 23) u87 87),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u30 Z1467 30),(R Z6268 u16 16),(R u30 Z1467 30),(R u30 Z1467 30)⟩,(R u43 Z2250 43),(R Z3078 u64 64)⟩,⟨⟨(R u45 Z627 45),(R Z4867 u127 127),(R u45 Z627 45),(R u45 Z627 45)⟩,⟨Z1756,(R Z6928 u16 16),Z1756,Z1756⟩,(R (R Z2460 u16 16) u64 64),Z3439⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3764,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u88 (R u84 Z1022 84) 88),(R Z5257 u127 127),(R u88 (R u84 Z1022 84) 88),(R u88 (R u84 Z1022 84) 88)⟩,⟨Z1992,(R Z7372 u16 16),Z1992,Z1992⟩,(R u49 Z2694 49)⟩,⟨⟨Z262,(R Z4124 u78 78),Z262,Z262⟩,⟨(R u30 Z1319 30),(R (R Z5554 u23 23) u87 87),(R u30 Z1319 30),(R u30 Z1319 30)⟩,⟨(R u109 (R u107 Z2129 107) 109),Z7844,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,(R u49 Z2902 49)⟩,⟨⟨Z499,Z4516,Z499,Z499⟩,⟨(R u62 (R u30 Z1523 30) 62),Z6740,(R u62 (R u30 Z1523 30) 62),(R u62 (R u30 Z1523 30) 62)⟩,(R u45 Z2303 45),(R (R u62 Z3179 62) u64 64)⟩,⟨⟨Z741,(R (R Z4968 u23 23) u87 87),Z741,Z741⟩,⟨(R u107 Z1815 107),Z7025,(R u107 Z1815 107),(R u107 Z1815 107)⟩,(R u113 Z2508 113),Z3496⟩⟩,⟨⟨⟨Z88,Z3828,Z88,Z88⟩,⟨(R Z1090 u87 87),(R (R (R Z5423 u22 22) u23 23) u87 87),(R Z1090 u87 87),(R Z1090 u87 87)⟩,⟨Z2047,(R Z7434 u92 92),Z2047,Z2047⟩,Z2770⟩,⟨⟨(R Z323 u23 23),(R Z4176 u78 78),(R Z323 u23 23),(R Z323 u23 23)⟩,⟨Z1361,(R Z5651 u127 127),Z1361,Z1361⟩,(R u43 Z2212 43),Z2975⟩,⟨⟨(R u43 Z532 43),Z4680,(R u43 Z532 43),(R u43 Z532 43)⟩,⟨Z1584,(R Z6796 u92 92),Z1584,Z1584⟩,(R u109 Z2323 109),Z3317⟩,⟨⟨Z809,(R (R Z5092 u22 22) u78 78),Z809,Z809⟩,⟨Z1864,Z7101,Z1864,Z1864⟩,(R u49 Z2525 49),Z3601⟩⟩,⟨⟨⟨Z152,Z3874,Z152,Z152⟩,⟨(R u88 (R u84 Z1244 84) 88),(R (R Z5509 u23 23) u87 87),(R u88 (R u84 Z1244 84) 88),(R u88 (R u84 Z1244 84) 88)⟩,⟨Z2063,Z7552,Z2063,Z2063⟩,(R Z2834 u127 127)⟩,⟨⟨Z366,(R (R Z4372 u23 23) u87 87),Z366,Z366⟩,⟨(R Z1408 u92 92),(R Z5778 u127 127),(R Z1408 u92 92),(R Z1408 u92 92)⟩,(R u107 Z2234 107),(R u43 Z3016 43)⟩,⟨⟨(R Z590 u16 16),(R (R Z4770 u23 23) u87 87),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R u88 Z1659 88),Z6859,(R u88 Z1659 88),(R u88 Z1659 88)⟩,(R u109 Z2356 109),Z3378⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z5124 u78 78),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u109 Z1918 109),(R (R Z7178 u16 16) u92 92),(R u109 Z1918 109),(R u109 Z1918 109)⟩,Z2574,Z3670⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3722,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R (R Z958 u20 20) u23 23),(R (R (R Z5208 u22 22) u23 23) u87 87),(R (R Z958 u20 20) u23 23),(R (R Z958 u20 20) u23 23)⟩,⟨Z1976,(R Z7324 u16 16),Z1976,Z1976⟩,Z2662⟩,⟨⟨(R u65 Z225 65),(R Z4050 u78 78),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1304,(R (R Z5538 u23 23) u87 87),Z1304,Z1304⟩,⟨Z2090,Z7798,Z2090,Z2090⟩,(R u128 (R u88 Z2875 88) 128)⟩,⟨⟨Z459,Z4432,Z459,Z459⟩,⟨Z1504,(R Z6282 u16 16),Z1504,Z1504⟩,(R u107 Z2270 107),(R u128 Z3090 128)⟩,⟨⟨(R u45 Z634 45),(R Z4909 u78 78),(R u45 Z634 45),(R u45 Z634 45)⟩,⟨Z1772,Z6941,Z1772,Z1772⟩,(R u128 Z2480 128),Z3458⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3774,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u88 (R u84 Z1034 84) 88),Z5264,(R u88 (R u84 Z1034 84) 88),(R u88 (R u84 Z1034 84) 88)⟩,⟨Z1996,(R Z7380 u16 16),Z1996,Z1996⟩,(R u113 Z2714 113)⟩,⟨⟨Z283,(R (R (R Z4136 u23 23) u78 78) u87 87),Z283,Z283⟩,⟨(R u30 Z1324 30),(R (R Z5573 u23 23) u87 87),(R u30 Z1324 30),(R u30 Z1324 30)⟩,Z2155,(R u113 Z2924 113)⟩,⟨⟨(R Z507 u78 78),(R Z4552 u127 127),(R Z507 u78 78),(R Z507 u78 78)⟩,⟨(R u30 Z1531 30),(R Z6754 u92 92),(R u30 Z1531 30),(R u30 Z1531 30)⟩,(R u45 Z2310 45),(R Z3235 u64 64)⟩,⟨⟨(R Z749 u16 16),Z4991,(R Z749 u16 16),(R Z749 u16 16)⟩,⟨(R u107 Z1828 107),Z7034,(R u107 Z1828 107),(R u107 Z1828 107)⟩,(R u113 Z2512 113),Z3517⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3832,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u88 Z1124 88),(R (R (R Z5427 u22 22) u23 23) u87 87),(R u88 Z1124 88),(R u88 Z1124 88)⟩,⟨Z2051,(R Z7448 u92 92),Z2051,Z2051⟩,(R Z2781 u126 126)⟩,⟨⟨Z341,Z4206,Z341,Z341⟩,⟨Z1372,Z5667,Z1372,Z1372⟩,(R u43 Z2217 43),Z2987⟩,⟨⟨(R u107 Z548 107),(R Z4720 u127 127),(R u107 Z548 107),(R u107 Z548 107)⟩,⟨(R Z1593 u23 23),(R Z6829 u92 92),(R Z1593 u23 23),(R Z1593 u23 23)⟩,(R u109 Z2327 109),Z3322⟩,⟨⟨Z813,(R (R (R Z5103 u23 23) u78 78) u87 87),Z813,Z813⟩,⟨Z1879,Z7148,Z1879,Z1879⟩,(R u49 Z2531 49),Z3616⟩⟩,⟨⟨⟨(R u84 Z177 84),Z3880,(R u84 Z177 84),(R u84 Z177 84)⟩,⟨(R u88 (R Z1251 u87 87) 88),(R (R Z5514 u23 23) u87 87),(R u88 (R Z1251 u87 87) 88),(R u88 (R Z1251 u87 87) 88)⟩,⟨Z2067,Z7606,Z2067,Z2067⟩,(R (R Z2838 u87 87) u127 127)⟩,⟨⟨(R (R Z378 u16 16) u24 24),(R (R Z4379 u23 23) u87 87),(R (R Z378 u16 16) u24 24),(R (R Z378 u16 16) u24 24)⟩,⟨Z1412,(R Z5989 u92 92),Z1412,Z1412⟩,(R u107 Z2238 107),(R u107 Z3033 107)⟩,⟨⟨Z596,(R (R Z4813 u23 23) u87 87),Z596,Z596⟩,⟨Z1678,Z6871,Z1678,Z1678⟩,(R u45 (R u43 Z2383 43) 45),Z3392⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z5133 u78 78),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u109 Z1931 109),Z7191,(R u109 Z1931 109),(R u109 Z1931 109)⟩,(R u49 Z2587 49),Z3675⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p20773 ok20773)
