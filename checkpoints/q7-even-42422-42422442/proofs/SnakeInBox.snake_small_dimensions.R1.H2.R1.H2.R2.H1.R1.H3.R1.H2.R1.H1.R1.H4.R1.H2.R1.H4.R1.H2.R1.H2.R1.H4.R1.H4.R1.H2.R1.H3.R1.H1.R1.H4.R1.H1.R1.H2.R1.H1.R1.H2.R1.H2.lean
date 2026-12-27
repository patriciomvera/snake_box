import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1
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
private def s26611 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3539279) (lf 57349) (lf 57349)) (node (lf 31338833174537) (lf 83571340410904) (lf 31338833174537) (lf 31338833174537)) (node (lf 869299194305118384) (lf 1153035862943596552) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 16577781927) (lf 8707746011679214305340) (lf 16577781927) (lf 16577781927))) (node (node (lf 110511187370119) (lf 878294295977984016) (lf 110511187370119) (lf 110511187370119)) (node (lf 11611234469) (lf 864783495485456424) (lf 11611234469) (lf 11611234469)) (node (lf 59928820162629) (lf 104465013653546) (lf 59928820162629) (lf 59928820162629)) (lf 16175194319)) (node (node (lf 14026940553) (lf 15033172003) (lf 14026940553) (lf 14026940553)) (node (lf 11289920813158002606098) (lf 13422395464) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 16443285653) (lf 17181818990) (lf 16443285653) (lf 16443285653)) (lf 13872496543863466164312)) (node (node (lf 10671579275) (lf 9664299024) (lf 10671579275) (lf 10671579275)) (node (lf 105016045559987) (lf 14966620196) (lf 105016045559987) (lf 105016045559987)) (node (lf 12986944728738600517712) (lf 6567833617236861780010) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3178789))) (node (node (node (lf 1335443) (lf 3195235) (lf 1335443) (lf 1335443)) (node (lf 101716705222823) (lf 105563719991326) (lf 101716705222823) (lf 101716705222823)) (node (lf 13490495621) (lf 134149948997646) (lf 13490495621) (lf 13490495621)) (node (lf 132506789388489) (lf 8781713142954398154832) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 1171595) (lf 13087473688) (lf 1171595) (lf 1171595)) (node (lf 16040468647) (lf 109962706092076) (lf 16040468647) (lf 16040468647)) (node (lf 113813078204559) (lf 130853695766576) (lf 113813078204559) (lf 113813078204559)) (lf 13577312604388730732592)) (node (node (lf 10268876933) (lf 107215269232704) (lf 10268876933) (lf 10268876933)) (node (lf 93696104703966975552176150) (lf 15033368672) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 1777863) (lf 6567833613938326896676) (lf 1777863) (lf 1777863)) (lf 1711434936395464764)) (node (node (lf 999903581552459926) (lf 927820693310636048) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 1423172670715281452) (lf 81372987424776) (lf 1423172670715281452) (lf 1423172670715281452)) (node (lf 1892581) (lf 1153035865225297962) (lf 1892581) (lf 1892581)) (lf 3326251))) (node (node (node (lf 1613957) (lf 3441009) (lf 1613957) (lf 1613957)) (node (lf 6789194545579406164104) (lf 837756400163045406) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 99135164195684672269221896) (lf 129752305074196) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (lf 15906726059)) (node (node (lf 43432789811215) (lf 864783498371137576) (lf 43432789811215) (lf 43432789811215)) (node (lf 1071961176731336846) (lf 1080958476085723180) (lf 1071961176731336846) (lf 1071961176731336846)) (node (lf 62127843434513) (lf 129754720993336) (lf 62127843434513) (lf 62127843434513)) (lf 141303419314353)) (node (node (lf 12282224791) (lf 1080987068958376032) (lf 12282224791) (lf 12282224791)) (node (lf 9076653869361651826838) (lf 1080963974583681078) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1777865) (lf 7231970443788607258660) (lf 1777865) (lf 1777865)) (lf 3252619)) (node (node (lf 10773348921001831055364) (lf 711652312061558808) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 69823216672799) (lf 6272631650169745866760) (lf 69823216672799) (lf 69823216672799)) (node (lf 1876069) (lf 1153025970023153712) (lf 1876069) (lf 1876069)) (lf 3277113))) (node (node (node (lf 11208417415) (lf 3375485) (lf 11208417415) (lf 11208417415)) (node (lf 12550758539) (lf 11274911784) (lf 12550758539) (lf 12550758539)) (node (lf 119311039013001) (lf 93469628776486) (lf 119311039013001) (lf 119311039013001)) (lf 132507057823917)) (node (node (lf 7600770206283894702214) (lf 12215148598) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 11879653521) (lf 12214845494) (lf 11879653521) (lf 11879653521)) (node (lf 123709085573265) (lf 127556503011396) (lf 123709085573265) (lf 123709085573265)) (lf 2007157)) (node (node (lf 119309428007049) (lf 7379454313390888255504) (lf 119309428007049) (lf 119309428007049)) (node (lf 106115288719513) (lf 1008916274136842312) (lf 106115288719513) (lf 106115288719513)) (node (lf 2056395) (lf 7231916401692590342182) (lf 2056395) (lf 2056395)) (lf 3522833)) (node (node (lf 15503532199) (lf 105563317338136) (lf 15503532199) (lf 15503532199)) (node (lf 35738356228145) (lf 6936768480020026228744) (lf 35738356228145) (lf 35738356228145)) (node (lf 15906676933) (lf 7010609525898806263864) (lf 15906676933) (lf 15906676933)) (lf 3195205)))) (node (node (node (node (lf 1106053) (lf 3490135) (lf 1106053) (lf 1106053)) (node (lf 26940786647049) (lf 8264898036627138740254) (lf 26940786647049) (lf 26940786647049)) (node (lf 1153027620231119024) (lf 81373390077966) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 66527500755017) (lf 1153035866433257532) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 110512261111941) (lf 10939924496) (lf 110512261111941) (lf 110512261111941)) (node (lf 11879686309) (lf 900812292504485928) (lf 11879686309) (lf 11879686309)) (node (lf 12249124504285802504266) (lf 129753781469226) (lf 12249124504285802504266) (lf 12249124504285802504266)) (lf 1974385)) (node (node (lf 1204243) (lf 16107462768) (lf 1204243) (lf 1204243)) (node (lf 133602945163411) (lf 13422755912) (lf 133602945163411) (lf 133602945163411)) (node (lf 16376168596) (lf 6936723459416915230756) (lf 16376168596) (lf 16376168596)) (lf 13872496542763149099064)) (node (node (lf 1269909) (lf 9664659472) (lf 1269909) (lf 1269909)) (node (lf 138001394393259) (lf 14966734898) (lf 138001394393259) (lf 138001394393259)) (node (lf 1153045214564909264) (lf 8707655929791062081578) (lf 1153045214564909264) (lf 1153045214564909264)) (lf 3309861))) (node (node (node (lf 1409359877) (lf 3211625) (lf 1409359877) (lf 1409359877)) (node (lf 128105521160359) (lf 123155906297886) (lf 128105521160359) (lf 128105521160359)) (node (lf 15503794375) (lf 1153049057485979662) (lf 15503794375) (lf 15503794375)) (node (lf 1080992019110461608) (lf 8781713156148537688168) (lf 1080992019110461608) (lf 1080992019110461608))) (node (node (lf 11476787339) (lf 10603487262) (lf 11476787339) (lf 11476787339)) (node (lf 11476983951) (lf 131952938975276) (lf 11476983951) (lf 11476983951)) (node (lf 8781650092566125265038) (lf 103366038880306) (lf 8781650092566125265038) (lf 8781650092566125265038)) (lf 141303419363561)) (node (node (lf 1237015) (lf 109964249628744) (lf 1237015) (lf 1237015)) (node (lf 101717107957911) (lf 1032312) (lf 101717107957911) (lf 101717107957911)) (node (lf 2023623) (lf 7674638258362913259556) (lf 2023623) (lf 2023623)) (lf 14093884496544902398014)) (node (node (lf 303139) (lf 8265069165716397735952) (lf 303139) (lf 303139)) (node (lf 12953559213) (lf 96766150443016) (lf 12953559213) (lf 12953559213)) (node (lf 1876131) (lf 1153052357899960362) (lf 1876131) (lf 1876131)) (lf 3260721))) (node (node (node (lf 1105927) (lf 3178869) (lf 1105927) (lf 1105927)) (node (lf 8560118009301034107016) (lf 8265042151815214858270) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 114912455614661) (lf 96768029491236) (lf 114912455614661) (lf 114912455614661)) (lf 16846250155)) (node (node (lf 113809185431691) (lf 107213659029544) (lf 113809185431691) (lf 113809185431691)) (node (lf 62125695672361) (lf 927836089694666796) (lf 62125695672361) (lf 62125695672361)) (node (lf 62128917192781) (lf 107764756545596) (lf 62128917192781) (lf 62128917192781)) (lf 9445818464107210014896)) (node (node (lf 31337759301641) (lf 6198790635077291409424) (lf 31337759301641) (lf 31337759301641)) (node (lf 35737953558553) (lf 7600959380553625829434) (lf 35737953558553) (lf 35737953558553)) (node (lf 14564270233) (lf 1153024869706203172) (lf 14564270233) (lf 14564270233)) (lf 3482023)) (node (node (lf 1026915284316102818) (lf 756688305382555672) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 106115691405471) (lf 7231862342004387381256) (lf 106115691405471) (lf 106115691405471)) (node (lf 7047258149) (lf 8707800048277673082928) (lf 7047258149) (lf 7047258149)) (lf 3195197))) (node (node (node (lf 13745036271623) (lf 3473789) (lf 13745036271623) (lf 13745036271623)) (node (lf 26941055131685) (lf 11275272232) (lf 26941055131685) (lf 26941055131685)) (node (lf 7969930299079227113608) (lf 103365233573926) (lf 7969930299079227113608) (lf 7969930299079227113608)) (lf 131957302050988)) (node (node (lf 44533509398543) (lf 13087752250) (lf 44533509398543) (lf 44533509398543)) (node (lf 16174686353) (lf 113262180548666) (lf 16174686353) (lf 16174686353)) (node (lf 132505178546321) (lf 127557308317776) (lf 132505178546321) (lf 132505178546321)) (lf 16443654372)) (node (node (lf 7969822186296669536392) (lf 756683910288834576) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 105565532897448) (lf 109959619477576) (lf 105565532897448) (lf 105565532897448)) (node (lf 6510321741) (lf 1153018272770555942) (lf 6510321741) (lf 6510321741)) (lf 3375385)) (node (node (lf 15503646887) (lf 123155503644696) (lf 15503646887) (lf 15503646887)) (node (lf 1441187619047669808) (lf 8560081958509419560968) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 15369543845) (lf 7231979461982978293816) (lf 15369543845) (lf 15369543845)) (lf 3342661)))) (node (node (node (node (lf 1597573) (lf 3375457) (lf 1597573) (lf 1597573)) (node (lf 57727112224777) (lf 7379472335485979164702) (lf 57727112224777) (lf 57727112224777)) (node (lf 1614019) (lf 96766553096206) (lf 1614019) (lf 1614019)) (node (lf 108807751488355205487820872) (lf 1153051259596275772) (lf 108807751488355205487820872) (lf 108807751488355205487820872))) (node (node (lf 6198790635083801870468) (lf 900827137522073616) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 15906218149) (lf 92367030419496) (lf 15906218149) (lf 15906218149)) (node (lf 100949364644900102929465414) (lf 97868346441776) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (lf 62129856913489)) (node (node (lf 12013723795) (lf 983107) (lf 12013723795) (lf 12013723795)) (node (lf 1089973376418857106) (lf 16107044940) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 680007) (lf 6494019616045590200356) (lf 680007) (lf 680007)) (lf 8523833403)) (node (node (lf 12617728148) (lf 7379535378184181071888) (lf 12617728148) (lf 12617728148)) (node (lf 9224227824150620029082) (lf 15839518828) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1153045214564909264) (lf 6936804527508742930474) (lf 1153045214564909264) (lf 1153045214564909264)) (lf 3227943))) (node (node (node (lf 4630683653) (lf 3178861) (lf 4630683653) (lf 4630683653)) (node (lf 128104984289445) (lf 6863008537417445982238) (lf 128104984289445) (lf 128104984289445)) (node (lf 8486430125394151096454) (lf 93468420816916) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1080992018976014504) (lf 1153055660595642472) (lf 1080992018976014504) (lf 1080992018976014504))) (node (node (lf 11611021451) (lf 900827138461597726) (lf 11611021451) (lf 11611021451)) (node (lf 16040419471) (lf 819749698234925100) (lf 16040419471) (lf 16040419471)) (node (lf 53331750412365) (lf 129754318340146) (lf 53331750412365) (lf 53331750412365)) (lf 132507191877809)) (node (node (lf 3691241495) (lf 109964249989192) (lf 3691241495) (lf 3691241495)) (node (lf 101717107859607) (lf 8855274924974350483510) (lf 101717107859607) (lf 101717107859607)) (node (lf 1777753) (lf 1153018272636338212) (lf 1777753) (lf 1777753)) (lf 141303419248833)) (node (node (lf 1351843) (lf 1008885489824694288) (lf 1351843) (lf 1351843)) (node (lf 35738356244511) (lf 104462731952136) (lf 35738356244511) (lf 35738356244511)) (node (lf 1892515) (lf 8560118009296671146032) (lf 1892515) (lf 1892515)) (lf 3277107))) (node (node (node (lf 4765048839) (lf 3408249) (lf 4765048839) (lf 4765048839)) (node (lf 10994736873683535806474) (lf 1008893186406088734) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 114912455614601) (lf 104464611000356) (lf 114912455614601) (lf 114912455614601)) (lf 7584194661)) (node (node (lf 10671497359) (lf 878304193461829676) (lf 10671497359) (lf 10671497359)) (node (lf 62125695639569) (lf 102266795671606) (lf 62125695639569) (lf 62125695639569)) (node (lf 53331750363153) (lf 130854501072956) (lf 53331750363153) (lf 53331750363153)) (lf 9445818463007429755056)) (node (node (lf 10330573028832560988180) (lf 6198817656675055681552) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 66524279136281) (lf 1008908579166224442) (lf 66524279136281) (lf 66524279136281)) (node (lf 680011) (lf 8560226089090658467876) (lf 680011) (lf 680011)) (lf 3227913)) (node (node (lf 1368103) (lf 94568200896536) (lf 1368103) (lf 1368103)) (node (lf 12819325111) (lf 6789149491433807593480) (lf 12819325111) (lf 12819325111)) (node (lf 7852564549) (lf 8781695110963702595632) (lf 7852564549) (lf 7852564549)) (lf 3350935))) (node (node (node (lf 40134926082057) (lf 3383707) (lf 40134926082057) (lf 40134926082057)) (node (lf 59926403964965) (lf 819747499614322728) (lf 59926403964965) (lf 59926403964965)) (node (lf 8560262142083443753096) (lf 129753513033766) (lf 8560262142083443753096) (lf 8560262142083443753096)) (lf 69826572574799)) (node (node (lf 1225023082331250702) (lf 13087801408) (lf 1225023082331250702) (lf 1225023082331250702)) (node (lf 132504104607917) (lf 12483280954) (lf 132504104607917) (lf 132504104607917)) (node (lf 1080987069898670224) (lf 17181573200) (lf 1080987069898670224) (lf 1080987069898670224)) (lf 8523800691)) (node (node (lf 2080595987) (lf 774698305845559312) (lf 2080595987) (lf 2080595987)) (node (lf 105565532782744) (lf 123153758814284) (lf 105565532782744) (lf 105565532782744)) (node (lf 778319) (lf 8560118003799113007142) (lf 778319) (lf 778319)) (lf 3490073)) (node (node (lf 1384489) (lf 8264961083723387158552) (lf 1384489) (lf 1384489)) (node (lf 141300197744829) (lf 7010591485112017682440) (lf 141300197744829) (lf 141300197744829)) (node (lf 7449927751) (lf 8707908139066776682552) (lf 7449927751) (lf 7449927751)) (lf 3490121)))) (node (node (node (node (lf 1597575) (lf 3490145) (lf 1597575) (lf 1597575)) (node (lf 57728185999369) (lf 774706005379743774) (lf 57728185999369) (lf 57728185999369)) (node (lf 97926681079912863791333380) (lf 104463134605326) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 108807751488355205487591464) (lf 9003056050843736145988) (lf 108807751488355205487591464) (lf 108807751488355205487591464))) (node (node (lf 7379454317793767399558) (lf 878288798956634136) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 11879669903) (lf 1080956278002286632) (lf 11879669903) (lf 11879669903)) (node (lf 100949364644899552838074382) (lf 107763951239216) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (lf 62129722695729)) (node (node (lf 151734014066692) (lf 1080963977066709046) (lf 151734014066692) (lf 151734014066692)) (node (lf 31339772796967) (lf 131955220676686) (lf 31339772796967) (lf 31339772796967)) (node (lf 581655) (lf 7010528450110397169700) (lf 581655) (lf 581655)) (lf 8255348797)) (node (node (lf 10551960982613777399822) (lf 900799095412162576) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 35738222026797) (lf 140750642372676) (lf 35738222026797) (lf 35738222026797)) (node (lf 876647) (lf 8707709972986590625834) (lf 876647) (lf 876647)) (lf 3195179))) (node (node (node (lf 11074084997) (lf 3244399) (lf 11074084997) (lf 11074084997)) (node (lf 101716705222793) (lf 7084387480700872769566) (lf 101716705222793) (lf 101716705222793)) (node (lf 44535120437257) (lf 103364025614356) (lf 44535120437257) (lf 44535120437257)) (lf 7449960491)) (node (node (lf 1417361) (lf 107212987891742) (lf 1417361) (lf 1417361)) (node (lf 855780697633505422) (lf 900814488574951468) (lf 855780697633505422) (lf 855780697633505422)) (node (lf 62127843434569) (lf 104465953177656) (lf 62127843434569) (lf 62127843434569)) (lf 141303419347153)) (node (node (lf 12282175639) (lf 131954482479180) (lf 12282175639) (lf 12282175639)) (node (lf 135801968418983) (lf 1008906378532192310) (lf 135801968418983) (lf 135801968418983)) (node (lf 8120901705) (lf 7674674287159932289060) (lf 8120901705) (lf 8120901705)) (lf 141303352131776)) (node (node (lf 1351717) (lf 6346391613663047041048) (lf 1351717) (lf 1351717)) (node (lf 69823350956063) (lf 129751499767816) (lf 69823350956063) (lf 69823350956063)) (node (lf 1990851) (lf 8707709976285125509168) (lf 1990851) (lf 1990851)) (lf 3424567))) (node (node (node (lf 13355786375) (lf 3506553) (lf 13355786375) (lf 13355786375)) (node (lf 11611234443) (lf 100066832859176) (lf 11611234443) (lf 11611234443)) (node (lf 114912455598217) (lf 129753378816036) (lf 114912455598217) (lf 114912455598217)) (lf 7315693645)) (node (node (lf 13892706443) (lf 1080971124496269356) (lf 13892706443) (lf 13892706443)) (node (lf 11879686313) (lf 113261912113206) (lf 11879686313) (lf 11879686313)) (node (lf 123709085573321) (lf 127556100358206) (lf 123709085573321) (lf 123709085573321)) (lf 16577896691)) (node (node (lf 84122774184073) (lf 7379409277394614468624) (lf 84122774184073) (lf 84122774184073)) (node (lf 66524279021593) (lf 1008911876090331200) (lf 66524279021593) (lf 66524279021593)) (node (lf 1007643) (lf 6936741474914936373286) (lf 1007643) (lf 1007643)) (lf 3293455)) (node (node (lf 88859811120682653817520134) (lf 774702703892070424) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 864796144299327646) (lf 6936741458422261956616) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 16443580645) (lf 1153052358302613552) (lf 16443580645) (lf 16443580645)) (lf 3506497))) (node (node (node (lf 79791760605869319544422404) (lf 3506559) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 59927477755949) (lf 837761898123837480) (lf 59927477755949) (lf 59927477755949)) (node (lf 5167996939) (lf 96768432144426) (lf 5167996939) (lf 5167996939)) (lf 13503521126143666995278)) (node (node (lf 11879456911) (lf 1335372) (lf 11879456911) (lf 11879456911)) (node (lf 132504104607889) (lf 123158187999296) (lf 132504104607889) (lf 132504104607889)) (node (lf 942163) (lf 17181769832) (lf 942163) (lf 942163)) (lf 16577781943)) (node (node (lf 1269907) (lf 100065222246416) (lf 1269907) (lf 1269907)) (node (lf 33539064487979) (lf 113258154360910) (lf 33539064487979) (lf 33539064487979)) (node (lf 1827023) (lf 8707709970787567370278) (lf 1827023) (lf 1827023)) (lf 3440927)) (node (node (lf 57727112241189) (lf 900803496411463704) (lf 57727112241189) (lf 57727112241189)) (node (lf 106115557171377) (lf 7674692286165279014920) (lf 106115557171377) (lf 106115557171377)) (node (lf 16577798375) (lf 8781505966376422457404) (lf 16577798375) (lf 16577798375)) (lf 3490125))))) (node (node (node (node (node (lf 90119) (lf 3244369) (lf 90119) (lf 90119)) (node (lf 57728185999399) (lf 92369580261406) (lf 57728185999399) (lf 57728185999399)) (node (lf 9445602264933595545776) (lf 8707908112678497615880) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 15503777959) (lf 8781532987974186729532) (lf 15503777959) (lf 15503777959))) (node (node (lf 110512261111943) (lf 774708755769425936) (lf 110512261111943) (lf 110512261111943)) (node (lf 130303739125925) (lf 864783495888109608) (lf 130303739125925) (lf 130303739125925)) (node (lf 100344827939109294114947140) (lf 107763548586026) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 16040943823)) (node (node (lf 14027202705) (lf 15033720928) (lf 14027202705) (lf 14027202705)) (node (lf 11289920815357025861650) (lf 113263120072776) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 16376332484) (lf 17181868148) (lf 16376332484) (lf 16376332484)) (lf 13872496543863466164280)) (node (node (lf 12550660251) (lf 113259361976336) (lf 12550660251) (lf 12550660251)) (node (lf 138001528627387) (lf 14966636582) (lf 138001528627387) (lf 138001528627387)) (node (lf 1585320401457348696) (lf 6789194546121779052586) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 3195173))) (node (node (node (lf 1597587) (lf 3309923) (lf 1597587) (lf 1597587)) (node (lf 97318121824393) (lf 109961766567966) (lf 97318121824393) (lf 97318121824393)) (node (lf 1026930679425286276) (lf 17181032462) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 132506789388457) (lf 1153051260938453072) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 1269899) (lf 878307490654584856) (lf 1269899) (lf 1269899)) (node (lf 16040583345) (lf 11543347244) (lf 16040583345) (lf 16040583345)) (node (lf 8781650092566125297862) (lf 134152230699056) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 132507192107241)) (node (node (lf 1253525) (lf 1008913531800387648) (lf 1253525) (lf 1253525)) (node (lf 93696104730989123407757334) (lf 15033417824) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 2023641) (lf 6789194542823244169252) (lf 2023641) (lf 2023641)) (lf 1711434935858593852)) (node (node (lf 999903581552459918) (lf 1008885487811264528) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 106115557187757) (lf 90169080578056) (lf 106115557187757) (lf 106115557187757)) (node (lf 1925349) (lf 8707908131370195288106) (lf 1925349) (lf 1925349)) (lf 3457325))) (node (node (node (lf 11074183301) (lf 3457393) (lf 11074183301) (lf 11074183301)) (node (lf 8560118009301034123428) (lf 837756400565698590) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 99135754527523827993837576) (lf 130851816718356) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (lf 16846282987)) (node (node (lf 9961593089371192508422) (lf 900812289282998307) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 1071961176328683662) (lf 94566053675052) (lf 1071961176328683662) (lf 1071961176328683662)) (node (lf 53331750395977) (lf 130854232637496) (lf 53331750395977) (lf 53331750395977)) (lf 132506789224625)) (node (node (lf 12282159239) (lf 123158389522528) (lf 12282159239) (lf 12282159239)) (node (lf 9076653868811560468630) (lf 864793388137316410) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1777817) (lf 8560136017098110894116) (lf 1777817) (lf 1777817)) (lf 3285391)) (node (node (lf 10773348923200854310916) (lf 92369177608216) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 11732417495893935570974) (lf 6493992579054663139336) (lf 11732417495893935570974) (lf 11732417495893935570974)) (node (lf 7315726437) (lf 7674728336952530599984) (lf 7315726437) (lf 7315726437)) (lf 3359035))) (node (node (node (lf 13356032135) (lf 3391869) (lf 13356032135) (lf 13356032135)) (node (lf 15772115115) (lf 113260972589096) (lf 15772115115) (lf 15772115115)) (node (lf 128107132035209) (lf 96768163708966) (lf 128107132035209) (lf 128107132035209)) (lf 131957302051044)) (node (node (lf 1187857) (lf 13087719478) (lf 1187857) (lf 1187857)) (node (lf 16174686377) (lf 105565599039546) (lf 16174686377) (lf 16174686377)) (node (lf 132505178595473) (lf 129755526299716) (lf 132505178595473) (lf 132505178595473)) (lf 8121131123)) (node (node (lf 828746454143238280) (lf 756683907336044560) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 101717107875993) (lf 1080973869248512072) (lf 101717107875993) (lf 101717107875993)) (node (lf 1663131) (lf 7674638259462424887334) (lf 1663131) (lf 1663131)) (lf 3178773)) (node (node (lf 100616656707719) (lf 109961363914776) (lf 100616656707719) (lf 100616656707719)) (node (lf 35738222010417) (lf 7010555456314998652936) (lf 35738222010417) (lf 35738222010417)) (node (lf 15906676901) (lf 8707709980683172020280) (lf 15906676901) (lf 15906676901)) (lf 3227973)))) (node (node (node (node (lf 1138821) (lf 3359067) (lf 1138821) (lf 1138821)) (node (lf 57727649128485) (lf 756691607272882206) (lf 57727649128485) (lf 57727649128485)) (node (lf 1153027620096901296) (lf 90169483231246) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 66528037642313) (lf 8707908141265799938108) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 110511187435657) (lf 13087408144) (lf 110511187435657) (lf 110511187435657)) (node (lf 130304812916909) (lf 900812292907139112) (lf 130304812916909) (lf 130304812916909)) (node (lf 12249124504285802504260) (lf 130853293113386) (lf 12249124504285802504260) (lf 12249124504285802504260)) (lf 62129856946281)) (node (node (lf 3422724115) (lf 16107724912) (lf 3422724115) (lf 3422724115)) (node (lf 133603213598867) (lf 13422805064) (lf 133603213598867) (lf 133603213598867)) (node (lf 729159) (lf 7674593222366639472676) (lf 729159) (lf 729159)) (lf 2056315)) (node (node (lf 12684845205) (lf 9664708624) (lf 12684845205) (lf 12684845205)) (node (lf 138001260109995) (lf 14966784056) (lf 138001260109995) (lf 138001260109995)) (node (lf 123709958062288) (lf 1153018273038991402) (lf 123709958062288) (lf 123709958062288)) (lf 3326245))) (node (node (node (lf 2483101701) (lf 3228009) (lf 2483101701) (lf 2483101701)) (node (lf 128104447402121) (lf 131951999451166) (lf 128104447402121) (lf 128104447402121)) (node (lf 13490512007) (lf 1153051256509267982) (lf 13490512007) (lf 13490512007)) (node (lf 8855486620552901755048) (lf 9003074085033454960744) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 13624270987) (lf 10940039198) (lf 13624270987) (lf 13624270987)) (node (lf 16040419495) (lf 11543707692) (lf 16040419495) (lf 16040419495)) (node (lf 8781650092016033906830) (lf 104465550524466) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 132507192074417)) (node (node (lf 2080579607) (lf 927851487487967304) (lf 2080579607) (lf 2080579607)) (node (lf 135802102669491) (lf 7084387493895012302902) (lf 135802102669491) (lf 135802102669491)) (node (lf 1630359) (lf 8560081973902582349860) (lf 1630359) (lf 1630359)) (lf 14093884496544365527102)) (node (node (lf 319523) (lf 8855364976076177129488) (lf 319523) (lf 319523)) (node (lf 105565801365676) (lf 97865662087176) (lf 105565801365676) (lf 105565801365676)) (node (lf 1925351) (lf 8707664940288851722288) (lf 1925351) (lf 1925351)) (lf 3162419))) (node (node (node (lf 1006706695) (lf 3277173) (lf 1006706695) (lf 1006706695)) (node (lf 1400875) (lf 1008893184392658974) (lf 1400875) (lf 1400875)) (node (lf 128106595147973) (lf 97867541135396) (lf 128106595147973) (lf 128106595147973)) (lf 15772246187)) (node (node (lf 87420906365063) (lf 11544059948) (lf 87420906365063) (lf 87420906365063)) (node (lf 35737416605713) (lf 1080958476622889004) (lf 35737416605713) (lf 35737416605713)) (node (lf 53331750395921) (lf 114361826410556) (lf 53331750395921) (lf 53331750395921)) (lf 8892402629997261095088)) (node (node (lf 31337759285257) (lf 6346364587667236257808) (lf 31337759285257) (lf 31337759285257)) (node (lf 66524816023607) (lf 900822188109135930) (lf 66524816023607) (lf 66524816023607)) (node (lf 761931) (lf 8707718976887310499876) (lf 761931) (lf 761931)) (lf 3514795)) (node (node (lf 8412490009117514285188) (lf 8855193843688383250456) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 12953575607) (lf 8560027915313891016712) (lf 12953575607) (lf 12953575607)) (node (lf 7852630117) (lf 8781587024572645507120) (lf 7852630117) (lf 7852630117)) (lf 3244349))) (node (node (node (lf 22541666230281) (lf 3506557) (lf 22541666230281) (lf 22541666230281)) (node (lf 33538393350187) (lf 11275321384) (lf 33538393350187) (lf 33538393350187)) (node (lf 8560226109437932765320) (lf 107763280150566) (lf 8560226109437932765320) (lf 8560226109437932765320)) (lf 130307833233580)) (node (node (lf 44533509398537) (lf 12885426211) (lf 44533509398537) (lf 44533509398537)) (node (lf 106114751766697) (lf 123157785346106) (lf 106114751766697) (lf 106114751766697)) (node (lf 132506252353681) (lf 129756331606096) (lf 132506252353681) (lf 132506252353681)) (lf 2023543)) (node (node (lf 972878684850667656) (lf 756683910691487760) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 105565532897432) (lf 1008919572671742028) (lf 105565532897432) (lf 105565532897432)) (node (lf 794717) (lf 6936804525309719674918) (lf 794717) (lf 794717)) (lf 3408153)) (node (node (lf 15503515783) (lf 131951596797976) (lf 15503515783) (lf 15503515783)) (node (lf 1441187618913452080) (lf 8707655911099364409352) (lf 1441187618913452080) (lf 1441187618913452080)) (node (lf 1892455) (lf 7674701319752812838968) (lf 1892455) (lf 1892455)) (lf 3408201)))) (node (node (node (node (lf 1138823) (lf 3408225) (lf 1138823) (lf 1138823)) (node (lf 31339370061833) (lf 774706002426953758) (lf 31339370061833) (lf 31339370061833)) (node (lf 1630403) (lf 97866064740366) (lf 1630403) (lf 1630403)) (node (lf 108807751488355205487820840) (lf 1153035866567475262) (lf 108807751488355205487820840) (lf 108807751488355205487820840))) (node (node (lf 7379382255801213173892) (lf 107212048007184) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 8707709976289488486564) (lf 927833890671411240) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 100948774286038799349235726) (lf 101166881374256) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (lf 62129856913457)) (node (node (lf 801725406134829203) (lf 1597560) (lf 801725406134829203) (lf 801725406134829203)) (node (lf 8929061901273685835922) (lf 983116) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 679959) (lf 6567806592340562624548) (lf 679959) (lf 679959)) (lf 16846315707)) (node (node (lf 1302559) (lf 837748703581650960) (lf 1302559) (lf 1302559)) (node (lf 9224227824150619963546) (lf 16376389748) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 843877) (lf 8707691958588081111082) (lf 843877) (lf 843877)) (lf 3309863))) (node (node (node (lf 4630814725) (lf 3244397) (lf 4630814725) (lf 4630814725)) (node (lf 101716168319113) (lf 7084369466302363254814) (lf 101716168319113) (lf 101716168319113)) (node (lf 1646665) (lf 96766955749396) (lf 1646665) (lf 1646665)) (node (lf 7449976939) (lf 1153052362329145452) (lf 7449976939) (lf 7449976939))) (node (node (lf 1417355) (lf 107212987531294) (lf 1417355) (lf 1417355)) (node (lf 12819161231) (lf 7379535393577343860780) (lf 12819161231) (lf 12819161231)) (node (lf 62127843434573) (lf 130853829984306) (lf 62127843434573) (lf 62127843434573)) (lf 141303419347177)) (node (node (lf 10268893331) (lf 113262784528460) (lf 10268893331) (lf 10268893331)) (node (lf 135802102669479) (lf 837769594705231926) (lf 135802102669479) (lf 135802102669479)) (node (lf 6510288969) (lf 8707664933691781955620) (lf 6510288969) (lf 6510288969)) (lf 17248944352)) (node (node (lf 1368227) (lf 1080943083862753296) (lf 1368227) (lf 1368227)) (node (lf 69823350956091) (lf 107761266884616) (lf 69823350956091) (lf 69823350956091)) (node (lf 1990891) (lf 8707691961886615994416) (lf 1990891) (lf 1990891)) (lf 3309875))) (node (node (node (lf 9597689991) (lf 3424633) (lf 9597689991) (lf 9597689991)) (node (lf 90068884532266470469812234) (lf 1080950780041494558) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 128106595147913) (lf 107763145932836) (lf 128106595147913) (lf 128106595147913)) (lf 7584194637)) (node (node (lf 113810124972175) (lf 927836092177694764) (lf 113810124972175) (lf 113810124972175)) (node (lf 62126769446929) (lf 105565330604086) (lf 62126769446929) (lf 62126769446929)) (node (lf 62127843385361) (lf 134153036005436) (lf 62127843385361) (lf 62127843385361)) (lf 1990771)) (node (node (lf 84628054252196339615170568) (lf 6346391609265000529936) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 35737953443865) (lf 1080966173204283450) (lf 35737953443865) (lf 35737953443865)) (node (lf 679963) (lf 8707908128071660404772) (lf 679963) (lf 679963)) (lf 3293449)) (node (node (lf 10846928731713944436742) (lf 6715389545532692463640) (lf 10846928731713944436742) (lf 10846928731713944436742)) (node (lf 105015911309471) (lf 6936723444023752441864) (lf 105015911309471) (lf 105015911309471)) (node (lf 7852564517) (lf 1153049059767681072) (lf 7852564517) (lf 7852564517)) (lf 3375425))) (node (node (node (lf 79790579942186610048679940) (lf 3408255) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 59927477723179) (lf 7084387486198430908456) (lf 59927477723179) (lf 59927477723179)) (node (lf 1663051) (lf 130853024677926) (lf 1663051) (lf 1663051)) (lf 69826438324303)) (node (node (lf 10035389090457605750792) (lf 13423108168) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 106114751733905) (lf 109964048269376) (lf 106114751733905) (lf 106114751733905)) (node (lf 8855446076609906933904) (lf 129757942218856) (lf 8855446076609906933904) (lf 8855446076609906933904)) (lf 8523800679)) (node (node (lf 2080595979) (lf 7600833256674315042832) (lf 2080595979) (lf 2080595979)) (node (lf 1531963) (lf 131949449314380) (lf 1531963) (lf 1531963)) (node (lf 1040479) (lf 8707691956389057855526) (lf 1040479) (lf 1040479)) (lf 3522841)) (node (node (lf 26940786663461) (lf 819738703118647320) (lf 26940786663461) (lf 26940786663461)) (node (lf 106115691389105) (lf 8560117987306438590472) (lf 106115691389105) (lf 106115691389105)) (node (lf 7449927719) (lf 8781695115361749106744) (lf 7449927719) (lf 7449927719)) (lf 3375437)))) (node (node (node (node (lf 1204363) (lf 3514795) (lf 1204363) (lf 1204363)) (node (lf 97318121824421) (lf 774706005782396958) (lf 97318121824421) (lf 97318121824421)) (node (lf 11953940559313576148996) (lf 114358739402766) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 108807751488355205353373736) (lf 8707908152260916215888) (lf 108807751488355205353373736) (lf 108807751488355205353373736))) (node (node (lf 7379454317793767399556) (lf 774708756306296856) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 16040468651) (lf 100067101294636) (lf 16040468651) (lf 16040468651)) (node (lf 131405666967755) (lf 114361021104176) (lf 131405666967755) (lf 131405666967755)) (lf 62129722499121)) (node (node (lf 151734215417860) (lf 1080971125167358006) (lf 151734215417860) (lf 151734215417860)) (node (lf 34638441930791) (lf 13825409102) (lf 34638441930791) (lf 34638441930791)) (node (lf 974871) (lf 8560054952304818077732) (lf 974871) (lf 974871)) (lf 7852630077)) (node (node (lf 10551960982613777367054) (lf 8265042144118633463824) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 4362575931) (lf 1062977062656868435) (lf 4362575931) (lf 4362575931)) (node (lf 942183) (lf 1153024870108856362) (lf 942183) (lf 942183)) (lf 3244331))) (node (node (node (lf 13221568645) (lf 3285391) (lf 13221568645) (lf 13221568645)) (node (lf 128105521225897) (lf 837756397210255390) (lf 128105521225897) (lf 128105521225897)) (node (lf 57729259970569) (lf 104463537258516) (lf 57729259970569) (lf 57729259970569)) (lf 16040960235)) (node (node (lf 1417349) (lf 107212987940894) (lf 1417349) (lf 1417349)) (node (lf 1071961176731369638) (lf 8855337969871575646252) (lf 1071961176731369638) (lf 1071961176731369638)) (node (lf 44535523123217) (lf 107764488110136) (lf 44535523123217) (lf 44535523123217)) (lf 141303419347121)) (node (node (lf 10671546515) (lf 13087211596) (lf 10671546515) (lf 10671546515)) (node (lf 7010591510958326464662) (lf 8855446061760190873654) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 5973286937) (lf 8560118002699601379364) (lf 5973286937) (lf 5973286937)) (lf 141303352131776)) (node (node (lf 10773096719422698307588) (lf 86871619387416) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 34638576148511) (lf 134149546344456) (lf 34638576148511) (lf 34638576148511)) (node (lf 1990819) (lf 8781496952580097933360) (lf 1990819) (lf 1990819)) (lf 3506487))) (node (node (node (lf 10134610055) (lf 3539321) (lf 10134610055) (lf 10134610055)) (node (lf 15772000427) (lf 102265856147496) (lf 15772000427) (lf 15772000427)) (node (lf 128107668906181) (lf 130852890460196) (lf 128107668906181) (lf 128107668906181)) (lf 7315497005)) (node (node (lf 10671480967) (lf 94568939716652) (lf 10671480967) (lf 10671480967)) (node (lf 12953460909) (lf 123157516910646) (lf 12953460909) (lf 12953460909)) (node (lf 132505178595529) (lf 129755123646526) (lf 132505178595529) (lf 132505178595529)) (lf 16846332147)) (node (node (lf 101715094462601) (lf 8264852992934283558928) (lf 101715094462601) (lf 101715094462601)) (node (lf 11511056563710617518104) (lf 8265069192104676802624) (lf 11511056563710617518104) (lf 11511056563710617518104)) (node (lf 104576584825608356753915930) (lf 1153014974235623462) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 3326223)) (node (node (lf 10847144912192639614982) (lf 774702706844860440) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 1581121) (lf 8707628889501600137224) (lf 1581121) (lf 1581121)) (node (lf 15638241477) (lf 1153055656837546032) (lf 15638241477) (lf 15638241477)) (lf 3522881))) (node (node (node (lf 84122371432583) (lf 3539327) (lf 84122371432583) (lf 84122371432583)) (node (lf 59927477723173) (lf 7379562412976084877352) (lf 59927477723173) (lf 59927477723173)) (node (lf 15772278987) (lf 97867943788586) (lf 15772278987) (lf 15772278987)) (lf 132507192090831)) (node (node (lf 14026940559) (lf 1597516) (lf 14026940559) (lf 14026940559)) (node (lf 8855301943827363070096) (lf 131954281152576) (lf 8855301943827363070096) (lf 8855301943827363070096)) (node (lf 679955) (lf 130857722298476) (lf 679955) (lf 679955)) (lf 135805928259766)) (node (node (lf 1269899) (lf 102264245534736) (lf 1269899) (lf 1269899)) (node (lf 34638576115755) (lf 123153759010912) (lf 34638576115755) (lf 34638576115755)) (node (lf 1826975) (lf 8781496947082539794470) (lf 1826975) (lf 1826975)) (lf 3473695)) (node (node (lf 31339370061863) (lf 1008889885857775640) (lf 31339370061863) (lf 31339370061863)) (node (lf 141300197728441) (lf 8560136001704948105224) (lf 141300197728441) (lf 141300197728441)) (node (lf 15638257863) (lf 1153025970828460092) (lf 15638257863) (lf 15638257863)) (lf 3359055))))) (node (node (node (node (node (lf 155655) (lf 3359063) (lf 155655) (lf 155655)) (node (lf 57727112241161) (lf 7084306415907579953182) (lf 57727112241161) (lf 57727112241161)) (node (lf 1153027620231151800) (lf 1153049057083326472) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 9076870068535266164902) (lf 8560226102284798001212) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 84122371432581) (lf 878296495001272336) (lf 84122371432581) (lf 84122371432581)) (node (lf 15906218155) (lf 900812289551695912) (lf 15906218155) (lf 15906218155)) (node (lf 12249052440094493458500) (lf 114360618450986) (lf 12249052440094493458500) (lf 12249052440094493458500)) (lf 16040911055)) (node (node (lf 114910844559497) (lf 15033172035) (lf 114910844559497) (lf 114910844559497)) (node (lf 102816619585683) (lf 123158724870216) (lf 102816619585683) (lf 102816619585683)) (node (lf 14497120404) (lf 6494001601647080685604) (lf 14497120404) (lf 14497120404)) (lf 13872496543863466033208)) (node (node (lf 12550627475) (lf 123154966773776) (lf 12550627475) (lf 12550627475)) (node (lf 103916399648939) (lf 14966669354) (lf 103916399648939) (lf 103916399648939)) (node (lf 1585320401457348688) (lf 6936768498711723900970) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 3227941))) (node (node (node (lf 7158066364012550996100) (lf 3342691) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 128104984289447) (lf 10603823134) (lf 128104984289447) (lf 128104984289447)) (node (lf 5302198343) (lf 1153014972625010702) (lf 5302198343) (lf 5302198343)) (node (lf 132506789159081) (lf 1153052360450097232) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 1400971) (lf 107212585238552) (lf 1400971) (lf 1400971)) (node (lf 16040468623) (lf 113261241024556) (lf 16040468623) (lf 16040468623)) (node (lf 8191291231262545068174) (lf 17181311024) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 141303419363565)) (node (node (lf 10268876933) (lf 1080971125838446656) (lf 10268876933) (lf 10268876933)) (node (lf 105015777091763) (lf 16107110512) (lf 105015777091763) (lf 105015777091763)) (node (lf 1777815) (lf 6936768495413189017636) (lf 1777815) (lf 1777815)) (lf 1711431637323710524)) (node (node (lf 999903581552427150) (lf 1080943082922934288) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 12953559227) (lf 91268592222216) (lf 12953559227) (lf 12953559227)) (node (lf 1990885) (lf 1153049059365027882) (lf 1990885) (lf 1990885)) (lf 3178801))) (node (node (node (lf 13221666949) (lf 3482023) (lf 13221666949) (lf 13221666949)) (node (lf 8560081976655523119240) (lf 8855301933377975222302) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 99135754527527676485877768) (lf 91270471270436) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (lf 16040943819)) (node (node (lf 87420906365067) (lf 927833887449874467) (lf 87420906365067) (lf 87420906365067)) (node (lf 1450033) (lf 94566456328236) (lf 1450033) (lf 1450033)) (node (lf 62127843418185) (lf 17181376568) (lf 62127843418185) (lf 62127843418185)) (lf 141303419117745)) (node (node (lf 6715326495144419672198) (lf 131954482544752) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 1515577) (lf 864793391090106426) (lf 1515577) (lf 1515577)) (node (lf 15101272265) (lf 8707709969688055742500) (lf 15101272265) (lf 15101272265)) (lf 3318163)) (node (node (lf 125905692598437) (lf 7084306412609045069848) (lf 125905692598437) (lf 125905692598437)) (node (lf 106115691405495) (lf 6789140484234552836104) (lf 106115691405495) (lf 106115691405495)) (node (lf 7852597349) (lf 8560172052492199690288) (lf 7852597349) (lf 7852597349)) (lf 3391803))) (node (node (node (lf 7305658333200028598407) (lf 3416479) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 8633913990596238000266) (lf 123156577386536) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 128107668906121) (lf 97867675353126) (lf 128107668906121) (lf 128107668906121)) (lf 1080994218402152620)) (node (node (lf 26939175854089) (lf 12482723875) (lf 26939175854089) (lf 26939175854089)) (node (lf 12953460881) (lf 109963645616186) (lf 12953460881) (lf 12953460881)) (node (lf 132506252353737) (lf 134153572876356) (lf 132506252353737) (lf 132506252353737)) (lf 8121131109)) (node (node (lf 972861642219094152) (lf 8264898028930557345808) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 106115288604825) (lf 927851482857455688) (lf 106115288604825) (lf 106115288604825)) (node (lf 2056347) (lf 8560081975002093977638) (lf 2056347) (lf 2056347)) (lf 3277077)) (node (node (lf 127005875314855) (lf 10201169944) (lf 127005875314855) (lf 127005875314855)) (node (lf 1441187619047702584) (lf 7231916385199915925512) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 16443547845) (lf 8781496956978144444472) (lf 16443547845) (lf 16443547845)) (lf 3260741)))) (node (node (node (node (lf 1204357) (lf 3391835) (lf 1204357) (lf 1204357)) (node (lf 31338833158153) (lf 94568603549726) (lf 31338833158153) (lf 31338833158153)) (node (lf 565315) (lf 91268994875406) (lf 565315) (lf 565315)) (node (lf 66528037642281) (lf 1153049060572987452) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 110512261177481) (lf 878301992559493136) (lf 110512261177481) (lf 110512261177481)) (node (lf 15906250925) (lf 1008898681950797864) (lf 15906250925) (lf 15906250925)) (node (lf 1695823) (lf 134151828045866) (lf 1695823) (lf 1695823)) (lf 62129856946257)) (node (node (lf 10134659219) (lf 983075) (lf 10134659219) (lf 10134659219)) (node (lf 837769598262853778) (lf 13825065036) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 974937) (lf 8560036937906308562980) (lf 974937) (lf 974937)) (lf 1040507)) (node (node (lf 1548443) (lf 8855256889685120040976) (lf 1548443) (lf 1548443)) (node (lf 7010609527555859234970) (lf 14966980688) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 140752589668568) (lf 8707664936990316838954) (lf 140752589668568) (lf 140752589668568)) (lf 3162407))) (node (node (node (lf 4630585349) (lf 3309929) (lf 4630585349) (lf 4630585349)) (node (lf 101716705222821) (lf 10604183582) (lf 101716705222821) (lf 101716705222821)) (node (lf 15503843527) (lf 90169885884436) (lf 15503843527) (lf 15503843527)) (node (lf 1049465172316979368) (lf 1153051262549065832) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 13624500363) (lf 10603749406) (lf 13624500363) (lf 13624500363)) (node (lf 12819193999) (lf 11543756844) (lf 12819193999) (lf 12819193999)) (node (lf 1712209) (lf 114361155321906) (lf 1712209) (lf 1712209)) (lf 141303419363537)) (node (node (lf 3691192343) (lf 1008916280780783688) (lf 3691192343) (lf 3691192343)) (node (lf 105015777091751) (lf 7379535399074901999670) (lf 105015777091751) (lf 105015777091751)) (node (lf 2023575) (lf 8707655926492527198244) (lf 2023575) (lf 2023575)) (lf 14093884494345342271550)) (node (node (lf 352291) (lf 927820696129224720) (lf 352291) (lf 352291)) (node (lf 1564735) (lf 101164197019656) (lf 1564735) (lf 1564735)) (node (lf 1990887) (lf 7010591507102250238000) (lf 1990887) (lf 1990887)) (lf 3195187))) (node (node (node (lf 2617319431) (lf 3252619) (lf 2617319431) (lf 2617319431)) (node (lf 32438613270539) (lf 86869472280606) (lf 32438613270539) (lf 32438613270539)) (node (lf 110514274869385) (lf 101166076067876) (lf 110514274869385) (lf 110514274869385)) (lf 1941613)) (node (node (lf 9731956871) (lf 13087637548) (lf 9731956871) (lf 9731956871)) (node (lf 62125695672337) (lf 1080958477025542188) (lf 62125695672337) (lf 62125695672337)) (node (lf 62127843418129) (lf 127555966140476) (lf 62127843418129) (lf 62127843418129)) (lf 9445818464107209818288)) (node (node (lf 10330428896601853558792) (lf 83572547584016) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 31339772715033) (lf 1008908577555447866) (lf 31339772715033) (lf 31339772715033)) (node (lf 1007709) (lf 7674728330355460833316) (lf 1007709) (lf 1007709)) (lf 3547567)) (node (node (lf 1026913085091496068) (lf 756688308335345688) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 106115691372703) (lf 8707601867903835865096) (lf 106115691372703) (lf 106115691372703)) (node (lf 7315693637) (lf 1153035865627951152) (lf 7315693637) (lf 7315693637)) (lf 3277117))) (node (node (node (lf 40133852274697) (lf 3539325) (lf 40133852274697) (lf 40133852274697)) (node (lf 59926672416811) (lf 7084369471799921393704) (lf 59926672416811) (lf 59926672416811)) (node (lf 8560262138234951729288) (lf 114360350015526) (lf 8560262138234951729288) (lf 8560262138234951729288)) (lf 131957302001836)) (node (node (lf 1225005488064806920) (lf 12886237248) (lf 1225005488064806920) (lf 1225005488064806920)) (node (lf 132503030833321) (lf 131953878499386) (lf 132503030833321) (lf 132503030833321)) (node (lf 1008921229322158224) (lf 130855843250256) (lf 1008921229322158224) (lf 1008921229322158224)) (lf 8523817079)) (node (node (lf 972878684850651272) (lf 94567664025616) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 101717040758936) (lf 1080977167783411788) (lf 101717040758936) (lf 101717040758936)) (node (lf 761933) (lf 7010591501604692099110) (lf 761933) (lf 761933)) (lf 3424537)) (node (node (lf 127005875298439) (lf 10201530392) (lf 127005875298439) (lf 127005875298439)) (node (lf 106115691421881) (lf 1153018270757289992) (lf 106115691421881) (lf 106115691421881)) (node (lf 7449944167) (lf 8707718987882426777656) (lf 7449944167) (lf 7449944167)) (lf 3424585)))) (node (node (node (node (lf 1204359) (lf 3440993) (lf 1204359) (lf 1204359)) (node (lf 57728186064937) (lf 7600833264370896437278) (lf 57728186064937) (lf 57728186064937)) (node (lf 1663171) (lf 101164599672846) (lf 1663171) (lf 1663171)) (node (lf 108807456308923179341512744) (lf 1153035866970128452) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 7379454313395251101828) (lf 107212048367632) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 11879669927) (lf 1008898683561574440) (lf 11879669927) (lf 11879669927)) (node (lf 100949364644900102929465358) (lf 103365904662576) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 62129856716849)) (node (node (lf 1220629) (lf 1335422) (lf 1220629) (lf 1220629)) (node (lf 1499191) (lf 1032268) (lf 1499191) (lf 1499191)) (node (lf 778263) (lf 6789167521225479897124) (lf 778263) (lf 778263)) (lf 16846250171)) (node (node (lf 10551960965571011592206) (lf 864770298393133072) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 9224218816401005428890) (lf 2097235) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 876645) (lf 7231970447087142141994) (lf 876645) (lf 876645)) (lf 3326247))) (node (node (node (lf 1122437) (lf 3342701) (lf 1122437) (lf 1122437)) (node (lf 128105521160357) (lf 8264961087021922041886) (lf 128105521160357) (lf 128105521160357)) (node (lf 57729259986953) (lf 97866467393556) (lf 57729259986953) (lf 57729259986953)) (lf 7315742795)) (node (node (lf 1187973) (lf 1008913529518686238) (lf 1187973) (lf 1187973)) (node (lf 16040583335) (lf 837764093791649836) (lf 16040583335) (lf 16040583335)) (node (lf 44535523155985) (lf 17181327410) (lf 44535523155985) (lf 44535523155985)) (lf 132507057856721)) (node (node (lf 10671562903) (lf 123156241842252) (lf 10671562903) (lf 10671562903)) (node (lf 105015642841255) (lf 864791192469504054) (lf 105015642841255) (lf 105015642841255)) (node (lf 8120967257) (lf 6936804524210208047140) (lf 8120967257) (lf 8120967257)) (lf 17248944320)) (node (node (lf 1400995) (lf 79173293899792) (lf 1400995) (lf 1400995)) (node (lf 35738356211743) (lf 114358336749576) (lf 35738356211743) (lf 35738356211743)) (node (lf 1925315) (lf 7010609521500759752752) (lf 1925315) (lf 1925315)) (lf 3326259))) (node (node (node (lf 10134560903) (lf 3449251) (lf 10134560903) (lf 10134560903)) (node (lf 10994736881380117200906) (lf 86869875294238) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 119311039013061) (lf 114360215797796) (lf 119311039013061) (lf 119311039013061)) (lf 7584194605)) (node (node (lf 13892722831) (lf 927848737165393964) (lf 13892722831) (lf 13892722831)) (node (lf 11216124835161333661736) (lf 109963377180726) (lf 11216124835161333661736) (lf 11216124835161333661736)) (node (lf 62128917192721) (lf 17181409340) (lf 62128917192721) (lf 62128917192721)) (lf 7852679219)) (node (node (lf 10330573028832560988168) (lf 86871082516496) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 66524816023593) (lf 102263038083130) (lf 66524816023593) (lf 66524816023593)) (node (lf 1007691) (lf 8781713118765142343716) (lf 1007691) (lf 1007691)) (lf 3326217)) (node (node (lf 10847144912192706764834) (lf 6862963498122637312024) (lf 10847144912192706764834) (lf 10847144912192706764834)) (node (lf 12819325087) (lf 8560036922513145774088) (lf 12819325087) (lf 12819325087)) (node (lf 6778560549) (lf 8781713125362212110384) (lf 6778560549) (lf 6778560549)) (lf 3408193))) (node (node (node (lf 79791760533807327459983364) (lf 3441023) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 33538393350181) (lf 8855274917277769089064) (lf 33538393350181) (lf 33538393350181)) (node (lf 5302231115) (lf 134151559610406) (lf 5302231115) (lf 5302231115)) (lf 69826438291535)) (node (node (lf 1225023082331250696) (lf 13423370312) (lf 1225023082331250696) (lf 1225023082331250696)) (node (lf 132504104607913) (lf 12885524544) (lf 132504104607913) (lf 132504104607913)) (node (lf 1080987069898621072) (lf 130857453863016) (lf 1080987069898621072) (lf 1080987069898621072)) (lf 8523800631)) (node (node (lf 3959676955) (lf 774698308798349328) (lf 3959676955) (lf 3959676955)) (node (lf 34638710399027) (lf 8456699980) (lf 34638710399027) (lf 34638710399027)) (node (lf 778271) (lf 7231970444888118886438) (lf 778271) (lf 778271)) (lf 3359007)) (node (node (lf 31338833174565) (lf 819738703521300504) (lf 31338833174565) (lf 31338833174565)) (node (lf 141300197744825) (lf 8707691939896383438856) (lf 141300197744825) (lf 141300197744825)) (node (lf 6912794663) (lf 1153051259327840312) (lf 6912794663) (lf 6912794663)) (lf 3391821)))) (node (node (node (node (lf 1335435) (lf 3539297) (lf 1335435) (lf 1335435)) (node (lf 101716168335525) (lf 100066161770526) (lf 101716168335525) (lf 101716168335525)) (node (lf 11953940561512599404548) (lf 127552879132686) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 132506789404873) (lf 8781695128555888640080) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 1138699) (lf 878296495538143256) (lf 1138699) (lf 1138699)) (node (lf 12819243175) (lf 102266124582956) (lf 12819243175) (lf 12819243175)) (node (lf 114912858300559) (lf 127555160834096) (lf 114912858300559) (lf 114912858300559)) (lf 62129454063665)) (node (node (lf 10268876947) (lf 107214598504502) (lf 10268876947) (lf 10268876947)) (node (lf 34638307680295) (lf 13825458254) (lf 34638307680295) (lf 34638307680295)) (node (lf 103367511432038938879508502) (lf 8707628904894762926116) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (lf 1711434936395595868)) (node (node (lf 105014031999119) (lf 8855337954478412857360) (lf 105014031999119) (lf 105014031999119)) (node (lf 4094124077) (lf 78074452492296) (lf 4094124077) (lf 4094124077)) (node (lf 942187) (lf 8707718980185845383210) (lf 942187) (lf 942187)) (lf 3260715))) (node (node (node (lf 1220741) (lf 3342703) (lf 1220741) (lf 1220741)) (node (lf 128104984289417) (lf 8264979101420431556638) (lf 128104984289417) (lf 128104984289417)) (node (lf 57729796874249) (lf 107762072190996) (lf 57729796874249) (lf 57729796874249)) (lf 16846266603)) (node (node (lf 94567664795780) (lf 11275624488) (lf 94567664795780) (lf 94567664795780)) (node (lf 1071953479747289230) (lf 900814491527741484) (lf 1071953479747289230) (lf 1071953479747289230)) (node (lf 62128917192783) (lf 114361557975096) (lf 62128917192783) (lf 62128917192783)) (lf 132507057660081)) (node (node (lf 12282159251) (lf 1080977171206242382) (lf 12282159251) (lf 12282159251)) (node (lf 9076653869361651925158) (lf 1008906380142968886) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 8120901657) (lf 8707691955289546227748) (lf 8120901657) (lf 8120901657)) (lf 3162371)) (node (node (lf 10773348923201055662114) (lf 7379409281792660979736) (lf 10773348923201055662114) (lf 10773348923201055662114)) (node (lf 69823216705591) (lf 17180983304) (lf 69823216705591) (lf 69823216705591)) (node (lf 1597603) (lf 1153024870511509552) (lf 1597603) (lf 1597603)) (lf 3178809))) (node (node (node (lf 11208351879) (lf 3187075) (lf 11208351879) (lf 11208351879)) (node (lf 102815948431499) (lf 105564391079976) (lf 102815948431499) (lf 102815948431499)) (node (lf 128106595131529) (lf 134151425392676) (lf 128106595131529) (lf 128106595131529)) (lf 110016382146554406048989228)) (node (node (lf 13892706439) (lf 94568939765804) (lf 13892706439) (lf 13892706439)) (node (lf 16174686381) (lf 131953610063926) (lf 16174686381) (lf 16174686381)) (node (lf 114912858284177) (lf 134153170223166) (lf 114912858284177) (lf 114912858284177)) (lf 16443662515)) (node (node (lf 101715094446217) (lf 92368640737296) (lf 101715094446217) (lf 101715094446217)) (node (lf 11511308769138242404392) (lf 927847084810944576) (lf 11511308769138242404392) (lf 11511308769138242404392)) (node (lf 2056415) (lf 6789194543922755797030) (lf 2056415) (lf 2056415)) (lf 3457297)) (node (node (lf 12282306727) (lf 100065759117336) (lf 12282306727) (lf 12282306727)) (node (lf 35738356260921) (lf 1153014972222357512) (lf 35738356260921) (lf 35738356260921)) (node (lf 15638241445) (lf 1153025970157371442) (lf 15638241445) (lf 15638241445)) (lf 3547567))) (node (node (node (lf 92918464454791) (lf 878285499884830736) (lf 92918464454791) (lf 92918464454791)) (node (lf 11068532865974057410602) (lf 864783492532666408) (lf 11068532865974057410602) (lf 11068532865974057410602)) (node (lf 13893197963) (lf 101166478721066) (lf 13893197963) (lf 13893197963)) (lf 16175194347)) (node (node (lf 114908697059465) (lf 13825761358) (lf 114908697059465) (lf 114908697059465)) (node (lf 1466419) (lf 12885884992) (lf 1466419) (lf 1466419)) (node (lf 14564237461) (lf 134156257230956) (lf 14564237461) (lf 14564237461)) (lf 66528440295481)) (node (node (lf 1532059) (lf 105562780467216) (lf 1532059) (lf 1532059)) (node (lf 94905178124558541550665754) (lf 131949852033136) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1843297) (lf 1153024869840420902) (lf 1843297) (lf 1843297)) (lf 3490079)) (node (node (lf 26940786663433) (lf 83570937397272) (lf 26940786663433) (lf 26940786663433)) (node (lf 141300197728433) (lf 8707709954294892953608) (lf 141300197728433) (lf 141300197728433)) (node (lf 15638257831) (lf 7674728343549600366652) (lf 15638257831) (lf 15638257831)) (lf 3440975))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3424599) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 31339370061861) (lf 7379454321087469649950) (lf 31339370061861) (lf 31339370061861)) (node (lf 1153027620231151792) (lf 1153051256106614792) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 1908841) (lf 8781587031169715273788) (lf 1908841) (lf 1908841))) (node (node (lf 92918464454789) (lf 9663963152) (lf 92918464454789) (lf 92918464454789)) (node (lf 103915728511141) (lf 7600959370658021179432) (lf 103915728511141) (lf 103915728511141)) (node (lf 12249124497688531386436) (lf 127554758180906) (lf 12249124497688531386436) (lf 12249124497688531386436)) (lf 1080995317913796814)) (node (node (lf 936845489248256136) (lf 15033983072) (lf 936845489248256136) (lf 936845489248256136)) (node (lf 133603213631667) (lf 131954818023496) (lf 133603213631667) (lf 133603213631667)) (node (lf 16376332436) (lf 6789149506826970382372) (lf 16376332436) (lf 16376332436)) (lf 13872496543862660726840)) (node (node (lf 12550627467) (lf 131951059927056) (lf 12550627467) (lf 12550627467)) (node (lf 138001394393267) (lf 14966718512) (lf 138001394393267) (lf 138001394393267)) (node (lf 1585320401457315920) (lf 7010555475006696325162) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3260709))) (node (node (node (lf 1089541) (lf 3178857) (lf 1089541) (lf 1089541)) (node (lf 101716168335497) (lf 113260301500446) (lf 101716168335497) (lf 101716168335497)) (node (lf 13893181639) (lf 8781496933888400261134) (lf 13893181639) (lf 13893181639)) (node (lf 1080992019110461640) (lf 1153055658985029712) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 1663115) (lf 774708756708950046) (lf 1663115) (lf 1663115)) (node (lf 12819194023) (lf 123156845821996) (lf 12819194023) (lf 12819194023)) (node (lf 8781650092566125297806) (lf 101167015591986) (lf 8781650092566125297806) (lf 8781650092566125297806)) (lf 132507192107217)) (node (node (lf 1220741) (lf 105564056043584) (lf 1220741) (lf 1220741)) (node (lf 101717107957927) (lf 16107159664) (lf 101717107957927) (lf 101717107957927)) (node (lf 1826967) (lf 7010555471708161441828) (lf 1826967) (lf 1826967)) (lf 14093884496544902529118)) (node (node (lf 8191210140077751713934) (lf 79173293539344) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 12685107373) (lf 93467615510536) (lf 12685107373) (lf 12685107373)) (node (lf 1876163) (lf 1153051258388316202) (lf 1876163) (lf 1876163)) (lf 3211569))) (node (node (node (lf 13221798021) (lf 3359091) (lf 13221798021) (lf 13221798021)) (node (lf 8560118009301034123400) (lf 864777998329970718) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 99135754527527676485861384) (lf 93469494558756) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (lf 16040943787)) (node (node (lf 9731956875) (lf 107213658980392) (lf 9731956875) (lf 9731956875)) (node (lf 26941055115281) (lf 927836089292013612) (lf 26941055115281) (lf 26941055115281)) (node (lf 44535388905489) (lf 104466221613116) (lf 44535388905489) (lf 44535388905489)) (lf 9445818464107210014928)) (node (node (lf 1253401) (lf 13087260792) (lf 1253401) (lf 1253401)) (node (lf 35737953558569) (lf 864793391492759610) (lf 35737953558569) (lf 35737953558569)) (node (lf 15101272217) (lf 8781496945983028166692) (lf 15101272217) (lf 15101272217)) (lf 3350935)) (node (node (lf 774711505958748292) (lf 7379454317788934766616) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 12953575611) (lf 6936714436824497684488) (lf 12953575611) (lf 12953575611)) (node (lf 7047258181) (lf 8560226095687728234544) (lf 7047258181) (lf 7047258181)) (lf 3506491))) (node (node (node (lf 1122313) (lf 3441021) (lf 1122313) (lf 1122313)) (node (lf 1417261) (lf 131952670539816) (lf 1417261) (lf 1417261)) (node (lf 8560262142083443769540) (lf 101166210285606) (lf 8560262142083443769540) (lf 8560262142083443769540)) (lf 1080994218402152620)) (node (node (lf 44531361898505) (lf 12483584058) (lf 44531361898505) (lf 44531361898505)) (node (lf 16174817457) (lf 12482871354) (lf 16174817457) (lf 16174817457)) (node (lf 123709085524113) (lf 17181474884) (lf 123709085524113) (lf 123709085524113)) (lf 1675405039932162148)) (node (node (lf 972878684850667668) (lf 8855193839290336739344) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 864792845495894168) (lf 8855446071655795523656) (lf 864792845495894168) (lf 864792845495894168)) (node (lf 137453853294746) (lf 8707655927592038826022) (lf 137453853294746) (lf 137453853294746)) (lf 3293461)) (node (node (lf 12282290311) (lf 113259898847256) (lf 12282290311) (lf 12282290311)) (node (lf 1441187619047702576) (lf 7674638242969750470664) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 16443547813) (lf 1153024871048380472) (lf 16443547813) (lf 16443547813)) (lf 3293509)))) (node (node (node (node (lf 1335429) (lf 3318163) (lf 1335429) (lf 1335429)) (node (lf 57728185999397) (lf 6862963501421172195358) (lf 57728185999397) (lf 57728185999397)) (node (lf 581699) (lf 93468018163726) (lf 581699) (lf 581699)) (node (lf 66527500509225) (lf 8781713131959281877052) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 110512261243017) (lf 878307490117713936) (lf 110512261243017) (lf 110512261243017)) (node (lf 12684992677) (lf 1080956277062467624) (lf 12684992677) (lf 12684992677)) (node (lf 61028331806735) (lf 17181261866) (lf 61028331806735) (lf 61028331806735)) (lf 62129856946225)) (node (node (lf 12013707411) (lf 1335416) (lf 12013707411) (lf 12013707411)) (node (lf 1089971177395601554) (lf 15033172044) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 729111) (lf 8707610890496253411364) (lf 729111) (lf 729111)) (lf 1007675)) (node (node (lf 1548437) (lf 819734305474789392) (lf 1548437) (lf 1548437)) (node (lf 9224227824150620029098) (lf 15571083368) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 140752589668560) (lf 1153019372550635562) (lf 140752589668560) (lf 140752589668560)) (lf 3211559))) (node (node (node (lf 2483200005) (lf 3342697) (lf 2483200005) (lf 2483200005)) (node (lf 97318121808009) (lf 10604232734) (lf 97318121808009) (lf 97318121808009)) (node (lf 13893165191) (lf 91269397528596) (lf 13893165191) (lf 13893165191)) (node (lf 1080992019110232232) (lf 1153052362060709992) (lf 1080992019110232232) (lf 1080992019110232232))) (node (node (lf 1187979) (lf 13087522846) (lf 1187979) (lf 1187979)) (node (lf 16040583339) (lf 6863008545114027376684) (lf 16040583339) (lf 16040583339)) (node (lf 44535523156041) (lf 127555295051826) (lf 44535523156041) (lf 44535523156041)) (lf 141303419363505)) (node (node (lf 2080563219) (lf 1080973874818842696) (lf 2080563219) (lf 2080563219)) (node (lf 135802505339063) (lf 837769591349788726) (lf 135802505339063) (lf 135802505339063)) (node (lf 1108007568620961942) (lf 8781442902787499622436) (lf 1108007568620961942) (lf 1108007568620961942)) (lf 115457101795695841518534718)) (node (node (lf 417827) (lf 8855446040869469945872) (lf 417827) (lf 417827)) (node (lf 35738356244535) (lf 103363220307976) (lf 35738356244535) (lf 35738356244535)) (node (lf 1892547) (lf 7674674293757002055728) (lf 1892547) (lf 1892547)) (lf 3227955))) (node (node (node (lf 2617368583) (lf 3375481) (lf 2617368583) (lf 2617368583)) (node (lf 10994736881380184383522) (lf 927828392710619166) (lf 10994736881380184383522) (lf 10994736881380184383522)) (node (lf 128107132035271) (lf 103365099356196) (lf 128107132035271) (lf 128107132035271)) (lf 7315742797)) (node (node (lf 113809185431687) (lf 837764099630121004) (lf 113809185431687) (lf 113809185431687)) (node (lf 35737416572945) (lf 94566456688684) (lf 35737416572945) (lf 35737416572945)) (node (lf 62128917192777) (lf 129754989428796) (lf 62128917192777) (lf 62128917192777)) (lf 9445818464106941382832)) (node (node (lf 10330573011789929414664) (lf 684626316250775568) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 66524279136297) (lf 927843785873408058) (lf 66524279136297) (lf 66524279136297)) (node (lf 761883) (lf 8560172045895129923620) (lf 761883) (lf 761883)) (lf 3178761)) (node (node (lf 1026915284114751620) (lf 756688308737998872) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 12953575583) (lf 6494001586253917896712) (lf 12953575583) (lf 12953575583)) (node (lf 7315693605) (lf 8707908134668730171440) (lf 7315693605) (lf 7315693605)) (lf 3211583))) (node (node (node (lf 40134926016521) (lf 3359103) (lf 40134926016521) (lf 40134926016521)) (node (lf 33538124898341) (lf 819747496258879528) (lf 33538124898341) (lf 33538124898341)) (node (lf 8560262142083443769480) (lf 127554489745446) (lf 8560262142083443769480) (lf 8560262142083443769480)) (lf 1957999)) (node (node (lf 1225023080250851336) (lf 12885450816) (lf 1225023080250851336) (lf 1225023080250851336)) (node (lf 106114751766673) (lf 12483231802) (lf 106114751766673) (lf 106114751766673)) (node (lf 1080978823360086160) (lf 134154378182736) (lf 1080978823360086160) (lf 1080978823360086160)) (lf 8121147447)) (node (node (lf 1269787) (lf 6862963493724590800912) (lf 1269787) (lf 1269787)) (node (lf 864792845495894168) (lf 1080987063388209228) (lf 864792845495894168) (lf 864792845495894168)) (node (lf 794719) (lf 7674674288259443916838) (lf 794719) (lf 794719)) (lf 3473689)) (node (node (lf 8486322021408760414342) (lf 10201579544) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 106115691421873) (lf 6936804508817045258248) (lf 106115691421873) (lf 106115691421873)) (node (lf 7047274535) (lf 1153035866164822072) (lf 7047274535) (lf 7047274535)) (lf 3457353)))) (node (node (node (node (lf 1335431) (lf 3473761) (lf 1335431) (lf 1335431)) (node (lf 57727649128457) (lf 8855211861385427648542) (lf 57727649128457) (lf 57727649128457)) (node (lf 1613893) (lf 103363622961166) (lf 1613893) (lf 1613893)) (node (lf 108807751456828358694338600) (lf 8707908145663846449220) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 7379454317793297612932) (lf 107212048416784) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 12819243179) (lf 1080956277599633448) (lf 12819243179) (lf 12819243179)) (node (lf 100949364644900102929432590) (lf 104465416306736) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 62129722695761)) (node (node (lf 1243006692703223812) (lf 1597566) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 34638441930803) (lf 123159127523406) (lf 34638441930803) (lf 34638441930803)) (node (lf 974919) (lf 6936741473815424745508) (lf 974919) (lf 974919)) (lf 138004951548090)) (node (node (lf 10551960982613777399830) (lf 864770301345923088) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 1548349) (lf 2097375) (lf 1548349) (lf 1548349)) (node (lf 942181) (lf 8560136020396645777450) (lf 942181) (lf 942181)) (lf 3162411))) (node (node (node (lf 10000343173) (lf 3162479) (lf 10000343173) (lf 10000343173)) (node (lf 128104447385737) (lf 819742002056183838) (lf 128104447385737) (lf 128104447385737)) (node (lf 57729796874309) (lf 101165002326036) (lf 57729796874309) (lf 57729796874309)) (lf 7315742763)) (node (node (lf 11611021445) (lf 1080971123556745246) (lf 11611021445) (lf 11611021445)) (node (lf 16040386703) (lf 837764096744439852) (lf 16040386703) (lf 16040386703)) (node (lf 53331750412361) (lf 103366441533496) (lf 53331750412361) (lf 53331750412361)) (lf 132507057856689)) (node (node (lf 10268893319) (lf 123158389325900) (lf 10268893319) (lf 10268893319)) (node (lf 100617327796375) (lf 8855337975369133785142) (lf 100617327796375) (lf 100617327796375)) (node (lf 6510288921) (lf 7010591500505180471332) (lf 6510288921) (lf 6510288921)) (lf 17248813248)) (node (node (lf 1466531) (lf 6198817661073102192664) (lf 1466531) (lf 1466531)) (node (lf 69823350956087) (lf 127552476479496) (lf 69823350956087) (lf 69823350956087)) (node (lf 1925283) (lf 7674692308155511570480) (lf 1925283) (lf 1925283)) (lf 3359031))) (node (node (node (lf 11208302727) (lf 3473785) (lf 11208302727) (lf 11208302727)) (node (lf 12550774955) (lf 94569274638376) (lf 12550774955) (lf 12550774955)) (node (lf 128107132035269) (lf 127554355527716) (lf 128107132035269) (lf 128107132035269)) (lf 62129722466349)) (node (node (lf 10671480971) (lf 1080958479508570156) (lf 10671480971) (lf 10671480971)) (node (lf 11216124835161333661712) (lf 12214435894) (lf 11216124835161333661712) (lf 11216124835161333661712)) (node (lf 101553901283135817486237712) (lf 114361960628286) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (lf 111830139851395719213236274)) (node (node (lf 10330573028832560971784) (lf 7084261372214724771856) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 66524816023577) (lf 927847081589702720) (lf 66524816023577) (lf 66524816023577)) (node (lf 614427) (lf 1153051257985663012) (lf 614427) (lf 614427)) (lf 3211535)) (node (node (lf 10847144904496058220550) (lf 7379472332187444281368) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 12819292319) (lf 8707610875103090622472) (lf 12819292319) (lf 12819292319)) (node (lf 15906709733) (lf 1153051258790969392) (lf 15906709733) (lf 15906709733)) (lf 3440961))) (node (node (node (lf 79791760605864921497911300) (lf 3473791) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 59926672416805) (lf 837761897721184296) (lf 59926672416805) (lf 59926672416805)) (node (lf 7181279307) (lf 17181229094) (lf 7181279307) (lf 7181279307)) (lf 13503584177088541573222)) (node (node (lf 9731956873) (lf 622627) (lf 9731956873) (lf 9731956873)) (node (lf 132503030800529) (lf 113262583201856) (lf 132503030800529) (lf 132503030800529)) (node (lf 680003) (lf 134155988795496) (lf 680003) (lf 680003)) (lf 16577880247)) (node (node (lf 1302683) (lf 774698309201002512) (lf 1302683) (lf 1302683)) (node (lf 34638710399019) (lf 8855446074954330406990) (lf 34638710399019) (lf 34638710399019)) (node (lf 1843423) (lf 8560136018197622521894) (lf 1843423) (lf 1843423)) (lf 3408159)) (node (node (lf 22542605918217) (lf 7379535382582227583000) (lf 22542605918217) (lf 22542605918217)) (node (lf 141300197744817) (lf 7231970428395444469768) (lf 141300197744817) (lf 141300197744817)) (node (lf 16040927463) (lf 8707718990081450033212) (lf 16040927463) (lf 16040927463)) (lf 3457357)))) (node (node (node (node (lf 1597579) (lf 3162467) (lf 1597579) (lf 1597579)) (node (lf 92919941079177) (lf 102265185058846) (lf 92919941079177) (lf 92919941079177)) (node (lf 15369576645) (lf 129751902421006) (lf 15369576645) (lf 15369576645)) (node (lf 132506789404841) (lf 1153049061915164752) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 2885804043) (lf 10939990040) (lf 2885804043) (lf 2885804043)) (node (lf 11879637135) (lf 105564659515436) (lf 11879637135) (lf 11879637135)) (node (lf 131405666967695) (lf 129754184122416) (lf 131405666967695) (lf 131405666967695)) (lf 13577312605488510795824)) (node (node (lf 1220755) (lf 900827140743299136) (lf 1220755) (lf 1220755)) (node (lf 93696104730989123407855638) (lf 131956428636256) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1827033) (lf 1153014974101405732) (lf 1827033) (lf 1827033)) (lf 1711434936395595836)) (node (node (lf 999886538786652302) (lf 900799098364952592) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 4362575917) (lf 6936615357632695353352) (lf 4362575917) (lf 4362575917)) (node (lf 106994141370981130044981282) (lf 1153025969620500522) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3309867))) (node (node (node (lf 1351813) (lf 3375473) (lf 1351813) (lf 1351813)) (node (lf 128105521160329) (lf 8855274911780210950174) (lf 128105521160329) (lf 128105521160329)) (node (lf 99135754527527676485877828) (lf 114359142055956) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (lf 15906726091)) (node (node (lf 1171471) (lf 13087604776) (lf 1171471) (lf 1171471)) (node (lf 1071961176731369614) (lf 927836086473424940) (lf 1071961176731369614) (lf 1071961176731369614)) (node (lf 53331750412305) (lf 127555697705016) (lf 53331750412305) (lf 53331750412305)) (lf 141303419314385)) (node (node (lf 10671546503) (lf 113260637438030) (lf 10671546503) (lf 10671546503)) (node (lf 9076626847213796245654) (lf 1008906380545622070) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1843417) (lf 7010609514903689986084) (lf 1843417) (lf 1843417)) (lf 3195139)) (node (node (lf 88255274378863047984037892) (lf 8264852997332330070040) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 69823216705567) (lf 6125057697579801018376) (lf 69823216705567) (lf 69823216705567)) (node (lf 8929278100447367282850) (lf 8707718983484380266544) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3211577))) (node (node (node (lf 13355835527) (lf 3219847) (lf 13355835527) (lf 13355835527)) (node (lf 129205167038635) (lf 109962437656616) (lf 129205167038635) (lf 129205167038635)) (node (lf 128107668971721) (lf 17181212708) (lf 128107668971721) (lf 128107668971721)) (lf 132507057873069)) (node (node (lf 13892837519) (lf 107213927465004) (lf 13892837519) (lf 13892837519)) (node (lf 12953460905) (lf 12214796342) (lf 12953460905) (lf 12953460905)) (node (lf 132506252353743) (lf 17181425726) (lf 132506252353743) (lf 132506252353743)) (lf 16846315699)) (node (node (lf 119309428007061) (lf 7084306408210998558736) (lf 119309428007061) (lf 119309428007061)) (node (lf 106115288719529) (lf 1080969472141819968) (lf 106115288719529) (lf 106115288719529)) (node (lf 1826971) (lf 6936768496512700645414) (lf 1826971) (lf 1826971)) (lf 3490065)) (node (node (lf 11342766215) (lf 102264782405656) (lf 11342766215) (lf 11342766215)) (node (lf 35738356260913) (lf 6789194527430081380360) (lf 35738356260913) (lf 35738356260913)) (node (lf 16443613413) (lf 1153035865762168882) (lf 16443613413) (lf 16443613413)) (lf 3178821))) (node (node (node (lf 110510650499207) (lf 878288798419763216) (lf 110510650499207) (lf 110510650499207)) (node (lf 11879686315) (lf 8265006128515753967656) (lf 11879686315) (lf 11879686315)) (node (lf 1053955576127045770) (lf 103365502009386) (lf 1053955576127045770) (lf 1053955576127045770)) (lf 16175194343)) (node (node (lf 11879456905) (lf 13826023502) (lf 11879456905) (lf 11879456905)) (node (lf 11289668611578869858322) (lf 12885934144) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 16443449493) (lf 17181802604) (lf 16443449493) (lf 16443449493)) (lf 66528306077753)) (node (node (lf 10671579283) (lf 109960827043856) (lf 10671579283) (lf 10671579283)) (node (lf 94905178124558541550600218) (lf 14966489108) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 12986944728738600517712) (lf 8560226090190170095654) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3522847)) (node (node (lf 57727649128487) (lf 1008889887468552216) (lf 57727649128487) (lf 57727649128487)) (node (lf 141300197695665) (lf 8781496930589865377800) (lf 141300197695665) (lf 141300197695665)) (node (lf 16040911015) (lf 8560172059089269456956) (lf 16040911015) (lf 16040911015)) (lf 3457359))))))
set_option maxRecDepth 524288 in
private def p26611 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x3c5e2bd8f169eff0e6c1f24f7d8dda0ecc7894f7b832e3bd41f44f799de60f9a7b6c5770e623db203dc08500f6009277dc56f0a6a15ac77d47c590ca1f127bbc03501791ede43887b69e5b05dc2bd81350a8e3924739858d07e20fd479681909e7f3c8c427480590e2201428e4775876a1dd479f4f758ab23c6a787c6e10e0916262bb84e50a8a16223bac77507363c3a3edc7dd0fb53c9e40c839b1e4d3dce43b87ff908a1ffa7b8c06d02a93d2e2ba83c11e953dbe3948f250b053db6275858e9ed714e430587069ed315dc7b14f199cda3c627b3c3c5074a10021e6c17707993c661e8839107260c1c78c4f6589a201b45da4f6382820f5c7244f6181ae00927afc4e309513d7628b84449eb71c3478d4f5980da053a728c57b1ca13d2e3868f4b1c893d5e29984d10b0139461e48e509e631f4c3ec887110361dd440c8f31032d3d5678a812b103a065c3bfc7dd0efd3d4e18f87b990aa1ee27a8c1511e9f20547a6c8550ed93bfe1f2871102ea1f4c4388efe9e9705b478d4ef79dee065a793cf2707c93d2643288630e453d1e3e987d910e2206c3ba8819032e153c2c14f45876e3c467888f209de73bcc4374f438af60f547284eef8af60f547774f418ade130c2c04f3f82623c1279eccb907c6325a79dc06702a93ce608a81509e6f206c40c4f35821e0c32799c56502a1026e215852e81330264004809a9e63143c2c14f2f8e1e0e6c3904f2d82d6028402981209e5715cc7954eff8ae63bfa1e6c57b079a05040d04f2b8b0620444388eff8eea21bc77f4f038ae63c0a35fc13f0d7d06060c080c5033d3ca640c8f2790361f62792c8111e4721c44374f218ae61bd41db87289e3f031405a80249e3b048c0c84f1b8ae61bd41e087289e33098c2df4f1787a605047284f158a6e160a789c7291e2321bc787c8710fa60f92781c56b1de23c0c431850d10ca204c2c14f0d87aa0eaa090c121023a0092785c42708dd3c2673387209e0f21944314f058aea0ec40ba81968fd721943f54f038ae61c3477887291e03218c43288729dff065c28d87289dfb04d40b34efb8e42160c733ce6710c51df640d877c9df3206440d88589def0f9477ac7751de721c43e94ef18e1a1c82777c1351ca119b62bb866c837f00cc0df4eed8a821412301c3570a7a0552300c6030c0214ba031c1b30c06018a775c8591dd3206c3b84ee78f561e02772c5d70c513b8e2ed844b0c593ace0d4837b04e23aca765c5ad0dd11f062d986e8838306a40e047bd862a0da23c6c641014a3b2a2c9c6b70bae17f4112862883ab06a43de87c110ba20ec3c6878703aa074c2c9800103813b8631c8ede8f9b20ec3e64edf813e094276ecea10f013b6e0db86dd061d3b660db86df061d1f9e40787e69daf3ad43c041c38352070a76ac5df0dd13b4e2fc85be9da309fc132441b881a106a0dec1a903793b3e0db8015061d3b361d883af14393b2e14282649d9315042974ec7835217240e1406380c607ba415c84d10553b1631d8664830b061c0c280249d870f1c1c64ec18d4a199275fc5dd1d491cf62ee81ce800f1cf4003473f8e7e001a419c84d1065107620685d108391eae42e87aa8ee705543a6c74d0ee53af63d7884d0f3507360d885dd03993aee2f18eb983620732425c0630a5d0a3e3f2883b1095071e0d8803f051e071a3cbc79710ba1f7a0e4c1b103913ade2f38835836200fc0e647478e8e20d275ac85d0f191e460d880470bd207323a0c7410f2120962cf874710493ace31b824e9d63198c757c63d0c7e159a0f6c5bf004a07b42df80250df23ab60a183409d571b74374479990be1e62754c1b1007e071a3d8c10b05fd1d0e3a187b0839f06c40e74ea583623a92753c1b10bce3a9601f81ce8ecf104402385e908451d163a287669d4706c42ee81c89d4321743cb4e9f8f1e1eb642f87ac9d3b06bc002804906020c540f74e9b8a4a0d0274cc5410a0d3a5e42687e29d2b08b4749c1b1038d3a460d880470bd2072a747c8330f0b21343c24e8d8b9e00bc0e14e8b8c9602b4132466d8a7e162a334c6690b4619b2744c1ad009e075a743c8710ee93a162ed86269d0737bc70483dd1c253a064c489ed00da2c2273fc04d0bde075a73ec3e90e97214c42a87d68e93215c42c87490e961fbc3b884450a32054a73dc8450fdd39e62bb854509ce162a35fc0cb1ce518c635f862f8c6216843174e778aee14fc2974e7583fe07cc5e54e7382ee067a738c5791cb5112e22d844b0a5d190e32186869cdf0e54736c7150e2616fa238c181004911ae238852108d539ae0d885e9039d190e32286430acd05a62a481689cd305e40bd80248c3715240b546198c36164c30c4e6790ca204a732c4750909398e23e84aa9cc3314c1168c988a2b146c28a87289cbf095c16c82be9cbb15dc26c8e5b884e12a272ccbcf17be080c5f445658eea21c43b4438f8e5205b63be881b10f1058e0b6852502c50e361c785650719395e2f686390cf1395609d817f034d394e2ec86269ca3060c0d04e4f9226243c2df4e4d8a7a0d443824e4b876a3912724c1770341391e4f68afd06922b7a722c131032d390e2b484cb090939062b784d50a6e161a71fc5690ade132c2bfc5370afd028e0518e3d814e159a71dc033005a2f3271cc5b70b46010c0e74e37821e0c3a71ac1a9037d35562e685d51aa9) (q (ReplayFast.packedGroup 6 0x21c60608870a0771ffc3bd409b80b6026a81cc70d0e4d40de28d8704a06b19c439350338aaa1c9a818c5590e5140be05180bc9eeb3a1c7918e459eea3912816c5bf08f619ec251502b8e1a40a637687269e7f3c6c79f8e4ca04f40547758fa8a04b1de43fe8870a04740547758e4ca01f0f048078f1aa043146437f8154a03f00d405e801301254076388901b8dda1ca280cc6e11f7d3ea61a88fa8a02f109c2525015825a0d440aa50138dda3dba808c425092539ae0a18e6aa01f21e43be819aa01b0354253500b81aa041a804c70d0e39401e79285829ca717647658e52a00b04ec01250038dda1c3439450018ca61a7a7ffc5370b0d3ff62928e729ff717942114ff98e220eec1c74ff78aae124a7fac5db08453eae0ee82c09d5b078c7564f5f90423d7c7d584170dc214227f9c1dd048d1d8e00387629fb3191c1324fd182aa3d347c84fab8c161c227c8c8150b0d3e0e40885869ebf3eec410860b087e145c3834f5788ea1242022c04508453d1e0688f8a9e63077419d4edf8ce21242768c42708cd3a761a68fd09d1b00dc01d85049cff050c73ac0590a5d39ae09e802490e315c47ec48658ad63e0a42fc56f1e8d21762b78f308e9314ec3a4485583663a72429c1751f2121360ba8faa908f00fc73548458af23d7a41ec56f1ead06fe2ea81be907706d4768483783563b7a417c1fd1ce91ec60d787b09047081473f481b83523a320ccc5750331074e0d581d28b0f15bc2c34301835e0c02181c1af06050bfe0d782fe83af06ac0eb41db8356076a128c1ad04a1094e0d68252849f06b41274255835a095220cc40d0831124e2b884928b0b15bc2c247298ae61ca20cac5750329066e2ba819a8e5715cc39547278ae61c9a397c5730e5d12662b88498892f15c424b44918ae2124224ac571092906ee0d481ba9013206c404475f90361d7a3f8c81b0fe11d4642687509017217c405473f90be1cfa3f0c85f0fc11f2642f87c88f07217c3c147f7908a1fda3d1c8450f451d76422875c8a3b215428e482190aa214a403c865100d1fd643287f48daf21c436b455b90e2156a3e1c8710f851f463e8883c901f1f4441747e98fa21fa23acc80f0eb11d4e40787528ecb20ec3b2459f90ba167a003c85d000d207e42e88368daf211c36b459f903e167a406c8230b3d202e410859e8ab7202c2ad4807901a156a28ec8070a392026404851c9fe31bb47c6c71102ea3e327f7c5ef03b306ac0ec4fed8bb21ba27f5c131032f15d40cb4fe98a6e16062b785809fcf05dc09a81a08e5b15cc3964e4d8dde3932725c5751c953ece2a48fb29cb7136c72d4f35836e3cd220ec03108393b860d68ee08d7f15ec35f4e738af639ca731c5791cc5072e0d881ca83df06cc0f7458f8aee163a2c6c5770b19162e2bb858a88ff105423f44238822108a252c579094916462bb85908863104c2184265836a0992253c579094d128e2bc84a2895315e425444ab8af212aa188c1b706210c4e0db8312861f06dc187430d836e0c3271bc1b71c6d06962bd81a4833f15ec0cf41a18af606827c5c3d31f151e360da878c9d1706d47454e558af639527f2c025024204cc0b24fe382ee3f860a083d7034f15ec0d34f638af63d8a724c57b1c913f7e214852e9fbb15ec35f80af01ee009409d8e729fb713243298e229fb306542ab84929faf109c26e846e9fab194c7e9c47509053f46096857f8a6e15bc0aa8f4f0afd1dce3b9881c9f9f03440c183d5034715ec0d14fcd806a02427e5c12d06453c560c881271083047c41944438c1e110a419c0af004920662bc84270a5d1fe63e28776830315ec0c047e390661f8a3f6c8410fd91fbe43587eb90361fe23b8c4251cca11043f587f48edb15bc78a8819102a206c42a88590eda3e9a221c0710a7a0d647e5851b0a2e05543b78771108a206c3f7885908861c24065c4170dc2140a062c0c5019600927d3c53d06b201c43078fa68b0715bc2c14f838a6a3e0a7c8c12b1f213f2e29e83590c1e3f24383851910ae2164422881b0fde1dc4221814d082e04542824fc98a7a0d64038860f1f8f055477587069f073e0c3904fc58aea04ac0cb4fc3896e3e927e0cf4d02a93bce77983e89f7f04542834fbd8fa60f9a7ddc8550fd93ee67a7814c9f6f1db442a87d707c93ed62868f129f4f3e9c0aa4fb3826a022c0b24e5b8d02396a7bec5730e223df27d8c707109e21be438857310de1ca23d7c84d0f5d3ebe77c87069f5b1c442b983bd0dea1ca2795cf2b0a1e14341c74fab8a6a1c441df8f2a9f531bbc3834e5b8af6037c72d4f7b8aea3dea7d3c51b0e0d3e9621284449f471a84429884190aa21027aac5751ea93e8609581509f3f07cc6494f9d80d60552722c575078239127cdc1630ff7059409c83688fbb39ec3b747618fba1d820abc8710ff505360ab850f02993e667a687d69f2f183c29c806f084a12ec2224843908a210a7caccdf07be33527c9c7d307d139666b282191cb13e4638786ed1f193bde2ba8ef69f071c14431cf8310c53bd61d8812b07ca3bd47824f8f9e0e1f527c6c3bf071f15cc1c74f858a7a3e12789c5731e253e2e2bd81410306069a7c4c0bf01dd3e1e23985669edf15bc2b5870d1edd3e160a88eeb0e093e0e4328850867b0a5419dc33b0a5a0cf27aecf5d0e010e3e1c781969f03048c09c854302cd) (ReplayFast.packedGroup 6 0x19b42568475206a21cc3fa8f07104a120a482c58d0e622ca459289890dea1c348848e7909c21c9c5848b13163621dc3ff8ede904b032c38e471988ea19c424490810e4d108637790cc80d30d94590842100d227a44838903229a0e9418ecaeb10a62c8a044cfbf02a101a621082df06ca27a41af8adb025a2c84377834501124524034813b0e3101a61a28b2106ca27a41af8adb05be108409686ef0e320d14590836513d20d7c56d82df08422ec404491492146331c48389031ca2060c09f81a301ae00940138069071a414476d850680d3037c58b8adb120a24040f882b10552334463485f316460c743398ca9061e3b6c3698cd30dca202c412878f0f16075c0e08069189e08cc5d751498842331c1af8adb15d60ef45914089976210841af8adb120e240c044914915d60eec8a6ca292297446c89a8f619c9205dc0d18127027e3d828a4c0e31fd605f40939051228f095c13080bca27b1ba42f28504a14704b437785251ca21c668518a2881130d944f4835f15b62c841a2808915d604b4377853d1fd604540a88f850ed21c6489e408997621084590835f15b61bbc1b289e90a7a1c3c0448b0500da40543b4913d9e461ca45914089920e240c1a28541218e3c3c514911b20d20222787c6ef0a7a41840ba87791e66208408a8f0e976344f41a2835f15b62c84377836513d204b416f84211206241c4c28bb114520fec851d0a31645451612b8292a1470f047fc90a3063e325c6638aeb05fa0e3412b8aa704ea09e462890e119b544f6591898508420d7c56d89071206337c1e08a29176344f4062442186be2b6c59086ef079e0f1c5148b231ff22baa044c471183206942108089224a2ec411d80e5192d450e23e8024a28312a4253852b0ac6069a89fc6bf1e2944f68828525227700f40208504818b446c0625051872641441c651399cd23c52062c0c508e3446c0d281a3027e11c289bc0c7019a009289ace49223605dc292813f0346141405080410049438601f90e0a2671c3c39051318caa44be1668c9e9e3f05dc35f911b1e3e068a875c4cb1625203626890ea8f9f122424584770f9e106a327c5370b0513ee261856b0a6e15bc2bf8151005210d421d88050aa213ec241864f101a1d1408c4fdd820e02d47ee512d8c2a203c3c5512b8e224312894cc91192a0de463c51278306068a892c5250a5611b23abc7e10ead346613b8d18a24728942588a26a243172471a8ed703ad43de04690f6a23f1bd47b747f98ff20df288ed087083104ee09d8e50a23704ec724511982ee064288bc077222b1d4c41651138962444623a8494a21f095c1c6510d825a04ac50e5005827e401276fc4c508ea109476f510b81a2068a884cf6d09c22c943388b1aa20f0f1c2035105879e03440d2480990121c1a881cb270c162c2a880c6530e1e1c8a87fc0df034543f60bc81909ea705dc0c883fb1ea543ee7f58ad110a62b827f5c17d074a0642799c1311e663faa87cc65b0e4543de31284e908d543d605c81cea1e70ef41e08a1e9b3309a413b82751b3136e613782711b7105160868144a1e3010c877c5e7039d43b60958f331f8943ae036857ea1d315342c1445f9e4a1602227c45f089e14ba2fdc5fb0bf214ba873c687057943963fa8488a1c709bc13a8d8aa18b43142c050e18bc60a440e74f519ea238fa86fc12d02a1437638290db9df2160286cc53d10423d34383851b02a1435e26f858ea1ab153c2a6838ea1a7095c1c950d184ae0e5212fc25f0b7d433e1fd858ca19b04b47c250cb8dde2b827a9c58d07da14940d047a78dea3d4c43a47998f321e9a237c42709b611ba864c08f06c604e430d50c78842049c77650c590de2042846c35f2119430e0058092a1830f148464ff385be3fca85fc0a9004942f606f84aa8f9f167c3ef43c390161f3c1e150bb89be1a0436750b98e1a3cfa85bc625048d3e761ac8f9ca16b3dd440850b380ae3f32415c4150acd1f2e30a882b0f95100e1af82f5080542c637a90af87823dba856c3c7080542ae29084a2a1530e5c390502780da182c81350a783ce0092852c8111d0e3faa851c7bb0f721df4722c8751c8942860ba83bf0e223caa84fc5e31d4942763768704a1370b7c0ee8242a13301ac1ac857ea12f20343f38418a12b0b7c52b505b8182416c24a509384c60e4a848c0c101dd423e0608194a11b0b7c201505582ea4152845c65315453a760358e9ca11310640e190878fd21e2a842c4310a5d3fe60988ff8a107030480850818fd621e283cc8211f761474383844502520d1483c48099012216283fc85920fb3cdc2c1507b8db61ba283cc06702d541de09c816aa0eb109c25150738aaa1222838c08b02c541be0608198a0db10947ab506b834e41a606b80db0049419e21288709ebb01bc3078f5c908b1a044225065826a060435f8120a0c71ffc40b50618776417e0ba8fea9fcb04dc7f2505d8ce2125c24a851920b7155c0ca505980ae090a82bc041205d41561df8fc4a0a7010421150518dbe38da827c7f50915413634084a2a09712447b98726a0933d3481250478e9a21b2822c0a10179405e26d9016a08713942a2858aa083109406090251f761112810c4890aaa1c72220c53b0dc2142420b8447204211020f2c1e50df21812787cf0f0a0d3fe60ba8ff8a07f014c04950358e1a1bb481a503d8256))) (q (q (ReplayFast.packedGroup 6 0xd9402d89ed011201a41af89dd0dde14d47a989bb068a1c340a28811102a3c8c4108fad0e4e1ca438389df0cde0eb416f840f13d640d4349868b13ce375c06f8e5f0cd1103e02d836506be27744f686ef011201a4386814510223c8c39482df068a14d440a88210e0e181c1d687270cde204c783856b0d9219343918397080d051602d8365011201a42b589ed0a6a160a02dc08900d214dc7a9835f068a016c208814515be238450e84fd02ee25e48518587102220547918f4d084204a479c41459ea60514516808900d214dc02d834506be21944aa840f102a20847d4860710261fd420b8a250ad2121451188f3011a3f5c51391231cc912160448069028a3d4c5128569145a14dc02d812d068a0d7c4328955081e20544108fa91e9a204c3fa88111e46409c20b856f09863d0408a8153086a20142a884849e833d4c7f5910d143d103e7a9808900d2289420785691e8223ca207ca250ad2160426184c92246288c2078a2a828b04b402d8411011201a429b834502ee051448784fd131243ac2c388151e9a3ce679c815089fb02d435f84fc9e7304540c883ed226913f606283ed2271051602d8145025a02240348537068a2ec440a8fbe828b05dc29284fd1c920fb40c8405b811201a47a9835f068a016c0a28865945a420450e4145811201a402d834510ca05145ccc525079e3922432c08900d2016c29b835f068a2b7c8518587102220547918f4d084214940948f390a0910867248e51075a2b8480e8ad0828b04b429b85050a060454370815108423d348758f9080b73d4c1af8b990a0a140c093811f0dc2016c4bc898912aa22244458e4d0dde05dc4278f2310ca04fc0a2802490cb39444c58fad12f505162bd80a10146068c38583ad0e52262a02dcb990a061b842828127022a022403485371ea60d941af834505e642d443290b1221228740a28e4d00fa016c42c81071e6e12b451291498ad21602884c1290dc214dc8658705109e21647918f371dd2054c0339109075a067408384ad0b0215342b487291629442686a80c5220b16a42dd86e8a1ab169c2dc86e8a1971bb486548658dc20d141cb83ed074a062c8858864a16b2e6428186e11ea60224034835f068a42d41cb83ed074a3924432ca1f145a409c3878864a16b0d7c7a990b51732140c3708505024e022403485372162393442c8f37220a442451190f7144a28ac866c56909921602858c913121e28b435f913897333d4c2928b991226243c51690b113112e661af8f530a4a42d42a0808900d214dc2b78345219a25544bf8e4902ee39441f683f50322262c4bd81151f5a2e6443a50cd8a4a022403485371ea60d14479910521aa43340be8a1f22122044791910d9f5a28ba884ca2521cb15a47a050d58dde0d141cb83a5143e1c3c43286e1031e14225ccc6ef025a20847a68fa902a610ec21a8b990a394336377812d0a6e15bc0c88115144a15a42618581102620543fa88211e9a3ea40a9843b086a12142a8851ca16b238c4708a1d216225e2479c5410a4a288c47988f5216339240bb86bf07da3c52857c0e51845428e2658ad6a103422c8408a22a11714dc268806d0b0e3d3c80a5081825a15045d88a25102a38fa813ca2d0dde287280cc043008e1412043c087007e09127eac76313dd3efe2b585828ec704c4377853507824354237d0b50b05103e312808d08dd05ce0148fc50336154c0b981710096147408c840f0ec52ec64108f4d17610c860d581af06413d8632a908a9ea702240348f530a6a064c1b2835f068a3d844ee910d15c215ac429858315a220547a68f3f10ad3d8629a86ef1ec242bc4f74f61868a04c429a856b0b06204440a8e871e463d348308f5b10ae3cfc5784f53811201a41b2835f13da2b7c29b90b116513cfe08a8fea9e1f15a458948fd8ef61ffc3bc857511f9241629e860b00da05543ee844691fb0304212851d0aa2124a42bc53d02a1022629f836506be0d142c6873110ae23f44f58b25164e242c484812d0a7a1c347a98a2b1eb6022479f48fd868a0d7c1b2853f0b1a1cc442b88fd165227bc48b89151ea628bc4828feb15e20eec78749058dde19b42568115120a262c73c84e116162c5458e8f6b0ada194c23a90e510a1241629e812d0a7e19b42568151204e10843b58b0b0dc21fd426c8503162a2c7420b856d1fa923f61a2835f06ca14fc2c6873110ae0ffc1fa866d219e1bd447e8913121e24147a98a2d1ff20f047a58aef192e05bc7f59051059a095c5554f538a7e16341fa8f531db7446c7b048fd8cda0d141b2853f0b1a0fd4398835f10ae23f426c84e11f7e3b6c4f28b010a7a409a7dfc6f512fe222c4448f6b109e3c8c7ad914b12a93b6e329856d0e1a19b41a283650a7e16341fa873106be215c47e84d9095a3b6c42887f51e0e1c743708503082e122a76dc6f50a7e3dac47989e311ea393437085030a0e049c21185e12296288c1e08cda91fb14fc47e887510423d347df8edb13cd3efe29f88fd10ea3d34410882513ca3b6e0968bb18a7a2ec472648258ada209273dc555092123f681a8f5b11fa23fc8a58a26811321d43708f4d0111215e4ee8adf15ba2b84376885715b23b6c2b68ad690af14f429f866d095a138426c897915aa01b43058f6b0e92215c08a8e7b0a0a105c2234edb904a2b5a5d8d01902a1209638686530a7e) (ReplayFast.packedGroup 6 0x3e8c38350239d0e3c8c8f24f33876a04ac1ab90231c9a213c42d8e870fb63cca8f6c12b06ae0ee4437900310ea21e47a6877d0c0603940cd51eb87723bdc2ac8f129e67066c07283e89e3704b40a88f330ed215647918f1aa3d315b41cf83eb0faa1fd4783872320e7153483951e7823e049c012486f8dda0ee41f48f7b0fa6156443751e58772478e80d85591f8947861d98ef30f8d477e29e83570e0d1f3629e87cca3bb32e465b837718f9476e380886390c61c72886c475084a44328ecc4df0d0212a62c58521095136266968db91b11475e37786ed1669475616c81dd1cd6096415c464385720afc0ef81e11cd2190a8e9c17d074e434a873c5b1036a16dc87351d184ca168c0e751cf9dca175c2af51cd9e72150c7fd91b49fcb14947f251c9819a079c8e451cb8266044a838c1eb03dd1fee2a4808b0ff641c2805c2e909c6402a8e4c42b00c9471e1dc83b3143d47162a191b6a387014c8e0c0350129377e2a4816502ce023c1b44da19b42377c1bc8e089353133426484b3135146fe2c6858b09ca1cd2381c7030a1a1c228dec68120e946ee37686710e5a46e67b991109cc703647314081826e02040b251b79e7246d42f2913b084546d60918506a3431a04738510d8dda1c44338904aa1ef151426c858a931f400c4c7408785d2077404350f589c2162c2908525094a158c0cf410d827e043401240878c4a023487b8245010e17a487a41bd841606f2880c56d22013e7629e8f9ca04714f4811500f8262403a0f5c1b303d528e61db8a38a02b083c8864db984d236e27d4c53d1f511b5e29e901489f313e436b50b38e1a3c8269fc2232165103e2fb8d3e837f00e420741a9835206fa8a1c1351ca13cae29f85048f8f1c441d9901a8ab71c341dc8f2a8a270df43e387c50efa21cc8d044a78952129c217914283033a1c2ba870f1e0a05d4289855a80f704d40b5818100f5466620885b90b4e46628d9c475216146c61cd91009e7b3cf41ee83df1925442e0bb910aa16b05dc85a44678822104c2d785a70a82119a8d7c3a5235b0f1c20051ab8ada40828d4c8731e0e1c7238cc4b30e31469e29f8502a34b105420984e101aa1292233c46708d2023431451a3882216e42d3854323331ba42814e4f8e2e159a70ece1b1b8e1a3c70e49418b4e16e42da85af1c9d24b6376912a905f24b44a04485890a46644178d0d04122f52892d1250c3546860ba919f877e467639481978a36065a2bfc06b0afd466e6d98d9304ee360a6d9c26904e236ca837c3cb080d24ce1df906e925724cc25884c3125524ce49984b712513ce62a18f38a33312145f48d2b03ee35927d2c2311d4520ee052883a8fdb0d5c42b447d89723e943f686a08193032423e84a4a00313348004ed189b63b428cbc66f0c0e1b22392c1dd07a20d0238fc71f0a9a1c928cacf251f59464e2a685591ea92a0e1e3878c94db2a0c50283c114d919f633f867d0b7d46460ee833ea31f15e42bb84f0904706dc0da8394835706ac411518d9dae0702773cee7060542ce07f90b2849f18e4127518b82ea3f128c4c5dd046e00e40e5517b845645ea333c0770ea61e222afc5ab0ccd15762af855d21a545c612d825903d645c40f751878bfe07ba8c2c6b31dc9460e2318094a3033af43d841eb8b5e07ac012517f8bfa07ba8b9c05700a60af2853c259214d45b62bd917322fe28e4523d16d148d45fe8b9857b14662cd4595c3bf165545f6770879b0f0a206a8bdc5fd1f8f015c0f747cd82563f1a3d4c6330cb91e662478e5685af1e6416b42d58f9a1ea416a4ff98dea3fe28bcc69305a945de76b9162a2eb15ac85051738af645cc518c3b9076e0ecc51851738af645cc59983b1146d45ce2bd83af076a290a868c55f0aba15ec86883d8a2e300642df516f877e2a0a51cc3c1077a28e28afc04d22bd45b61dd8b46a2d7027c12841d9809a0762896c5790af6028489651698c7209428a8c09d22a144b607b9150837b172434985ed225a06f28b3c69322cb17b430a5163809e457a8b0c2f10e6529e61dc8a78a2bf17cc0eb515d8d12409a8adc0a101c145662c285870a96142c249515783ae455630a9153901e1e528a8c05301c1453e76e8250a29b151c2c6510d841608445ef5109805638d2875c4590ecd436e03b87e90ea942d61e7910aa163109425b8492a123037c7c5508185ca1002813c63b0cc500de02a8159006d3f5e25a9090892314cc2c3412590ee21e43ff8f370922142c2c040858a86021409281649f23048c2a185050a0e179405a80af0846022c7f281649ea700ec2ed845d08453d0667d8ca10d3233d279cc1230a0937de6fb8d3b1a1a08045e54df79bee07d41068bd49bef2fcc0fb8d709b6b210c40b4dab85f2101a6cfc4330c4d2f3e533860b14bd1216242820b03fe085c5df4485890a08440fc8bce890b12145e14037806e025a6c6cc4b18ca07e46574d81821e0c4a69fc6a31dc924b64a1860b125934ce6998d811a9609e469f4d8184ea09dc6fb4d339a4e36fc13d8db49a430de46cf4d138ec22072479c05b06d9219686d870689fb09c46204485840a3412210c5350c1a3ebc2c1440f845e3a4a0a2c145081e36ac1348d32881f09b41388d20828b36346c082771a2502262f181c880d314fc2c6405b80b60d9403483f51ea626ec450889f229501a61b2805b13de)) (q (ReplayFast.packedGroup 6 0x171436b83510dde1edc19085350ade1b8c4ac8609086a13ec27b880492b33fac5724851a3fe205441092251c990d6e0358958819315a4726884f10a23c8c78380c91f5a2632064ca43166e286a043c0c91376032442080870a6a15a450e8feb06b6288c261858110263c1c4c7c0b90f97287c59b8a0c86b714d42b48a2312aa0b5450f8e3f00da1c3c3b68811102a280c79188211f763d3417a835f088228bc3768f6f0e4e1c041d6866f0c0e07747f982c1048600e481f40c99082021c064835a8f93179c90547bfa0b209221adc5350ad2278c261858110263c1c1ad8feb0743277c59b80b913a10d6e29a856913c6130c2c088130fea25344f7884d13be0e94173835b0dc2142420b876720a6010424585e1228e196c14989d086b71bb429a85690986160440a8fbb1042204c78390211eba1c14778835b07421f243df40c99082021c87d80c905f23fac8ff88131e0e204474385350ad21f2c3b6898f0dda41547b7870d14b60eb41af8401072e0ea4391865b1539263e5788a6b23162cdc1af83ad155a0ea420040c9908243ec04382d5025603243e5898f12f63fc44c5498fa3fe20743b088151e9a204479181571d0e04ac29a8f9d00da419c4c786ed20aa3dbc386872714b60eb433782f50cb3077432c498f82562bc41738a6b163a05d48c58195075a02fc0ee8b308f9704ac5728ff116150b5626184cb12fd03261e2837323fe20743b088151e9a3eec4088f2302ae3a1c40985690f961db406486ed0e1a1c9c33782d512ba0b9c0ee835f05761c9489d914685ab3c1c036844101ea3bc481082d507410326095898b14d601b4833844101de2c7481080bf01922ab23e5d1ff102a3d34095897f16163e743e58a5f0dc20d7c39285068cb33e2416044e995a23fc457040c98d02397a043c98f1376263c50e90c70a823a647768411083e196427486e10ad21ba40648535145e448c3768581102a2084382808706b2280a32cce991dda107c20b84331cca1b844aa8a2f0cb2287a4c7c98f1e763fac854c569227d032637b85bb0191206673588189e7713a417c84331d323fac37085350f962bc48ff88131e0e15a40ba870f21523cea4c7c569131e431c74c8eed0822107c73290c1227f27bc85089dea18347fc40a8f4d10263c1c4088e870dc210cc2b486e90b761bdc86087cba3fe204c78388111d0e15a43e550c182562bc44c5817523162cdc7ce8195075a2ab453580bf06be07748ea83409ccb0e940be83c52415390e05f8a0f89b646823e5d0550e1a43044098f070a6a15a4386871d0cb61f2a4c7c9dd1d323bb420b841f0ad214d42c188130fea20447918e870dd241ec36e8a0f15a20e944c74a0fa0aa2b824c7c17d07220eb44c78fc50aae390a4c6c98d141d196638886ed0a6a15a42658e3f1022204c40a8f230fea3c1c41087270e3a1c1438086330bda19641ac8615104e207c7328678a183196438e4b378e1e2cda79dc12b23fe204440a8e871e9a3f140ca83ad017e100408383451e75429e0da8292a0cb197c2df4e9b8a463a6a82cd05901254026801870d1e022cda77ec3ad1df93ece1df901c9dfb0b9c2004b418796100259dc2c1214e0afa59bc39d21f11f2e40a882110263c1c4088f230dda1c3477887050e021c9c1d083590bda1f2a598c6810581263632d9008927b196c244491989b646f2420d0c110822bec8a18919131a2c7c3778fe7075a04d47398569164e2cc426584b1130e242c069893d20c92cc629a90c50e222bb24c6d1c51fce15241f6cefd07da483a48dc4cb218924668a183cd1fce0eb459d891912362cc45a085690a6a1bb438890c50986132c59b898d20ca3eca420d0c115f6210458f92210a6a44fc90b921910d544fe0bb8b0713d6242c484908b227e261a911c6ed1681210658f922310824882913c12d1ea121061e691fd022a14d486389eb121624240968f51130e1afc4205223a44648963708e98821b05dc0868e48a44714d41e691fd24421bbc38288591e6e452426590b5130d04360d180a1021948861e68adc8ff743243fd521f8e1a431290ec5411761430657d921d21813e061b08f80a43b2c7c29a921d241f048c907521da42e21ac79b91490996261c90dcf390a8646d48d185e50dd216ec7c852199e6e45242618b06a41f3ce42a191b523463c7402085e5239a1ba404085bb1cd143068608a2a8193109c40c80c91cd543068608b1ea3eb0e3419382baa183483c29a856d0b06204c40a8f071e9a48644f58115242e04ac7d0834524221ccc86091f4a43327ac0958feb23e9485e1cb83a507522bb42b6870f24261c8a90accc12427196c554521186b2299a907c5350ada160c40a8f4d23fa483c08a8fa113d5483e2b685350b0620447438add20c23fac576520d82563e72810cf070fea15b432d9020a41741ec3748307072148263b38508933b130c4ce52078dc248162a191b49fe70d7c7f952038a7a055438380670c0e091a131c1b504c609840f65201a3261ca28ffc5690c9d47f64f5835115b947ee1af82f31ecd47e67d091f79e9e193a8facaed1fe22c9a392c5230a4a1c928f9c123239a3a340b24f8d86ae278a766c12b1f1928c65188ecd148547c61cd8ef4a3df0ee4386900310e621dc43d8f0710861f6c38e86a10dfe0fa2785c54509b23c2a8f2c4750182065481d84929f47) (ReplayFast.packedGroup 6 0x16a42ec8153017a1814009838d20a20c9c1af8b2701221bb424289cb157704ac7c241538e160f6c0c980870a7e433c03483ff068a1cc48cc866d024e045473c81012272218c4f5812b02a5218e0ef824482a714f42b68b270dda1c1443188590cb63ba455d8a5700e2054a8eac5770312028c2b380bd09c211fa3e0c5a30f8142e61ed8193010e01a439886e1022a42e480691a913d546f60608492a35346a48fe921105d63d9a8d4c12b05b63d9c78dcf1b1f0946863e48ed4a1730f6c0c9808700d21cc489e92130dc246844f58b2721722b728d0c6691ece33048a1c2df227f48444f5513d87b6064c04380690e62403287dc57703123e1e7c38488a1cb1b6c38b85a320f543060298090a16f0efc69950a98c1a2f3a4c7c70d131d40364f58aed10a62c9a7f9ce5f19813f5e37786ed14e13c6e37792229cbf31040a58bb89c7f081c6e74a7583be091a274d00d13d110a621489e88683079c1a0440384fe181204dc4e91cbe15dc29f80690cda141c79585e514ea433c1ff83f5032244ec82990f70892466420186e90b5a16ec2d986d91cd21a1c04d852f00c20b0253ac53f0a0e3cac2f2866d095a01a48cc8feb0aee38fc0c8913b20a61164224845714e92a662b6848b0fde1c7253ac17b017a179420b86e1080615b437485bb0db239a4297814300c229d4329848b0fee21a438e870f0e1a2bc253ad1fd14ea0fdc13f91dd15d929d61238791090a272c53a8853153138fe20183a91c7e194c9094e3f8a7e141c7958397082e1b8433684ad0ada1c7c43587eb0915263e8d49002931b0a34334451f8a3e159a3e5c5df0bc214223e4c5a50b66198a274c4e90a7e141c7958e790bca02d421144e9880602e433483db032603b43298cff08061cca214c35115b5100e1ed81930d12021c12cc73100d1021e420808701da28a412c89bb080628bc08a853506a2489c377831512aa1c340be83a50a6a15a417c88ab115e23cc78a898d08520eb48624403937628bc29a811506a2489c4aa86ef0a6a0be43868569143e22ac457818f077a049c89c8429218909664dd8259145e100c50e83c502fa0e9429a8115115622bc4aa8e3f102a3d34093811f131e13a41ac8a0305ea098a274cf4d10421bb478d4403943a0be438686ed02fa0e9429a8569078a47ec7b38345140622ac4578f15028602e4506865b085216044088813102a3c8c3fa88210e4e1224383866f08ea183c5138403144510a625684c3224613a45114259945e28743e4870d0dda14d42b4811512aa22ac45784cb1c7e43144088813102a0eb47918f0710423d3408f87270f960b9c337898f1e360d6450181dd05760cec12c83110852479a78dc707029a181c033806b1fe6280a4c7c34506be05340358a028f931bb429a870d0ad2049c08f898f115e22ac430886b1e463cdc39391490cde12b489180d5094d100e2bc842f1d92136c83a832b0ac20e42076c08701da1f242014ead896245223e4c1151faa19fe09891ff06a23d3c42b4403810e03b44f4811506a214f459180f587823c6a076c087108203b407a89dd1082021c07680f50cfe100a131c2630c46187c78c426383ba098c3e482428cff05f41d285350ad221044f786ed0cfe0d141af88a1113e270c2c1881510421c1c382860f0dc20c1c4f1486390c61c1233fd0e51081181605280bc89d3033c03f8106880742a407ac403025614d408a91ff102a3d340a78fa106b20d1407a817d074a019c29a88e311c2296417a8ae10dda3dbc1d6898d20a225e4130806d23ce2b540ef90b681eb0b9c29a811523fe20547a680f51f410c1e18386210c3a3c62201c12b09d247fc29a8115025620547a68fa106b20d144088f2308061bb49008ff10e1a0eb4393866f11d2239c52d82e703ba049c08f833b05760b0418880a90dee3ab40124403825614d408a91ff102a3d340a780671f420d644098f0710223a1c2b48af1122a245c5358127023e05d48c58b3705ea06541d68aad017e0ea459d8ff30d52100a076c0ed13d110a637b8eac81db21040768086860f1504281841f1e321be421481e90cfe1812131c72503ba140c19d8243060e17a4131867d057503b618e90c116462b6c173898501da03d61a28f6681db1c3437682e7078e0e94095853d022a05443b4876f024e047c791875d0e4e19bc0768aa704ae0e3415d83271ecd03b6481890721ca0d7c532806b058e3f5c07680f5162e02fc25684a6a1cb0b9c7b350c182562b6c1d283c721020d146d582f90a7a045459186ed0e1a430405789071206479a860c0cd03ce0b0433786ad0e4e041c43a80671e9a054a82cc1e70581411e2f38eb8a01b0d6453250099dd23e82043c0871452021c72fcfeb1cbd391674c92088ef31de47224f5d9b36362c13a8d1e9e771de47a68f9c9de310bc2554e658846142272fc31d13d12cc612b82be931b0be4200495989c61a0480648518af2109c76446098ada2bac5918aa7077e402227dd04702a913de12b82ba886b44f428343218dda3f22064c0dd0049021e04383211376032421a8535144613dc87244358192288c8458954819310d405c8e991fd61b8406444f7817215a44098f071fd61f2a21ac12d06a2255471f921d10290c8604383210a6a15a42c188111e463d6c4f74321826247fc4088813102a3a1c3fa88211e9a41847d48e4d10a2)))) (q (q (q (ReplayFast.packedGroup 6 0x476c43585170fe21112381c9050e063bae20b86e1234d1c0e29e806d0c1605547758702a3ab09a46a451c182562b8c7f88afea35f0e7457151a980d2451633684eb0e69450e377834b0e0944fe05f82b89c9b15b459b47b986ae20847a687b91f5239343f68603063e0c8c36a810b227d2cfe1dc83b5167d44fe1818e9f03553d262b6839f0cb60f9477b87d50ab23d22480c9e9010e2be44808b2302e70d5c095853d0aea1bb41dc870d0e5244f443a88790ed21df4301817302a144f67438f2323c5439e0ee82e1057142a63f3841a8c13021c3044ecb8b423b2a776c5411dda3a6420f91990f821ba483d85bb0db2431c854817b1cd239ac21550a9a18e15042b380a31033206423f460995f227a4575835723e1021e0438609229a42a409190e6a1f718040f74ee98b423ba2873c5470b16058c87384591e71439e2a38167026e058c1b2858b02024702867c1b321cd393e2dc85b5082a393a85bc5a70b5e189a857c5fb0c4d2d061b08b40a15b12ac35684a4a1530fec9074609810e048c7f5920f075218221b2c1231e720d940b1808f00764732827c60d1f0d40260358bbc9feb01b45de4f878dda1c441df8fb09e37168c2d586289c77010c75c4b498e0a213c7438f2320623f12543c4630c5d29d62d185a50e2d0c460878310918b43c43b391a691871b6437485a10df5219e29f85071ff63caa3fbc4591d1a108a3f5c2e5235d10ae2158ec88f9f09d46ab44f980fa078c120448b875219a2243c4870a96122a24ec09300a60b020c5c2e501371ccc20540878316026c043849c85d729d42f085670e2a198a043c1270cda1b848d38643010e194c17587cf19e6183427490f709f11f3e2bb86891f0d13e6535882514c513a634490a885d7049c33686e1234e190c29f9199023e021c329868900b60bac27484f88c87115c7fa44f9810e1a24093811f0cda14fc8cc805b05d642ba274c6ff19e512764f4853d0136021c34481150e662c8c376831d093a2994274860d0e0e402442c449d874a016c16f90ac8317026c04386531e3614fc034818b219e0ffc1fa84f90c8633f41b6866d0a7e466408f81270f82411c24e87cf0172451c14947cf868a12b4329856d23aa1c2c38e886b10ce1fac41084890e0611d4305860d0f9e181405e838d01420c9c15c47cf9cf21384543449da08e1f042bb90e5209e02cc14981b5031200940f3856708fe127424d82c08c87016c0c544f98aee42da0c5c0870ca644fc67e866d010e194c2b6818b075a263c1e384ad0ada439487d87f710d244f20c5d13f024e15dc33684ad1692190c0c580870802450c16d817d058a049c82387c10cda12b4329856d23aa181405e870b20f60e34828801301421c7454c85c105fa0244660886110d621a42068e3b0fd6210c244869f0d4211d433785ed0c16183437e82c309f20cdc19c87cf1cee230c21388c4a2870b6c827513f8aee021c85bc6892342469c7c3c5e114ea198c31e8e2b8312159a0c5c0870ca61a241cb83a50752062c38f866910d61fac71590e519f938ae329856d1f0d29d62f0863f0cc5190e321853f233219b408f8127010e194c3448e2b234e33f4175c6690bc20bac0598663084616dc22b845914ea0092715c0870ca61a242b691a11c560eb44c790b7079627bc1a88ae0a27b1c743878af0a16f021c857c6531981413e87287c123a938ae16f84008c872d2403480870ca61a241d283a907fa0fc43348cfd0d12062c29f91990aee049c3e090e521e2159c7458e2b21ee190a715ce530f7d2d26336818f1692040c8d64b49810e194c0938e790cda1384344900d209e18bc2b690af216e38ac412898f077e182c5a450b986b22742827c0870d12049c8068e790cda194c2b682f3209e10041d6898f216e1f0405c90f10202475412485d920f542de8d384230bb6440c71550af8f82439405c91d4a09f0bcc0348127010e194c34483a50752062c1f8866919fa1a2433684e10a7e46642bb87c121ca159c745864388fe007405586429e37026c04386531e361a2468191a119fd403605c86689e37026c04386890e653ba62d5866290c72ef43e6d0af19491dc639882f10815054e38d8e2c810f054c1ed8193010e049c08f853f00d219b48d391990e623ba41ff8771016602e44f58345025623cc4848b2700b6261c53380250dda1e440358fc90f9a2c1c30381e708b212123b8c3db0326021c034873113d60f6c0c980870cda054c8d3853f1dd2433c034873107fe0fd478d817d108e049c2bb87710c0a02f41c6905100260c9c194832b06be14bc04884490c5e121453347718a7a0f6c0c980870cda054c8d3853f1dd2433c034873107fe211c20b84ad2332049c2b68e7909c2040421185a90bb644e44318a67160e2c6403887709e3719a4593805b15522bb474890b69dd30f6c0c9808702a6469c20b866d095a01a439881151dd2403478d91fd1ece0bac89f4f1b93d60ea4806856d025646a465b88570e36413c3b54ee987b6064c04380690e623ba48fe900d22863d9a774c3db0326021c03487310cd248524e5c2db1681054e1ed8193010e045429f80690e62468485c90cf07fe0fd489e817d02a627ac1a286e11396482c2f39144939704ac78d415387b6064c043853f2172433c89e817d0f8201a41fa83ff068a1cc433681270dc2045487891d520f6) (ReplayFast.packedGroup 6 0x432401d48f78e4a21ec3ed898f124e0e5c573817d1e3905ce27d88f702e627925aec4fb16292cfe1e8836a8f771eec5b1860f151d1eee306860b15091dd61a58774863f1bbc098831f0f763cdc3be8b3e909f450c42788591d0e3cdc59fce4b1677153c2c14b2b8ad62b3629a90dc9593143c81b475d8eba3bda27dc4fb0ada2a64564817507620e6c3878087109a217477d89270dc20d5c90289ee95932bac57885350dda0ee47b74abb9d7a094227dc56d09f6021c29a85831022204c79187f51e0e1c944c5817d09961f2c55683a703223c7408a8abb13dd1f2e32d90730edd13ee2b687cb010e14d42c188111e461c9457080b906960ed409884fa8f970f6c8d48737172e15b404385350b06204440988151e463c1c7a68725122e245405c80b51f222ab44f7839f0cb60d5c7d08cff0e3e04543e586e11dda399255dc35702563d4254cc57d010d1d763eb850f0eb9032e30585391042032c28b8f6a931f1bb41dc870d1e2524fe1a5835713b9249e1d88f7e92030d54443c2cf07d105a609191bf0a8e048c79c858b0a0e17943fb8411218e151c0b281370aee05a2404cb9b101113661d883b515a105a683d86e90b7639a471e8fe480773ce48e681230076058a043c08709b205a48a6873509b205a4438c5470b1613948db482387822caa3bcc39b12f5164623a85908ebf0e9c0c8416982d2471426c457587a2077417182c082d313642a4857516461f740b48b3f0ef22b6c2b6898f0e1a1d7c329900f162e390c58f416989b215240b485758dc246d20b4c7790fba13640918169104615d242bc6f91fbd208e2878b23024605a453282cf06aa21ba40cc2810c0915d65918a650dda0ee416783550ae91fc679c84111f2105a609c808f06c605a23eec08715f11de626c921b13091dbe2b6839f21f1136604384d912011dae0ee82448e070a4c32684888aeb39f438244d989b21c0c131857513ce27bc3afc0c108ea0ee4392887710f21ffc3be85910a32066a325c64b08fd15d687b85748e4b0ee480145758e061364131872513c6098c4f389ef0aea0ee47b990028ebb208481b472584c6278c26c87030ada098c263872505a6194c8f789ee8e4b098c4f5870989be19b2381c263235225322c8c4b5092515d626384752105136613189e0888f14fc28344438a8a109c26c846884c71d7c13183570256110c2ba82d310de0d5c26687031615110e13187f1088e16442ba91ed088647b48df81270e1247b47998ae08b231fc41318447025615d48df8115024e1fb43b4902308861644384c6e1234e2c9c3b3842304ae0b742f082928b2304ac8df811506ae3e1428b87ed0ede1d743b587692046055c74385910ae9110e221839f155916468df8127023e14fc8cc80690cda1cd425684df0d5a1b1481e9021127e2d9456483d100da3e2459d4575a352262c4438172888f098c1ab87f102560e5c1d39111088e110e0958357222214fc2ba8b0b0886131c2c88acc8aeb0d5c3708507022a1fb47a687d707d60b2c55644438a7e0d5c09591110a7a2c2c263844300da180c3b4876b1e9a1d3474381571e0e1f5c42d906707d61c24165860714ae2b242ba864d0e3d164632d82cb23d113ee7a48aac888f46a44c5430786a22b4a131c263088e39e4344854502561cd42c8897d095a136457b8aff01823972131c44709f61fc4183834506b20d44863817d14ba23c44768afb15a61c9408f83d105c6098a183c44709f61fc409583070fba045442b8f4d15fe1de456947dda18e39e40be8f2b1d32107c83d86e90dba451c1ca43078a8a46640be87dd0dc223b41838afa8fbb206473c812b0e4a045442b897d0ed2055c7438abb0a2e1bb443889270fba2d7a40cc4ad0b1e1cd42a2919902fa206437088ed060d2066256858f0e6a39e4392811512fa12d455d86ed124e1f763ee8b5c8e4b15148cc90c702fa15dc7958e99083e1f0483d86e91046028c2b386d91031111e095872515e62bfc2b68653098a1c3429f91a9088e25f2392c4fb0fe204ac29e91c1068a0d641a88a5d11e223b457d8af315fe2b4c376870d235225f426382e307a207743928a99153e095c15d866f0d022bdc23a842520951c961e881dd06760c14171872502fa1b84283812704c52a6632d806d098e408454c876b082e053c08a8f2aa38304ac29e8afb15e62bfc376870d0a7e46a44be84c700da3f240aa8a5d0ed23d343a682e31d0e055c791913d0ef2216c8338727075a2b4c3828af70cde077437084df0582141c5da80dd024e024a8dfc53f2276219a27dc4fb0d1244fe39a806889f713ec3afc545237d13ee3f883a7153e0e5c8d484fb068a0d641a88a5d12fa2bec5798aff15a615b432d870d098e01b4391886b07a20b8c0ee875f067603bc1c2913e89f71fc41cb83a7153e46a4095853d12fa2bfc579856d0cb61c3403684fb0e45444637691ea9cbb19c488888010ffe1dfc43b81950ab240a221fc23b06e1032e4108fbb0e12032c21f4b498f721f5c1f4490586ae14f437683b91691239606a91d8900f02cc73547f1a3820d5c8f888e502e62bc23eed0c70a7e466421386811cc6397473580dd1cee479c37b8f2b1d32107c374457585c6137c34086ca8a2315d423a80c1096a47940ca8511100e1dda223c53d00da182c3f886e10a06141c20b8115088e1f740a747f18e3a)) (q (ReplayFast.packedGroup 6 0x1f0c75c44e989d22f3c3078b06a3bb47746e986911b99477634a86931c3d0b5616a91dd1301478e05f8681057d477626584d11601476e2e381ab08321f843c751d98baa47263c181c0888b01bc2638bb4829314ec28c8149088919263248264971b2e342b351c38af605dc4154f25a3823c943e351c18a6a161a7e2c1571e4612520b6c3b90e1a1cac0b68fc4a37b14f41ab870487db0fb47f351b782ee41140cf51b5807207328d8cc49189a085462b51a982ee068a87ad0f50416081c65f50f5993a083c64950858c02421259fc3c7167d40ce00c8017002a002406e913709d93e261ed893f1c8d3dce16d83a3080123ce2b484cb0b091ee61ed809a8e5f23cc1b5449787923b6c7f54495892e125428b90328aaf034c87a44998bae18b20cdc8111e461f1c40a86ed025a0edc3dc4195897e3e2440891a9032906660cd81990a32146c2ab855909323dcc3975079801a002418785ad03dd412e6628c9307fa32da7bcc3b71ef242ca7bfc3af1efd1546825855120f144461dc8f231d0e44427c4c1571d0e3e220cac5850b0e152c0ca4ff78ad61612518c3b90a1712fc7fb88110a15136626c8a30a35703dc8e140818a92020283cc53920f145c60d9917097630d445d8455b8ad6156a47ec4bb11f944e605a9138a33f15b48d850ed806a024a81dc1751e463a1c388919e8a17030425f90ed0b0e153c2a5850b033240ec8de41958a1e06528d4c54f0b0906560608195092943667ba90d8a22306640cd85590a2943e62688490a1db12fc2c28ff71021065e7438f230e561cb42ac8196a1bb0ee43e987d910be3c8c79b90e90a2943664088584848f07841234f4f9e9e053a864c70d0e4542364b4806d15110d1e1a383e8a1073cdc7df434d80d60d323becf370efa193c2a78fc4a0ff14dc3ae507d93da11bc56f434d869a05527fbc1571d0e03040cd81990a323fda839c12b033541b629b8fbe88df15ac29b846ea0cf045474c4307860e27827d0c3d11f423c621c7d193025614d4376913d071d1876310861c903300fc40c505b8a4a0d0a30ec61d0b7d40f61a583b507d140de1ab837ca0470b2c078502189aa161a3f6c12b0fd93fce387856b1f7e3f9673387229fbf1d943f24fd187ba36f24c7c399131d3ec6165839f07d53d7e8cc854111e903be268806d01dd390e268806d1fa10df629a860b1c86133c40a837d1ebd0366704871b1c45032606c80c89f4307a41604f918fc220a27c4c0c11f1110861ac84209f13416c28c84969f0b0f2c8464f559cda159a7a4c42709113cce18281129e5f10b42974f158246058a77bc379190d3bb60ee82409dd727841ac8a5c9cfb09c463f4e6598be07cc63b4e5d8056173c0e04e4b9c7a33124f8c34b06ae27c22cfc59f07c9390e26785869c7b32941f18cd4997b43b47d0854f23ed2e6e3e8879494f30ec453c4b658a0a3fec2834b5f8d72041a5aec08715192cde3378b3187a22cc255dd07d0fb12a6637688590e0e153483f48598dda3ec2427c0431d250d561aa83571385167e29a87d30fb23c8c79b859e9093021c58748458d2a32f2419c1fd22bd20061ee83e119291f767438f048e3f479c74c467f9e7a331a31ac07f02864722304c1b7036a0e3227cc043208d122606a8844813700ec57a8a9901350e8615f82f780ba07ba177c5e10bbe140a0f1c73719890656400877f0329062e0438af481db084462f40cf83c6216204dd21b0076026c3ee8b0e8137026c01d818b05de05f41d2856b0a6a064c450889f13ca03b432984c90b0220444098f230fea3c54244907308e611d44f380cf085e12ac337902913dd0bbe0c5803b13c1078e79b81728317026c0f183a50a6a00ec1778feb022a1d741a2818a85df15ac32788111e4614d40c9868905f203b458a8f5b15ae3d9c1a28f3f0eb9078e04d803b03c61cec57d80b90cd23d8467f41e380762bd401d88f111da15ac32788151e9a204c095853502fa02d405c8a9f0cb60bbc08a811f0cfe1d740a78ad3068a0d640338a5d05ee20cc27c81e3039e188c12342ef9e0e1fd42b58191072e1c7c391922520e6130c579409b85de026c4f242ef85de026c58742ef813615ac32788111d0e2b9c82a8b148137212430485350ada00ec0c980ed099216044098f07074214d42b684c90b02204c78387f50ca61a2431a834506b2213c04d856d05de0bcc52b8b3714b5026e0c7809a909f0d1405c91ab0cd21b8437f8ff30a123d4c67946358a6a15b4264858110263c1c3fa88150ca61d7408a80b90c6a46ac3708e9915ca3934550484980762784304803b23fe204c7838ae31c9a02e454f47758ad63d523aec56b23f1167e874901a8647167c424431f817e066a0b8c75d07c904be09785351f7e20743ed8815104220443db8e870dde0d2c1da8131063e213c72583230e0e0fa40cd86e302e2013c2f781ff06063a7c0eb412f8eea04ba3e1c5a7004904be29a8fbf103a1f6c4098f0710221f0c743856b02ea0ec41cd812e8c6b133c7af437d822a4362097c70f1e5e0604782837f03320f9c1be87230dc618d4097809f060209b455d45978606165c0e1493382ea24ca59dc39f131f0b2c1f349278baa070a241c4831dd61c7247bc4af20d913ee29a83b90dda04ac8119193071f204459d838e82e714d47df403b96ba13ec0b988f7068a0d541a58a6115ae) (ReplayFast.packedGroup 6 0x3b5e0688e7290df04ac1ab886e8c8b191423f4ebd8e6a4532759c1750ee920de69b8d6d03e636b219dc1b703660cea001c5f30c72000a2ccceb51d423a242cc88369c63183c37688648c37175c331408f811e186a2c1cfb90b0538461cd8a1e9b73021c5154d9b826a39ca6c2c62f047608f40b14d2595fa2bd44cac08714411d7e0be875e92af255c04389949a2f15b449e4cef8b6e11fa03ac7e90eaa01d266ec03b131104de09b8e748863114402c843098cb3ce47468459239931760d981b50579310e1cd8aee988331046cc8db91b0931066928d4504da345a0a9c1531c6130fe10682011a1130ee01990888cf719ec83a4c358052171421d841b1f22185a0ecc02b03b23b5c71a4287850e06fa41fc67109821c34800883f1843055c7918f570a2e1c9a19ec3ff0679306629b8f6e98130d847b34b93899216125c8d08310d51626398858896ff0f3c200485d8a66130c72688579cce4522289c71102ea0efc28948358a6a404a373cabb07cd0c8e19186e690371c3433f48018ad614dc55d8f7e8ff7151c2c547978a6a401c3e347578fa6437442e8f230a1a40c23a3c1411c911ba61eb91f08dab0f3c7f34151825a0d440a8467f86923d122e0c6ed06ae3c4a2cece111a9209c46cd45938772065c7de455f9d1a2d9226bc40d212d11a633f8f3d100232da225c3c704c9070e2ca859d1dce070a20ec63722d50a2e2408439083106be90784690dd21f8c0d7828b083a112c26b917f06d21cbc17380810c5d135e14f83271896304c14a82a118f632cc138917c889710741458c65242a1f8c6228b830c5e10cc2af84d718d6176c22586290652044441a455f84ce09ec63483f906d20dc43fd82fa89af173c01787971035107614587e3083a31c435b828d239d0a3e20d828f0dcd107614f85fd0b2631646588b91183e00bc193833122f645fc20e8ee317720a54150804919d6338c6448cfb0872039c2ea809f091e030c3ab841a85171f8c6168c35185e0c9c145855e835f483c23486e90fc606bc6168c2f09ae157e2c98c4086071a3418144d785160cb461d85cf16fe17f41988295054230c462182711d661e843a38b7f083a3b8c61f8c3d09021ea2145c29f18122dfc2fe833122f645fc5d08295054201246188c43083a09c461f80e7091e437a0d7d20f08d21ba43f1828b0bfa157c0d785d90c5218b426b917f05ce02041b744d78bfa176431486c1053e0cb414a8c8f10ae317a181c48f09ad06be2af829f0bfa042c0d7830318ba30845c983311dc600bc2e78ce5081a107467784810b822eec025843908321f7c003809f052a32322e0d17b065a0a542e0441d8d86113c31743038abe1b5414f85fd02160a7414a830310ae2e141988ee31906306418a91f70f661eac3f38781083a196c40d4c19970a17f40308c8f07fe1b0439d854706dd0cc6292833100c1215e905863704e21e047508eb304a2027c60c43039816314462386370605170662e8cdd191a482c76e8eb28abf17042af4785a30a331c1ba837b18fd165e3cd87850f5e165a2e0c29f021617642eb8cfd183e1b5414e82950542336c6448cfb0c720c0e04f837b04aa3af4181455f8bfa164c31486c119fd0a2e90786e90b8231a442b8c710516175c35b855f2421215e374920f08d2170463483f90fc6311417e836906e2051c09c834310ae482c8544857805e1e1c3b291ec8b831f8c622802f242a18bc21988570b82176c2eb8c6b18e21e5c13d881a90af2e0c9008c7707fe1b041b8862f0c5204e42a48856a403484c1b45079a0f23ae28c2c37506f23202854c29718c120d62d6830e8dd3483c37487e38bba20d2030c06303de018429746e9986631240178c630bfa2e1c234920f0fc60c5419883271dc6324464c810b0baa42a465185d90c5a10cc2278c9b230a327c24084190fbe1eac18086d30dd146168c28ca4a1531754085802f23ee1ecc3d587e70f02107420d81c30866196c31685d7193d1f8e2fe8b8700c607bc1b680610a8614ba234d20f0a4614b42348333240205941b64797a1521e22234d20f185e318c3cb9215174a00a42fc921118e214a4291862f0c5210cc2e085dd0bb63114635846908361f9c3c4881b04ce09ec634810307f20bea3cbd20f0bf2318c9088c71185e067c63587e3054a1aac14d8c0d0c5e18a463084630bba176431b8c6d188a31d42408271083a1e5c8b547e3a41e318c2fc819f18d603fc9088c710b9a31cc90992170c5e18a417d84630bb2099c6368c75090210743f187a8a42f318c90ac6c118ed484e1ff8c76a4231adc7724e8f9d1e070a907c23b0452318a0cfc45d033d45de8bb81c0a41709c440d400b8026002c04a52098026002c04843f3865e08fc1f983688f531a343d45201866645ea8fcc16108ca02628fbc6d5060143fe2e9802f0381437e04f8ee121af030c3ac879e8007075c001825099bf335466f83ef19493dfe1a48f7e9ee30d2486f419f8bb618b20bfc53b1ee105ae39890d681fb0f3c87f407b826a05ac03d80fd02fe067a8f8c14101be06923fbd2051e721794091854302c61fdc33651ef82463faa8f6c10b022d47a600f80110179479600e800f017946ee2f290529c671a4c34c8e32a36312cc8dd4f739dd23b92689c3c71ee5219629a886481e3344c07850f5a1ea46c25e7c01f003a004c89c47c38362))) (q (q (ReplayFast.packedGroup 6 0x141368273009219348008c950c2207c4117823104362ebc6668c690c2717bc21d802d0b9a476c0d5865722a918463268049037e4002218c2671d250a3e01885cd09fa0a3c3f386550b3620b430841178dfe17340168219022e196c20c41178fce20b432a8618800b01241338c47022e31f40028c7f007e09e474a8c78800b045c63e84311906012462381c7046608b45d380051e09045e21881170092311c13383450c263a4c0e48043007217746188ba7224a321c10c814b1385184e0248c471d4e184c63f871b1919184e0f884311906012462382670c263a9c7d28287043632346438ba718c21bfc2f78c351e09184e0248c470862320c2e68117086607c41338c79007e43bc6468ea50bba321c34c86ff0c3220a43f08f0509fb00c420d44318092311c0dcc267108d045e0248c4704ce045c4238c82822f01246238117037210c41168231190e2e9c21d8c7d1d4e323437f8b088863012462381bf84ce3aa20dcc049188e099c01f8e9318f209e463f818f0092311c08b8ba7186200143b38c82800b00a40f882670092311c01f8c7921de32342e581b90fca1f9c3f48765105a1d540df8c7d0296001421d8ebf190d06fe0f8821d046a318464385ef08761a6430a41b98052099c0248c47007e43bc64685cb083610ec39e8c86822f193408b877a8237099c01c8e92822f01246238267037d012632682671cfa09dc2e78271170a31e408b8ba7006a03fc08d83f904720bec1f981b9012a02648d5804900b2015c0ae81610a5e318427e802f03823dfc0fc85ef231a075a0e0c6ab038106e601a8c7901fe099c0dc80bc87e701540ad8090837310cc63c823901fe099c73e83f905f61a245c28013014e02849049017181e056c0ae816106063dfc0dc8c6121f6180415083330a5e10c47ef86c686071aac22981af0a5e07440e0c3f3058506e60fc85ef009e455a08dc1b9202609dc1388c79022e2e9c2e7864d1cfa099c18184fd038203fc01a811a838309c432685cf04ee31e408b8ba70372404c1818787190a13f401780ff19fa200c3d58f7f041e1bfc34b81c10f16203c52f861290070c0c28447ab847a117490280988f0f13f407f878719fa00d413380bd10f6004c7c98459239a024a3c3c4fd01fe00d473e8267023702f45c280a30db6046c7f68c86823700bc10781c10f021eac08d9087075631ec1b983830f620c5c64043038c9a063c73e411b87fa323a08bc2710c9a39f408d81171e09046e13b827118f2193473e83f90372046c81882670f0e08ec84482fb0606040c21c8c84860700ac2e782fb01c603e40818fef181e32140fb828b0902318474b82a110060c0c64550898d82323a7f7c0e301f2040c6078c850096436c14547878c9a09dc1388c791cfa0fe408d87870d12323c39d8f45831e3caa52fc5ef0bda31841508c8a8f0f19347bf811b04e209dc63c85cf037240c421d82110056019c73e818f0f0e088463085ef1e8a18523c3c3f906e23e6c2a48a5e823709c413b8c790b9e193473e82670f0e046c0a3818f09fa052c63e83f9211232342f2843f1efe425c1b58371062a088463085ef009a3fbc3ca880f0c2a10cc82950978bca01045c28697190a040c83d902ea11309dc1388c790c9a39f43c3811b031e13f40a58c7d07f2051c87f87811d6a42241b84a7994f2280a844c23b04423dfc0d58c608f0f063c3c3411b84e2193473e8f050b9e046a843c3870755046e015811b03811e1e108820d03ee321c0d78c7c82371e1c3b2811a822f06e4809811500ce01e60b19086800b01e40028116a10f052c841c65b13c940c67c98c52a02731341388c7c9d4f099c75350078fc2203c20c86570c2940066238c5904e6313a67ecc8d04e233f27efd0430e6d3ee625f8b0c9f27338c1388c8289fb13f46184f91831e111a7bfcc8704e233ca7abc0411d32108a73ecf5704f639f27abcc8904de333a7a2d1d910513cf611c815d06e13c160c78c308e9f1d3c773ceb503552ec667c86ff198921ee0188035017a004c43d90ff03e2002c9048433028e106c7ef811a90f700c43c387890eca1f9c08d841b028e10cc049477b84ce1dfc43d8c8904d609a4667877b18b121ee133827904ee09b46238c7f0ef700fc0c7877a8eff31e464f827104e6312464a818f04ce00fc3bdd0ef1c890d1e16783468eef04b45d841978772065a24ac77f10f61dec3ff80c10ce2125228ac8730eee1c4428a8f049d7b175420d90870351377e1dc81971f2525fe2868154927b0d5c8f04555992e0ff4663454b81a23f8a249d0050a5d110623a893c829b048c36a814d07da04d473980bf1fce0eb42498af715f22bf447688f10aaa152c2208af28a9714d425b854b2162055c3ff881110ee16042a6901a8aab2bfc249c14d07da04d473980bf1fce0eb47b183d501a2377c2498b23163a262c58590f91022055c8d98b148927124c2aa8b0913122b7c577919521f115562aa8b0313063af457445558aaa25fc57284bf1e49155625b854b2162055c3ff881110ee43e43e3897a8a9714d437685550a964312249cb17130a2c1456d8aeb097610947d688770ffe124c23a8b0e9dc704d476b4ebd89a23c92220c1351ce63d8c06b80db0242377a1f6c7fb0a8e04d41f684e523e50fb62a38ebd02460fb20a6c13501be39ca0a4c441022a05340a786ff0291) (ReplayFast.packedGroup 6 0x2ac455b8a5706be3d9a143c57d13b2021c4ed425580d62f7a118c8fd0a3a154c847422f8a763d62111c0c109761094095904902fd088680c90ee843714ec0369040838f212c84241c198de083c62241af835e36bc6b781f31a7106be0d78d2903f6342a0d7c1f5040e358a0d6c2e30d99052e61f8bd2822f31141058c6e814f08246224079825a0d3203ac3cf229501ce1739106809f136c83a40498b5a18b2014c177236e00f40c8400b89963a72003c5d70d461992002c2670c9a0124002826d000e002c0278b81200231248098c53031e30b40d683ab00520e0c82b80ff00f22e8a014c64d0092013c8008267035a0eac1b98005001609b46249013000e314c0c78c2d170218dc03a838720ae038c07f80f902062e8c6058c550096052c014809f014e095462d879b022e1d4403940758092013c326900104ce0014005826d1892404c0038c53031e30b4020863718961f8403a41ad8092013c3269001000a09b41118c4880eb31441bd80748357176c8294117840206ba053c09f091e435c12a40759816027c628831723020952027c00b000e0014136804f0372326465d8267007e43bc672818f187a3e9467086ff050e2ecc0b1814b13d9013e003800504e6099c4238cc88017001c002826d04e601243268267001640046648c95045a3a42005c00b1d4a071c2f48e60801701d42e18c4918a60fe402081ad009e315405e818f014e0284005828f03e2088462285ef03561e54407811708661854344873518bd045e7fd844716ca13d427685210d6212aa005cc5517461164005404f835a01045c08117174608e41f9804f188a015c69f809502c2113409bc52f066643ea027c23907f2186460582fb0d2e013c2f781c103b61e543e88799026e316a0e0c23907f21ef208bc6970b8610f408b8c0b03820a7c622821b054a316a10dc5ed0c2a3b9c41341c1840a1e2a08bc067017e027c02580e7022d06b62e180e301fe03e40818ba31816315404f804b0d2e045e08b8c5b091e395c0d680c2822f2e8c605843d022e06be1508c44826f1abc62f41178bde081430a91531d1101d608b807518ae04dc62941ad8fa21d6a09bcc4907f208ec31b81ad026e0bea0d6cc4907f208ec10d8c5500ce038c07c8c0b013e012c0d686890d56316c24780c30eb61f4433c85f3031e06ba0d6c1ad04760fe40c78d8508b63e6a0d6c3f9087d01d611788471931001e002826d0092099c1188007038206b403a822f1d7e3272117c22d038d01d66248c5707f208ec10d8c55026e0bec07c8c0b00ea051c1b8421b8d86040c17d41ad8382001c118800504da0124133821b1892404c62b8303185a052c0d68c45044a0a7c605807518aa1b0c081822e80eb012c01685cd08720a2c0738074835b00b420b840d185a06b46258509049b176475541ad8402042c0d6804d0632074c3c787ad0e7e093417f4303831e08c210dc231031e086a161c2671d7d07060038231000a09b413381c105862ea47d28bb68587099c8c48287193907060248ba30092001c62b8267000a08c41368c49047a03fc0e0822f84460bea0e0c0070092315c002826d189204de3608c5e822f045c5c08c491746315c1fc8239006a03fc1f991f905f618641178099012a015c0e08136845f0fe479e8302800f08c40c780068017002c08bc1c7045a08cc5d4400b98922e8c08b8239006a002c05e40078436001c21b804918aa00141368c490462105c62f8f2b07fa1b1439d421b882e3a9c284411781fe040c5da4007846200141368049022e001c0e38c48800f045c11881c7046200140248007188a086c14f8c0b013e173431b829d0542314462d868b0bda08bc2408c5523520b0c3ef8ea1103e095433b8c5f07660efc1fe86c514890b0e10d841a851f0fe417d86c518bd08be2e684190d161f7c40f8e5718be123c1fe87350d8a3152111c3fd18bd001e0248007174604261028612800f088c2f78049000a045c303823104ce03fc1178c4d01fe0fe430c8c0b05f600d41f981d11702173431b818f1ce630b40038481017a40bc62a800b0d62118422882c30a5e0cbc1c183d8800f013c04f81d1081a06b426b84190da61f7c75a80071d12076c084810b1b1a0c54187422f806a17bc13382030e7a3a248228c0a84470124118821b80621d9208bc231000a012408b802d00621d9410d826d045e184210dc26d051e2ea208bc00504da012413386170bde086c6248c63007e087410f90ef19262ea408b8ca28437185c2f7804904ce088c363822d0436319c01f90ef022e31d2363c0490c2e17bc2f687868c2f07c4118800504da012413386170d8e1eac624828f18c600fc308821d21de324c65186ff186a063c61947ab8c2e1b1c13387ab0436303401f87e1814203e405e47ab8092185c3638c0b0f170a7c622461783e21cf42e6800504da0124744861710521f8420d4765831e30b230bc1f10b9a099c30b86150d161d946248c63007e08748778c930dfe328a3b2c7650f0f31141508c5a8ecb08b410d8c670dfe00fc8778c748447088c5d2821b1745088e111822f18891cf62e6878f200e1e52363c1f10c2608c4002826d0092099c30886c7051f099c6248039046643bc649818f19460a3c61946c7845e302c30cc03501fe4112308c26717462ea4116803f175a43bc0c78bbb17420a3e37f828e8463)) (q (ReplayFast.packedGroup 6 0x1d9c27c85028fff0d4c53447fd89a213545b147e98fd21334264899a8fd3266426a8b60894315e425085668fcb20847a68fa68fc31bdc769445f8ad614d422f902a8eaf0ee43ab43318a5a0cc219ec3f706791f7e01691da8e7f14d454c453b8a76390a33dc0330e7d054629e8150834315b40d0400b8ad2002a2e8c0331d791076136841c800f18ec003447b88f619ea27ec5d109f91ef636c8fec8f5b46940c04495807212523d5c2891f49192e1488088815b02b4325479598ba3e820f6c33b03d91e2e29b8f508f0f0f448fa47718a6e32f21aac3551dd51d961dc88228ebb0ee459d475b810e28ba09ac3610801021609a808501891d4611a90468e7f175488e81a88e471c8c39f8d2903fe354239fc1f903e6371a391cd7f1ac6082c68546378c6e1c8c72c821504262f52391c63717a2357410b8d708c6f18dc39181fd03fe2fca391c63717be08146d8463783f6080c1008be8888315ec2b3437d896226aa181c5cf2211068625a8440821b3d04086868f0d2633ca086cc9f0d163272021c177008606c42bd81a10a4a04342d38411105641ec28141979a0233c43468cfe8303065c39186370302250447f837d1fd6466408a8541125614d42b58581102220540ab8f231e9a228429a875d02a20d141ac88e3122e3d9c45f82f506050df6357818106fa2502391d1ef0c6d065e0c08941032e1cfc0438920832f1cfc4a08181032e1c8c47f856b0136223c0b984bf10261fd42208920832f25042be81810b6a169c0cb873b0e7e249404d8663124213c47ed473f830200ec4a0472380762a7a0cbc9410a6a15f431b8181032623fc00f80190136038439185871022065c39b8c22832f03040cb888e860723d4181890a8e7b15142c64181830223a43088f43115d1c9e3fe887506051c8e25f84b1112501ce1d280728e3308541078bc28cef14cc47b81570ced1bfe16e8b30824b15a423a812518421c9c408850d0b01065e16e88971eea065c59b888c8da714cc88f463791d206060c0894089730f3c20341818d5e241c0c084b9102205ca25cd03b122d0606457919917321b1c0c044b78a82140a248c8b506fb021c49b4181896e23c40c0890b11fe0df44a18931097a12444098f07233e24ea1bec37d234622821bec357120e0df447a44b78aee0dcc25b81771c9d12de2be8181096e22dc4a28087127112de47888ff096e24c44a3863710ee1ffc76f893a896f23fc25b88b1117612e488688b2896f16d40c085af0d0e42dc25b809b11fe007c00c80e10c1633d460e86710182225a25bc57d010e24a20c0c6af030106b678090c8830323d448388fb11fe14cc756881102ae46cc05f8e870ad211d447881ad096e060448e83af0da6417c45c46d39b362004452418183023f8c45c44b78a663ab44088157236602fc25b8e730c2314948cc44b78a663ab44088f230f8e026c45d41ad920e23ec47f85331d5a204440a8fbb1e4612dc47884110022006427681ad012a1b4c3e386ff1102183c30880711e7221f237fcf9711911b4e44a88c700de2ed20d6c5331d5a20440ab88f70cde204c78385690e1e0e6c391864d0e6e06b2363c54123311b0e275866c8d833cac87891a68d5f14fc8cc46a3998e4614655467790223ab2288c12b0a2118de1d987110ce21caa30cc3b7223d185e11b91b48c2739f480046118a663f0a078c0f10b0117b61d2838c843704ac10d45538cc2419226bc7d10f411256119904688b72e9c5d58379175d10fe1d48770881b14dc88f437ba16a2a7a0bfcf9902fd0d361a8812d0dde0edc8f08b4883b304ac7ba834903b10cbe73f8e8d01210c0e21284b90ce239ec81442ff822a1fb214fc36120ed0a1e2a387310b1907663b4817e81a7034c7394199a0763ef2014c1d90afa00a4562840d05fd00a60ec828700522a7c21f90f71cf2410c17f87fb095a0a7c560897103322afa14fc7fb095a15f40438acb0afa0a7c0cc8ac6805310fc3fd84ad21ee39e48a6857d069a0dec0148a0d065e0c0c24a8933156a021c55b430386062afa197c32f158900a609a8fe707e200a21bdc57d110a220c1bd8f2d12a511361bd8952887f39e44b69043155210fc8f78a9e887f10fc3fd90f705a612b45528eef033220fc50941998772066221fc57d158a3bbc50d840d810e2b3a1c3c4b30ca61c348648671184221821bdc971010e25d21a6c57d20862b2c56088d711b2021c7968a16865f15f446f88dd159e3cb40438a1a860715f446a88d3158e3cb40438a1485ff0fb4506429f92e225bc4bb897512e6021c1d991b112a602fc6cd428783b20a1c1f68a10850f2af42be808715710666338849501820662116c39b1ef9076655089d1053e0a1c73c896d1cf22a8c54f82d30d1219a43298c9f05f607c454f82ff062a07746388303198208ec116823919e631645dc85ef0b920762181c35715550bfe54f836b19820d5c1a48ab0853f410c554428795422a8c143904321ee2aa42b683cd0ca60a7c5678ab1158e1c3437a8718853f2ab4552828f8dda1c34145c6530ada1c62143c2871426410c87b8a19142e28544128a1a850f15141438e79208643dc2c58ac312e22b0455f84ad051e2b12143c28b050d0a3e0609035092a21dc3ff905c851715142be8e792086021c87b858b159e25d45658ac7095a1c340608495107e403c82a82c505a2) (ReplayFast.packedGroup 6 0xa7e338829e889f113c31341e183c223da396c6ed0a7a0d341db87771ee221d43a6872d10b61a4c8ef425f84be0e4a3a5c3e50e9646f249dc06d00de273a092c4b102490e1e2b68386927317cc33c44a791ba129a47fc3db0ffd221606f88fe8f330fe4442467d8d221e62321c4130cf9069e1eb81a68a730104321447b89b611ea0a4c5390291098e0a382628a2b0efc28a421b8976086a49bc357137524ce30088f68a5314a437b902c92630b7427b4823891e208a318c631215d230e42386c08dd71bac8c848678af21be479744af88ea12ba33ec5a70b7219f2191c413082a0c8a412c4cb21b10e8612b83a0895f12bc808480d80d60d4c0aa480189622004889480985de3ac2400d0630b09129625281808c1f194c30747f39d5e19923f7c181226d1f761d983b9148106661dc81988cfb19f420a90bd030117de2fb82bc80f70d2403d418383060f5486943a1874213da2b9c2ed0ae51eee7ca8ca48f5b395418744fd999230e427e8cd28ecf318c64e820517511c9e3f182928df73adc14946d9825a203233bc9e713c619dc4f2469f9e123efa31bc50f0fb9183e264869e8b970d247db8f708ae7198431186d08abf04ac8f54551a37240aa274c7d70a363f0223ec28d19fd108606a8e8b057d0f1628d909887870ecc1cd806086cb05d41df8774869f1b8c1e143339df2450a191c4ab03010bce7ce851b08410a7e25e8fc4838f045411741058dde0d4490140cb81be0afa03dc3b70a6e0f9403d867e80b314dc790834900b204b443a88791e9a3cdc0aa80eb0b0d01ee2a68aba80c31c342e0856b0a6e3c0c7df8f6f1022204c37886f31e463c1c39590c90b9618cc19140599e420d24779404583421fbc3b740379cf214fc082880105ca14fc89d8e7910ce0114082807b0196018401b809700b2230c73b4061819639e40228f6d020a01ec33684e1126218bc29f85770f823b2c39788c30d0e0ccc030848514ce29a414f8a62819739e443380450cda13842bb80cb0f8241ec17940cb8cda040402285df0b4239e44338f6d020a18bc33684e10a7e15dc1a78f67078a0e941a281c714ce29a40658a6a853f19c441287bb139229bc1a88df2808b0a7c29f8e79008a0bbc2d285a11eda0414317807b0cda1384256857706ca1cbc37d833300c218dc5338a610906298a1b2c66d09c23db473c80450b42168c34385a9088e1eb42bb834f078a0e9489c80fb20b10d3e2d18a7505e7028c23f8e2a820b19b40808104853f040433641059cf2016c1798f6d0fe609243b380b90d8101ee1b2853f00d219b47b687ad1cf2021403d87f3126213844008105068a0ffc1b0855f053e2ca458a8b270ca6202214fc7f3126219b4256834f01960a7c58940cb8a7e200433684ad08fa209481a8b01019621d223eca63161a194c499434f94ce2c945158b0715ba183c386853907822162082ce790a7e20047b687f3020a299c17290f4820b39e47b6866d09c224c43f9853f10020ccc2b984ad020a2c4c3dd8b01161a1bb438687270ce210942a841059cf23db433684e112621fcc29f8801066612b4082829f89062c6a082ce791eda19b427089310fe614fc400833309d2209453186531be20d3c56c8653053e354c0828e3e86672ca458e9103162a2c2c5938a6b0ca614e46f88d53040e083423e41c78802121419881c706661b62404c93315162a4c7eb8a71141614e430584250ae204c440449338c1a373c60182091aa51fce29f8e530c620112241c6710e1a15b4329847518421fcc4308482815b02b42b34801a03220048238e44810b16a4882804480f702141fa807a926314fc8d082ef0089125e24b83a507921822495c1b5036e3b0a48ec5b70b523b0248bc0391d75242e0fc8d6a920f00d408348ff87aa1a048a045838a6e160a47ec3551c8d1ffe1aa89ed0ffe2bf22afc54302ba157a36cc6d90df501262d2804891ef19f415d48f191e223dc137827518f123de624826b188d23c66278c7f04d2325246fcf5d11be47546de48dfa1c609ac69848dd88261054251818091b3310446c88dd04d609e468e48dd9a5a09cc68848d99882366413d8d8891af104c20a818109c6413246ac0a504c9234e052844a8cfb1a040c0867c918f0c241a148bb9cca329245ac8c7116911c68348470916b22d469148b9917222ea464c0051911160629a85808443088428148bb9176349a463d19b1a2a09b469e47f98e2205d41df87f920a922ee6df82711b0d22e645c8d4b04d2367245cc26d1a3122d66d98d82916705f41c941c19166070463348b3916632fc0fa8c56916707e41018c4c914b01b45034857871a3b641c947858f0a259c26489628f0b13542658a8e8d471a8c3c2885706ee31ea44bc897041a084c69548979b62082469d4895a14a05ca449c68d0d2a327a446c14107ae41aa022d1a7008a111a442c3fb1949220e44180e901d62e72441cba901ce3042440c4bd19e121f6855858a90af1e1465446a78992215c880465d86be426a318c5db0bb2140a2e7c53f0869069e0a080d1034d165e2e78e8f0cb90dbe18a836e88c7118c31842538d4e409a0e1c1c30b2e094a43dc21522f121de11a81cc90971ae433146158b9207e42f78614907f10cc04c47df88761f7a416c04b01ca01da415c0eb12c106360c78025031a044a411c5f322c6200e5cd86789003))))) (q (q (q (ReplayFast.packedGroup 6 0x28b41dc858b015615dc0be82e900fa391c1b580af197223941c1851f006a02b40c6864522e501f6038805509d61fec2c58e79015615dc472817d006a03dc05780ad00fa0ae48738057012d01f601a85250a4606341c0805700fa0dc419f419980e20154537873482db015439a414f82720d8c0b3407187ce015439a838700e2005c02a80ab072e1a241d5826713da1c343ee80670cfe13a40cc8e4711fe28b457782c5025605d476687f9207614540b6850d0de21bcc3b487c503ba19bc0a7837f0216092c31c8301057a1ed43a187d10f3a19e4128848d22a10e1e0558013208643dc1cb8575157a3d8c1c345758e1a2ae2038c05500e21cd22a3c9f90fa901c62a3801700aa02ac03383a7072e262455582cb13da28b41dc859300e22cec3378e4711fe1f4c55885748a8f02ac1cb801320861c3455f4017802e0f9e3fd854718ca02aa00bc055228a0f9c00b86ed00aa02ac1cb8735208602641d582ed0e1a00ec49b853f1d1a19b47898093207e1ab41d6805705810f9e05580550e6a410c1d3901e802f053400b855703020f9c029ca6f002f0154055801320861cd2009c013003243b2009d0ed0026002400b8053105113a67da83e509d23c4a02ac03707521cc41fd83fd01561fdc2bb853f0cda230c02a8459031e141202ace8d0132024c3df80550c61062e0c58afc8a2305d428840ab956a00dc05545559376021c4f2448b95ae021c50e40ab87520ff41d283f101560d1453a857d091615544cb8a050e8e28cc2204a05a3fa3f9c6dc8b10932f265c7b0818f1cbd26d64c0808712a9265e53884330052265c898894c932f0d1478a455587520e9453a855515962df45a98b731c9a21847918fad244240ec529455594ea122c1d483fd0aaa10cc0148655225e26222aac0ab068a0ff41d48a05136a02ac1a283f1074a0ff41d48a05028e0e5c4cb87470aa928ce2a39076940b2aec4f649b5936a2da4567806d059a2ea22aac98915de2aac2aa8a2c932f26245778aab15be3a041de82cd17c50c1e1838e4692af2ea464e821118911d96502916f14e50f9e05780b50aae03441f388290206433a21ac957132d095612a8a47166902ae53a80ab0e6909563b28a32815715dc1f883a504aa05dc7248e4f027e02ac7c8425594ea0fc41fe83fb04aa3c541d2843508832c9c4f58a2b10a62bb221aca7507e20ff41fd8255074a32e45be8b53077e294a055d1a902ee4414872913523ce02ac22042558a7e1abc01b8f1507520e945618255031e10d42dd913484ab0e5c598825514712b0e1d488c30cda2b0c7a24a39931628e44f74255872e2b1c29e8255147225ec827895c84ab25545068a03059a0952563c9df158e26ea598c98913da28e68258a3917592b1e1df8cb88e93134c305806d0e923daa561c2490482115c2fe8e8488e3446c2384a39859a2b0a519ca3914652b163778fca958701b40144ac181720eaa1c4c9bb007627b2056c38901592afe55c814d1e2e2af447188e107aa452a1c3cad7070e2b6255ec70d0cfe3de4169894c95732ae44f54abb831e058a0ccca2d03322bba55cc67f1ed22b7255aca750e6914a620f852895633a1c05f907295332ea464c843b19390636292818103192a563b78f8f16752a4e0608b4e94eb410c538c18f237d29be275858b0a4a3b5a533cbad1ed20daa0c6c38107060634677851e93f33c1c3b7475b8eb62c524cfc03b145d0f9e7fe858a80e304ac1dc83e70fae3d344bf91ea80df01c4035806f13f101c64cf8071129d298e84689cc927724ec545462d886618b250dc9ff143529162d08a4494bf0df44d74a458b5619aa520c4b509962d6a50dce0517f210ec6fe44a58826105425240138026430a50cc0a51eed285e14890448cfb132c53e44d789ae19e2333c4d70cf91666138859886070c0c02686669007200c64a4a15886613d22ccc5990f020c0a509c0551ce928464ae806d138527266c88de304e234d23f4c4d30fd1052e4e4814b1ad527264e481f7187e34d24e4cbc703ea2fba4b1c963150a01b44e449ff93fe37fc21e8bf693ff10dc21c8bfa939f273c70549f1978e2ff41388bd8905b20b46bc49cf9a8609c46cb482383ee208a416cd0904e23562249c57b092520a68028e729007200c60b4827a29a1cf404c40039d42000a401c0e5175d04de02b8035020204da3c1cc4f04ee333a324c43308450fce21d83f2835706ac70046158be6200c8af422b836a39b4324400784ce001a0ebc0570456273a000c20b0b9217bc30a882710523ad43c181d7000238d2228cdb521990fce01685c7105a44548b3413787e602542288461026d273e01a8101230519ee240867a899f133c3fec4cb0ff90df61be89a4937b1e0c72e49b78d1645924cec1f11d7526668a781a8899f133c264899c899f269426789989357178482945f5926e28b2028c5f500a2075a4bbc9f113fe0d2459e40bd84ce02f24bac03521810bee13382fa92e713144d148a5914a26f403789b6914b01ac452417f825a0d240bf83e492e32d7454a496f96e2021c5bd4967810e2a224b0c9fb137e021c4ff4555859a0efc2aa4953800a333a4a3c6550cb62dba3f9c2ef0fe525168b0840484bf39b412f494187fe3352259c70d0e1e2d52241c4b30905216e3bb88748a53136c29488508e9b1bbc1a587068ce3099c134909f189d) (q (ReplayFast.packedGroup 6 0x2622160c15503e20db41438b21050e0ae64248a2882ab15ac2be834505720d841608537065601ac2c186311f7e045440a8f4d02aa0bcc29b8fbf102a20842b5876d0dfa2b22195c9550ad642844c542c1937615ac85089ee85730ae4516856b21422ca215cc56b0e1e14d415c8955145e1bb450e8a2521e6246a040c123218e020215cc56b214205cc4088e8720c22b8204cc0990086017c160825905710b0629b8fbf102a3d34577897b241a287a04cc04304b2017c04c836113bd026602f82b915a22bbc50f876315e1010e1d4809905b612e41d48099017605dc0c880b30af60fd472480430a4a14ac29691991012429c249413b879a1b541b6409982760cac1af8a6906b604ec195805f01722c941b089ed00d20fd41ff8099145a262459482d1077e325a04cc66d00d20ffc1fa853f0aee0d7c1b0899300d60b445d48099065e3a3422c809100ae43dc37c90c1096e0b043e0868686b704ec195835f14d204ec195836101720d144f68b210ad60bce5908a2d0c2226220c3c841162104ee05c818702760cac1af805f068a19b41d1835b095a14f41e283c9145628bc30682d10dda0bcc7d143c98afa021c4298b14878b255429e857d010e0f147c3898a878b18344d243a392f6296c256853d074628fc521860d05a21bb47d1865314750e8e2be808715cd0d6e501885314d50bce3298a24830f04ec195857d06c2155209dc32b030e0d1402f835f027628a41a2805f06be212409dc56b05e625545018a2b027613541e242f38ad6193c40a8f4d06b64284179898a86b715ac1ad864e830f0d1402f832b06c20d7c4ef89c3030e27ba1adc8151e9a164c4bd432b80b60db4194c3a9240a3ce478e8123220a43542f280bb20a602060408e68861b3cd487e830c857328f45a88087169909766908ddc830f1c444f589bb0c1a0efc42c850f1fe104ee29a860d1f5e4082070d05502563cea037c9570cfe2e8c10b8c5680bf0e8c1e38257071a0b6c495806f00b605f405c8191021e02ec828874706520cac19380e10572017c73b401b830e006c12e406f874601bc1e486090276449c05d84e880df0d6c0be805b07460f1c495855d04ae0b6c2f680b90e2a0d843c38329060a0c9c1958961057202ec86080e100be3b24819842b080e1ccc354806f12b6292c2228a4880df04ac4b7806f010e1bb47e48b60885725c4504435b878e095c8e985ed0e260d6c1e6870886b70f1c16d82570bda1c5419383a300b613dc3c3832b06520d841a2835b0855038612b82b90142157401280e10f86169c758829288570f1c1d1825701720b6c15c8527014215742038feb0e661a9408a80e10df6190c83f842b114a25421adc4f7078e0b6c12b85ed0e2a0c9c02d836107460cac1948787068a15ac1e382db04ae0ae41d18527014202e42ae84071fd61ccc35286a9022a038437d907f0856190c037876d06b513de1d1825705b60f1c38a85ed064e1e1c195832906c20b6c1d183c704ae0ae4050866f01721574203873301c21a04215867681c3095c27b82b90d02038238ac3c704ae474c38985ed0e1338dc7f546fd8dc23a6451146f1822a41fa373c841151d15fe2b484cb0afd1ab609883c10f4e3d6a037c09900de1d9c5db869f83fe2e9233fc957041608245db461180d618c2217c42f19f1125e7288611092d191650089f313fa20944a740cf819e4272321cbaf17761c6c5dc463799d231b40ff8c9a8c6314dc09587730c9d16f629b812b1e9e193a2ccc3d30c1111c672d8af688431e6421043cf879e11c218cccc5196a0c6463b45758d16372a0e8c10503a215d2179cb2716520bcc535459395de2bb41798a5a84bb097442b40f1899603c2210c94119290416096810484ab0ba421042278ad6095209bc227026d0006134800080b30edc02c44a5894a3f722bac35115890c1e7c483068ae307dc2cc454f81c61fa22a6c0fb142d0fce10b83f28a8f170c4db452781ee25d2198c5270661147e00b81908a2b16f4321404387ea010a191c3230f2914362b4880089d3037c0c0906889c71c5484944d99f5607747ec82b8891315043bb442f87fe3272212c3b9084902be06880b5015d0c7e743831e812f138c24480d52016241c2178096897700ec5aa40af815e20a2241c4bf16ad1086340842112b110963e987571d0e3c8c2a7854d233903ce25f80f287cf15ac34f43878ad62e44899414980da0522078c56901e10e0e4798e6711e6132c40987f50f950e0616586e686ff05cc19fcf291f610c062b5800504ab3f940b94251800a33fa02acb13160228944c089e500aa2c32118cf8b0f59088e1dc8954843715f44da4017802e01a20ccc5471f61062e83d856681830b8c1b840ab89b20952038c12b045d015621284bb0ae214f409580c10446086c81286fd0461005e1f38071002e01544f0407180aa1cd4361801700aa15f40c5801700aa01c451080550156051c00b801321ee2bfc57a848315ed01c602a8071002e2bea0c6cfad15b901c60a3801700aa02ac2be80711a4905b601d8b24815b2c5451780871651014e31b8860802f05b41f3805500a62b040558071002e28bc01d8b2880e3410c0094053802e01540298071145e01f604d8b2880e31c240be80ab0aee14fc74680ad2086024c33686c50d5a45ca00bc16d00e201545608017033201c427587fb00aa) (ReplayFast.packedGroup 6 0x387c70a8c0111ba20bc21d866f112224a449782d30665008e00f873b0b4e16d43318923124224947ed86c709e9007e00f86af0641007e2088f3911420db420880110046007c00c837b102a3d341d58f5f21aa142408a888b00e2071a1d5d1990a8223d4489837b102a010c00987e51e9a104486a8509022a054447d88bf11c621748fd88e886f705cc489436d8b6a16e424b871723850cce228860e86430c8485a830a8643010c8f4430b8922250a077c181082a104c85680bf01de22c2178c27b1a610a1e178895283470e7c7bc414f87b202ac64b4005800a333c63f86711929049e29a833302e502167938fbe80272ab40938085002625b455587631536068c54f8425077213ec48089d114ae150c091814e8347004c0938aab0ec62a6c042896d1f0227440958853153a3fac08a81a30f162a8a0d1c1271556004c3b18a9b1f0227444298a9d074a0e3c1d68345050e0fb20cec3b907c903f617a8f66810b021450680130ad6428454e80fd1fd6026c555418f884a0f9207ec12313a2049c07e8013071e2aaa093c085141903f60428a0d075a03f4093812307720efc1e08a9f033a2754557812b031e23445e79139061618d452b8ab706422aca0cec0fd0246067400981150fd60d1483f419d874a004c44e89d313b244e431a87eb23f615a44eb834514ae130c71889da81fb02140db81b5114e03f41dc83bf075a068a093c085024e0eb40ce81b7036a229c1dc83bf03472a7c2f688ce824f047c09380fd02dd0676093811f02dd03f609180850026226c453838f11b5021607e8ed7002603f4042853702ee05040ce81a3075a447c54d419d83260674206408581fa038c0c9808506f503f61e480fd087e27441d5836c887f03f41ea8fe713a10f2607e86d5079103f621f88cb00eb05dc07e818100e910fe54f8aab06ae1bb40098537106a3efc11683b7102a25b446688cb15362a744108fbb1e9a3e2c37480d7237a036c55286e1097e1c7c0a48aa080b314dc02c819b21d1103650688cd11963c7a062c535125902161ed8085113a226c4dc894b016a0f1478680c4880f0edc20643eda12a1002009caab00262a9a1d4c01702fa0642042c14d141900a62b5921e80270ea40098557030200a42198017010a0f1635f91388027004c4b642ff8e4a241443a86e11e9a0bfc22343a9802615f4226803701362832009c0170752004c8d183c5114e048c04091be878b0fb4009c029075228341e289d100262aa21fac85b2165004e12c8a9f06ae01b421980e30026299a1e4c89d113601d21e2c68900d21cd421980850a7e46641d4807514190ea62be808715450e8e3e987d902ae3cdc8ac432b858a0cac19743918b3a0e446ab82731a3d0e46137827b1b4d0db6091911886b747746ec8e2f0d3a38921a8c3511b8e373c3468dd086a30d4434b86911ba90d462ba8dc8865f387434a869b1c510cae349869d1c410ca6594842514590c763c68cfe8617010c16f84d885e714d425e829f1f050bc63bf826b11910b6e62f8cdf04d2323a145c3ff05160b06160827504f6327a160cc4904f23162147cc93042e2eb2145c783084108864238220850f42e4555422f8e1a0f9a10dcb2920fa28b20e3c8ab115e00920b7c0d50fdd010e05c804282ab1374233413b8276133c4cd8973135d04ee3fe854f16ce131c5b7412d8176201a07ac6f3058240e2070ce990292288a021c04307520a1a021c2db00862b7c07080430afa122a021c2db01c2055410d83a9051603d4021813b145a04b47ad8f4b10ea3fe40b78f4d1696071c0c840438086344c1178115237d03d614580e102aa086c17891bf0a7a0d443778043087e045407a8a230e9228aa145c0e102aa086c021843f21ee0a3c17986f50e1a344c1858a4d14a60a2c527430ba01e3fe454942f380862dd45bc8a550ada344c259851116a90a3e07090f70436051c021843f06a214f4178813b05e6045407a828e85e7010c070843f043643dc178813b028e0ea40c8816f1e960a3e147844085e303842be875a845f04b452a8b5516d241842b2822e8437086c4f680e1043615f42aa421b81c2010c3fb415581c2086c4c4408181023c72070c2db01c22c8419480e10ad6055429b82f31f7d055632289c081c30b6c0aa80e1146a021c59c40e182aa28a41788155063a0d4407042f182aa0ca44df808713f50556178832b0a6a0ea4185804302a90cae19483a9008627d441a83ad02a90bc6197832b06a20ea40218cc50e660bc420083ad0ee204540c8816f0ee90cbe19489bb06523f52195c9550a6a422c7df88150912288a16dc3a900860b6a070c3a9078e443c17e86ad01c10b6e16d8b7e86170eb47df88111d0e20d451b918b078e2cca179c8111e4628b456f8f5b16510ae6590814d0571097e3988f848037006c7368185004a0e44185825e851f28941478a26858317c428e42878086272a0aac945080104ee0218d1281c325bc52840999452017e4248b2080ab2bc4577876315a1010e02d813b00aa05541af8a030086055417883a901c2017c02a815506be02620aac05b00aa010c02f836d050e280c04cc42b0ad6296c8508a6a80ab02e404c804305e20ea402f815505820d84179805503e22c844f68731104e402202ac2f300aa28a4070c73120dd015604380e102d6162402a40e192c203844b742f3936a))) (q (q (ReplayFast.packedGroup 6 0x28bc4dd870d0dda41b41138811102a193432a8f231042024c81c91df05c6465a287c017074a1cdc18a8f63074a005c57c856b13c20dcc510907f196a31dc3d88631009a3a7c0e945099316088c4be41bb805606ea252c30500490d4602d840a865f1a846da858686570d441958699065d034606884a4815f003c05742ef85de0fe21f7c01712ee2be2133c3ef0171061e13388d4825b099c0c34013825a004a110c2670441006e00d801289ef443c00940438086004a27ac26714890956133825489d3099c50c422b84ce08aa26ec2671185136637f801287430e8400944cf9262004a0c1c183002511f623e801289871c9c00944c18ae6004a25ec2670d810df61be80128973099c42744b384ce3b1224cc26720ad125e381801289271d7c009444b84ce112a248c26723c9122e13388c48913099c302446784ce4742228c267231111361338ea2888f43440094445a2e2004a220c55d002510fe1338f608113099c044442584ce43c220ac2671d21104e1338e8a8823099c71c42918522004a0e7c267039d0a06140801285130a24009428d851a004a142c285002502ee05d801285070a0c009427f84fe004a12dc25b0025072613381c88397099c0e5440d8cbe004a176c2ed00250b7616e80128813099c33443f984ce19aa132c26704c907160e2801287e3198400940b18162004a05bc0b700250fbe1ea832087db0b7c0c043cf89d20eaa1a0c3d106810f26165839907d500469028f39002246ea1b0cadf06c227b2001ceb500050f161ce89de8783010c1608012812f3d2404b42c18582333c62782771929020629989e280230044040412d802204b200dc0110035032600880c8815f004405743bd802214a2115c01104550eae0088828874f0044446438b80221f821bec0110aa50dee008900486db004438f433d80221872199c0111ea90c860088eda863300448f34317802239aa0c2c01103090c2e0089138860700448a541218022048216dc0111e310b660088e6885270044737428b802216fa012c0110049095e58a8037161e095c85a8a2484af15ac12b90a115ce1fac7f583450de1095e90d89e4841f0e7452d41ed84f607b45fa81f517ad07b610681f71ae5071e0e38d5304de368a0e3c27b04e6346a0dbc1b7041e242a0dbcd09040634d20c6c04311a5061e52284988303010c754416d84ae004a0aac0430c26004a0a2c4330c55048e1d2801715d62c8c1df83bd14520f3456d40ef805607dc181402181de008409184b5097e2dba091ca5f01df26a407784bd0982268a077c9a9134213545b5402196ee0df42658b6c801f003c01088ec810b0eb42cf402181de048c4738915004222ac0ba855a8043048c4738915076603bc0a6889f0a6e02140a680208247048c077814d122a227c38685371f7e204440e8f230fb63c844708f470b320f4c44483a70676004c1a28fb081df003c47680ef120624540a288ab121e021c47c415185b2004a0a2c00f029a227c05c811500d214fc33686c501263da4470872d121d03be48181b50362005c00e853f01dd048e487803b115503be2db85a90b16212c2c64021921e0d5c44f401d85262364009400f81de048c1f883fd008606d40d9800f123a0aea007c0110b6e0084077812307f6003c00e85a90b760fc40f683fd0086004c0da81b1036e22d40a288b9062e2382091c0110b6e0084077815107f2003c00e85a90b760fbc0f6812311c105460d881b302a222ec45e415180b6010c0778409075a06c41cb8013036a0b6a091c1b3036e0c62077c0ef0086004c2db81b5036216a4332861281df010c00985b7036a06c42d480ef05f219ac46c40ef80864792038c011121201c458f80ef145602e401e83cf012700440778a2b121201c458f80b91db60eb401e801715f60f1408f898701260f542748aed1052263c059c0b3002503be0388b25010e2c42069d1d30025024e04980d315f62c9c0388b1f076e0ee456e8f691455034e0778011012601c458f804300260eb400b85771212034c76d803d031228ac59383c1077e2b7457680690a7e08843f9828b205e184c200838b0679024e04980ef8fa601c458f80b91456147c0be8b2720762bb205cc0172231024e05c809315f62c9408a87d71e9a1f4c0a89221145644f459340d380e200dc58f4093812602e609189ea8127004408a87d31e4624240498a2b1db601c458f83d51ed22c9c0c68aec81271f5c7a687ed164901c6008890900e228ac04980af130d024e5928011164e01c4515809315f602e44f5853712120d5c02c8add02821ba41eb81a51632036c06b84bf0b0e20544108fbb1e9a4274370871f02922c1a05cc14d145601c6038809387b615f40c38b2480e305b457d4023802206d485f401f874e004a00cc0b900250046011851500e2104479c8011003246642a080930d5e007c069888f123e228c03687371779034e2088f3900e21abc489830b02e620743b08011003246642a08093004600ec44c88b110fe03bc7fa407191ae008e00f8913030216d42d785a70cc6008c038862701a6247c4908925098a182c3298e1b02aa38b2069c02300e2007c489818108223ce48cc86af0a4a034c185809b113222c481b88b682ab138439d407182aa0602011c4111e721abc00f873b0046466420880110b5e169c00c85310a82024c09d862709ea) (ReplayFast.packedGroup 6 0x67434080d50532008c274848d002e07940ed8beb04f62f820f2cdbb04f637520edc1f700561a248af86150f1e16548e441a38d02035414c80a1004613a40c584df0ff6123434481a3178634bc02685f31a621cc43598d2d0c6619e430a883903e208043a08d2306de076a0d1c68101aa0a64050802309d2062c06f82ad091a005c34481a3178e351c0fe86150c6635143598d48834709e426f80170afa06743668d33179a1cc41ef80eb0869067632085d707f1062e01180a105320aa426f8017031606740d18d091a0a09e468786b30b1d068e00b81a31abe09ec6b386b31ad1068e00b827504ee35e43598d7c833b359468682751aed062e26f86810532008c05080df0552035400b857d0c0e1b2c2748245090a3c2c0d1819d031610dc4b38a068347181c00b8245090a3c2c0ce818b086e2a120cec607090a09145df8d05087a20aa0c5c18b135635820c5c275135635d20bfc2751a9d03be13a8bc8809309d46a640238046012405082990552035402184df0ff60dac12082430c4a02ec81f40238092096c14c868109be06d4077817f0dee037415682a9036a137c340829904b60124077817f017602a40da8023062e231a077c42d01dd05fe1be828b0c461b2a077c61f03c901260b6829905520ab406e868101de1e3426f80490d9505065d28ba903e62e8a024c017036a02ec82182d90b1601240c88311028103be021816d01be02ac050829905520ab406a80dd0d02137c077878d0d9503be021836909be1e340c5817f08661fec7e688fd1ada34dc5f88ded1b5a37ac07580ee82ff137c8d580bb084605fa0c5c78d09be18842ed91ab02ff1fec021836911fa34dc41b8bf11bda37ac6f48a110cf5028606a881880bb028402e802482e3187c12341418a46416a091c2330235044e1038be881eb225c07a82111a4503d610b889681971a0406540cd87e224cc1be40c78af605dc2a088091d5e037c06d80d708fe0fc42bd8177001e062c1b64075823e0f3a02ac4cd00e1014e05a817d019a031c0b78319062e3cca028c3b11dfd007e02880171642014400b805315f2007c01d8a28803f014400b805315f2053403a8adb07de2c8c1db801f15d61c4402a401f80a2005c0298af9015e261400f80938596068a03ac051002e014c57c814d13d20e5c0a08b2106ae2c8c7be8aeb07a6392202ac051002e014c57c83971e222c8a029c051002e010c5908b230e1a0e94091901b15d621cc7838e4d161d014602a805315fa014c02a8aff00a208bc0ce405180aa014c1cb8aff0e1a3bec0c9920700a101561d2809300860e5c02a8075165214d47f9865b162901d602a809300ea45d407a405580aa024c03a8aef15e23e040284055812601d407a8055012601d407a9175022605d4594889515c101d6049800f00e9024e049819d00a608bc57f409380a62b8c57e81930a6a0e5c0499207070d044e1dd83bf15c102160a689e1107a3fa457984bf08e10186089802480a705c40ce808500a60ee45944053810a014c00f83970ad62444486800f02fe0e044c487f113da0184594417f801e14dc4f687f116260e0c4c44053810a15ac0b8819d072e2bbc1d8870f1d6627b490286e107ce014c390417182e20534042890d122227b457783c3165105c60428b29029a02141cb89ed00f63c5c56f408587b602140a3809306020e5c042906d103a1f6c1f283ad001e0c0a042c085060209a40a6817113be0dfc00f417184d20e5c1808f7d02fd021618083db072e0c74042819d013625ec1d88ef502ea25349038170810b02140bf431d810a00ec0ce898b029a0c041ed801706c9021618083db002e021401d819d029a0c741b2cf470e5e078a18ec03b033a05341cb894d00f6063e7b18978810b0c041cb8085063a05340ce91c7031d0216180839700f613ec7be819d15a205040428e48863b0c041cb8f7d13bd0c06134814d06ae27bc18089df076620d2180c269029a0f6c78b830684d300ec0ce417f801e01d40a68397015e3d8c1818307075a2ca44f7898b15c214d4865874b02fe172c3709067161509560a48af2845f003c03a814d13c214dc7b18ad3223e0eb4181419d802e0e5c5148a2d033a481c51782278a6a08ba0cec0f5002e089c51440f5802e28a4517819d01e9089e0498a2c833b06741d28a1e833b005c51483970e1e481451686e11df503d60288a2c812701444cf8afe80a314d400b83970dda03d439b80510e1a3efc41a82271022205440e83b90c9a3c8c41087db137617d481c91df07d619bc3038693058a1b2404941999376287c726886110d63c8c79b901d1ffe0eb412a912281eb0e940218535072e03d450f8ff30cb6289207ac3a500860e5c2b5870d109a089c32d8ae680a31bb429a856f002e0e5c47788eb1442278439b856b0e1a04ac04d838f0c9e11bc5ca83e7044e1424408881515a6066437186e51e4620147a68cc5207203d47ce83550c66202c0ee878f00a231da0ccc72f03320e5c0ce804306be0fec210818118be09a413b831d191d067651089e106ca2b8a0ccc72f074a0dc41b1834503e2007c1d28017072e07740cc8afd15f22bfc287870d070a0c020ccc01706c60d1400f8397033a2c8c4f48b210e1a1bb42af8a291e8e26140cc8b0e833b005c1d2873706c60d1400f83971ec614445948a2d06520672288c3970076)) (q (ReplayFast.packedGroup 6 0x5341158587102a2084022819b10221edc7918f4d103a1f6c065874d0c0e0b743978059003e003c0938b1513de002c36b80c714d6019c1d780bb020a09240b88af103be071400d412784561862065cb29080e27b202cc14d075a0f541a3805915de3eb45944059818e3eb402c89de818f29ac0e889ee81430114040802300fa02844c4812f12aa396c4c184b11301028601184cb097e2c545898b0d0ec6396c5124045804601f44bc90a315be2b8403e897901020b741ed80230afa007c0078f2523821cdc5688813106a15ac22f870d007605f40b687f5075a19bc50e8ad7057e138c06980cb0e262b6419e8475008a1b24050849681030f6c011857d00fa007c0638127010225e45708adf15b21bb429a87371ede1c34276804515ad049e011807d05a9020603e80810045031e011807d018e181c093856905aa060c5708adf0dda21948e2893e8307008c03e82d50101049e58a8b1315ae0edc1a5873e818f1a0416e80230afa0f6c06384ad0e6e1b3a063c2dd004601f42b5858510223c8c0408ae115be1f1c01d883515a228741d6816d019502060cd81270102060c0a680c6824f07845949207024d066e4c58989025e47040cd8955045f05344a6422d8ec63c3c86c41e195c22c2c4f7856b06921b620c1cf75102223cc87c8b00818f287451183b70da503065708a2f163a0ed42854081876e1bd488f8c19010102b666a8cff04f6317a03ac98b0c3225e202fc3d702ee003c27b830501760e9a011c023013201f4011805f07b61cdc59089851646007c0a689e906ae08b457583d500ea05b416e80ad01962c5a056c023164601f40a689e906ae08b457583d5003e13dc0c18713046202fc58782dd02ee138c256800f091a13b419e85510cde031c364407587b602b202fc0230132008c591870d07b61cdc02f8b17164201f44c2801f029a27a41ab822d15d60f5403a8b0e815b0b2c1cf8de7018236f203ac4b5008a384a02fc02300ea053402f89e880eb008c04c405f80462c84591835700be08b4575405f8046017c4428a288047008c03a80ac80fb486c03e80af03c227b45168b2900460ee4590877d2326086c43c886b16261cac8ff866f1022444405f876f09b107860f087b9015e08ca0f0c3db0afa007c39b81e080fb003c3f8822f015e28bc1ed807c845f02bc011822f048627a451488531641090e11780af238e090c4dd80af0e2228b42e083990031090e8ba822e846728bc0118a28845f0f6c0578a1f01362bba115c5370a6a27b2102c191007a122207ec35f01f907961da813110be40f20f0ccd5073e00620d1c16d0345076e23d854110a2219c37b83bd067a3b420ecc569172506de09583b907d23dec3e987d70ab23c8c7a6897f0e5106ae0218446815700cc493405d83660172050c03f0a99025e225804280a30ba404b4045808a12d416e8e0907be3732011c57d03b6014403a86c30142092c011870d02da1dbc1cf865b10d21e8c055808712aa0b2c13e40ab8e1a05b43b7886d0fb602ac0228988815726b43ae8a4e814321c42be81db0142021c03a89bb01420d5c376805100ea06ac3868f13073e15f40ed80870a7e0fd450e83d1015506ae050835703b60f6c028817d002e0eb4271853f01560e7c177865b1bc60dc417184dd003902ae1ed801705ba0ea4055837108d102ae007817d1166414438981aa814321c40db83b90d860f6c028807503b6005c05583d1116618244c4870b0e262a5416e81ab06e223fc05082cf1b5906ae16e81dd035623dc1be81c5003902ae3618989036e2b7c4f681d920862c22028c07510e2076c0f08aef03ca076c43880ab03c20e6c28982fd07b601443ff8345001e40ec43087110ede27b476680130dd507960ed8871036e07862be808713760d5c116857d010e287a055c1db10e20f6c1ec80ab002e15f4183836b1bc238440438c4283b7410c03a91c5144a2c4c17f89e4836f28b403ac069017200f4821866d0d721b140078075002e02cc052848b003906be57e897d15fe02e401e866d023e137c0078321075a400c43987f515ee2bd40d080b3079d06ae2d685a105c60782077c0ef17c9068e1e8833b068212941c6418b802e184a0b5c9c902d6345413d8d9282d709bc1398d3c825b220c64d8c1b01ca2ed206acc9b193e120464c402389be1a0401184a881531dac1b582488143270c5348a6104c6280a027cdf7036e013c0f682050432341a027c1ed1bee2f141018bbe8047137c154829901421fec0c5816b004607c41b881ae80471a0406a82990142008c0d184e9009e062c26f8bb50ff6037c15482ad0152005c0da812d0c3e188c120822b03561284251841305b60daa0d5c56310f904b626f87fb0afa258c0968951010e25a2027c577009e110c2b08498825b137c3fd80170afa229449d812d1a660ee40438a808347062c26f87fb0532008c05080df055203542be90bb0e461cc427482451e162ed40d188a512c6021c531418b89be1fec34082990046028406f82a901aa005c0c586cb2176190439884e9048a121478581a307f217840d582cb03b60e7c4ff41db9516281c544886f138d06ae53d84c714f9068e4af894912a225a417f896a8317062c01180d50d02005c27481a303b609d413b81f3033a2ff470780eb009a20cc01587930ea601dc21984390355076e0d180230316) (ReplayFast.packedGroup 6 0x28b4115806b06b215ac7df8583102a04547a680291f390116005801b003e0bd402d8a2f00a228a402289bb026a302409c808f075a287c511856b145a13440624051803e097c0054045828e002c02d82f50086006c071801f07963e140ee80451d3606e432e8eed0d521894746849c808b010c1e581dd1e623a6c1108503049a1972014c12b0252002c1e6800f145a0114513802903b6288a022c00b079a006c25f812b0a3605cc59588150dc23eec07040298036002c00f8029008a04ac17383cb08020d1429d404580160f3400d8a2d144e43e440a87e51406002c17a801b21f220743b084d107961a0432c40298036002c0228051004600a2028c00b00462872022c1470e5e002c00f804515c22b7c77e838e808b064c00d8029828e422c10d400b80162bd4005802915fa26540058af90036038c0d74029805215f439b4029801600a40348af88053002c57f800b0ad600a4510801b01c64284571805115ee12fc0ca8ff721b219bc4098ad30fea01140d08af480a3006c005805109962bd2028c00b005228842b5870d00a24284571817d1fee204c3fa8af500a6246423985611a2e034a029c00b15e615ac510801b003e47140c889e1022a01b42de40518016006c8508ae3075a0f442858ad315ee43648078681095a134405f8e7115e500a6005806700b2006c2b5808510263c1c014864d00a21c72014c059095a006c005856b010a20547a68fbb104220447918177029a00a44f0853700162bf402f80530d91019e005870d15fd01460058afd095a006c2b58085102a3d347dd88130fea05344f086e102922bcc72d84b715ea2bdc20b805080bf002c57e89e10036181c57f86ed0e0e1c041aa862504a9016600d800b0ad6021440a8f4d1f7620844098f0710223c8c0bb814d005227840078afd00a61b34367864d0c0e3ea457f8ad30e1a1ba47f0871d15ee036c06b86e1097e05241b68af280a7002c337902b15fd00a640e8761102a3d3400589e10a6e006c16282e314ba01ac03c8ad30dd23f8457b80bf01e5006e014801b0016003c174805315f22bf429a809b1442152c7e780d1221615ac8eb8ae3095a2bfc1d6912a80a7006c17480290016003c2758afd01360344510405189623f4a014c01b05f2007c014840b00b6007c6d582f9008606fc46f8a83078100a685a80291eda486c02180990ad6014c02889ef13da277c1e29083035a3eca029d21b008628b45178199144901460148f6d013215ac021864f10263c1c0288af11c9a2c52028c01f1eda02642b5864f10223c8c014800f21421c34577901b075a4204185834500b600540334029a4361fac397831500b601441a283c7003e3db485a80990ad608ac1b982f90016003c02c805f04ae00a403389ef13ce1c34092866f0616014c82c4029915a22a45179123144e1bb422f886500522b3433a86730b8a0d3a033c2f90086003c3188067016a06fc0b78b5f0581017e04c804316260d8458d91ff096211d440987f51a2d016600f800f002a0c2a00dc01b12aa002c4be8023879a053400f82e70e5e2dfa00dc00b12fa0b9c021801f04b226142b58989131614d4376801b129a428441a87631f7e25ec1d68979102a100407e8821068a25743188707037e084410b8c488037007c00d8b4112f1006e3b189888017008c00d807d0ad6262c005897b0f2e2622005c01b00fa26044c4807d0036262c38680230016007c01d817312aa204c783876f00bd01161e884d9099e079c8ad401b8036002c0118045145a2ca419483b91462156c59d8b1b02ea2bbc58988f3102244441e882dd02da478a022c059008a008c00d803b145e481c41a83dd044d0166022801b0046016403a8535007628bc90380ce80eb28b4594832914d20ee44434059808a008c2be83db00160d8c0f14045804615f41ed87370036007c1c48cd5073e0e6c02281e306e20bb43dd8b3f1c2212ec27d8aee808b23fc1768e3c8037002c1ed80230afa007c0a6801b008a23fc39b83d705c63f446e040458036002c1ed80230afa007c1f083e307ae1cdc6fd401b80161ba400581771fc202fc1eb814d07b6008c115801b165227bc58e84bf0746161c408881502ae20847a6804515e20f2416e8b150a1a164433785190a2e15fc301870714d6019c30380a903ba0a0415d40458046161c40e8761001605dc7f080bf003e408c02f401b829a008c115800b02ee3f8406b80db017e007c007804500be006c4798811102a055c791882100b22bbc57486ed0e0a12bc370836d15c901662b484cb07661f1c8958b1b0a2e164200dc01f0016011402f814d004608ac00d88111e462b9c3e38b12808b0534011822b001605dc7f080bf059603c419f801b9f72161a005c3db0046002c00d804515c22b7c29a8075077228740a683070102016456c4081808a2b8403a83b9143a05344ee83db060e0eb400d80231cb6037c56a81a5025214ea03ac04515be2b8441a8022808b002c00d82cb004601140498b29145e14d40f240458016006c16583db00460534183822b008a2ca44f7908b1616396c58e8059897e0cfc2c34045876e0fa43e987d91e463cdc8748f208037008c03e89890a6a01d2005c02300fa020402280a10336002c00d8b15018228bc4798a0f076a04c418f88108037002c0508023008a0edc11688351459002e011807d0142)))) (q (q (q (ReplayFast.packedGroup 6 0x1d600f80748497007c72540c9803e0322042c01f0109004600f801080b7007c02d41a3803e068a022c01f0089092600f8350848f007c8944245803e0c32121c01f09ed08ce00f86428463007c401422d803e254a115c01f0985089e00f84fc8447007c3514221803e116a10fc01f092d087600f832281b3007c06c421b803e11a2107c01f0c11081600f8da08357007c0d54203803e1102100c01f1d0507b600f829283d7007c5fb41e5803e36520f1c01f1991078600f8e0283b7007c70341d5803e36ea0e8c01f17fd073e00f8c268397007c6fc41c9803e37920e3c01f19a1071600f8d7a8383007c6a441bf803e351a0dcc01f1a8106c600f8c4e835f007c5e3401d803e00720d6c01f1951068600f83928337007c6db4199803e31a20cac01f17a5064e00f8c948323007c5d7418d803e32da0c5c01f0729061e00f838c8307007c63f4175803e2e7a0b9c01f182d05c600f8e0882df007c706416b803e36f20abc01f1bf5055613b80fa804f009c0c3414b84f20bc20a4c01f1165051e53c87648277007c6654135820213a2098c01f105904be09091ca8253005c39a41278bba0496005862882471a44070411f889a0a0207dc01f199d031601c80c5043e16840e54077803e237a01ec01f1999001600f82c321c2001464a8ccd199e00b634c80e0800b007c01f800521c210c40f881b90586038c01e8c99193a327c08f80fb020230445d48a99009600b4084807718c61d54155880f0a8e328208fcc9b0d2e038201ec01f007e0014870843103e206e4161827919c633cc01e8ceb009b1a74070403d84f2038c07d8101183e2ee402683f3007a0aac67d40ad803e02b207ac01f0c2503c607a80f0822b0adc63b41058cce3b8207ec2d70839031e15882af034902d605a8e2f1c5a1a3c6e940b59c66375c34586991bb1025e2d485b70cc6032203ac0b3063202d2027ce231c3e1a646e6403d98e209e46314029802e1cea013c5a30391005e00b801f0086009c03382c100ea179c7224027802e010c00f8027084a0412013c0fd009e005c00f8067014a00a42008189007a06d402182c1037212e4233821d0a06047c18c8027056205bc0634029808600a404b8411058103f600b8043003e03f4082c067058103f602780170086007c0918043014a100404b85a3006a073a079ca4116b103c65f9901517890136026843b005a1d3c03b40e1801601c206dc6cb065601c206bc4f1004233c2069c3170685034600582fa819f0e6c52d40cb8ba6175470c40c9836206d400e40c7a28e1e1c42b40c5843e3f1a060c0c91de2009205cc01f032102d60c8913b05b102a606484a680b727c402d827b04de2f6a050c48f09ad024e0d981eb0665023e1db83b51415022633e8a7e80eb00fc03a40858c8e18ec00e4081803e335203ec22f044620d44c440798166009203ac1cf008501ce1938fc680db007c47840678086017e005840880b3086438c4051803e0012027c017003e010c002c059000900de25680211ce204ea00bc2e700e2010c32a8067002e013c16f82e505ce0ffc021803708123304638805100be07d42288c5880cf005c256866c806f1e140388a8d099a259200bc03707da005a028c0511981017e6608c7104022ee2028cc71040633ca013c5210a4a019200bc05f009e0b941ff83fd0086005c274814b03da313462282011745005e00b82df05ce0f6c01386e7152d009e172804307fe0fdc02f801705be0a648d4842b08060104013829b009e0b1402885350caa31646388c1f19f6338c19785c722ed01465488657080613a46608051007a397c4e64017809e0b9c1fb83ff00860f6c0388067002e195462c8c711982336c18d81d506b9019e02f804f05be0b9417383ff07fa010c0e08f1b040a05f441d405f87fa055202dcbc104e62f32027c3fd006e0a5402183ed0c2500de1738066802f0964021801700b6017c03483ff081200dc038816b091200f47f582df009d019e204804280bf0964021801700bd016e12c8043002e016c02fc4090581013e01a8409052a061c78d804f041e10fc667405b80b600dc02183f70922017c16f8037008609642048345002e019c27482050912029414a817d00a2099478d804f14d6280c52d88531385019e02182590812062a02fc3210171016e02d804304b2102202dc3450086005c2028297072101160e389ce803719042f183f88017002c12c801a8053190404b401b8052011400d800b0086007c02cc28700b209d413590e1188d016663c826f21c23122022c00b05ce007c00d800b000a010a014c2e70015006e00582e70016011402d8043037e002c021801b0047007c160401b8016011402d80230052014c005804500b6010c04480590d761acc00d800b0086038c274806e80b3002c0218641030e01cc005404580160b9c022405394ca280c52c8a6b0ec629a2028c035007a058a022c00b0086007c022801f00160f040058641031a002c00f8400808b029401f91ad08cd008e011800a8053002c1e6800b04b20264005801f00520b9c5a040298016007c17383cb0802002c014834500b601144e18a6b14d2214c83f8f3f14b50116005805b05ce006c02180e3003e0b1c65281bf05823124359842f00de07e47e681e718c500a60148a2904b2002a014c00b05ce002c00d80451406007c1e581351376) (ReplayFast.packedGroup 6 0x4f479940c18136139c03d40bf89ca026a03bc13300f1016e235809b00ee02fc02d8be6817f10dc21e8be480ef11ac05f809a809311ac04d801f009201dc060843917d209d45e540c182fe3712024c46b0136007c06080cf087a012402d40cf81de007a060c43708762ed205fcdc717d210e46e240a984ea314a042cc5704ea327203bcd5104ea371a030cc5504ea326a02cce1f0876385201bc4d301c1008612d8002802b152404d4013994a33c434e8cf8800716dc042801500ee007431e806d0c7e000c00985ab0b660df400c85670af615dc8c782d7225a00dc13180be802b01b400c85b70b5616cc00e837d0b4601640c48061004200542bd8eb0804302a402c85b70b5616cc00e806d0032062405d80b306fa18f431f8085018200842788b8c8153007431f863d00b215dc71540618b66004c00180591b020074036863d0c7e021415f81ab1c55005600a915b0af23ac202cc06d017602cc2db85ab0b6600741be863f010a02e40bc82d900b200a4030405980da02ec00c800302d2016402e872f00f6090416e81d5192501660b4806d003201ec2db85ab0b6600741be80130006021415e823103be3dcc0aa8059019e0a1a03bc03522e60b62009c06d0025018605d80190182035a009c5ab0b6e16cc2d181c1000638dc2494003803a03c404285b7081202cc05d801300060af415f81e703ba0182001c5b701e2007420480bb010a000c8b9912d05b23aba001c0f1003a102405d900d00ee16dc31e863f010a3d8c08980a900ba06445da8c85193633b462a8c6d0412000c3c081ba832319b40104113802a05e48ad85790acd03c600e806d081901de00e80f1081a1ae403b40f1803a02148068113057a03c406e84f109de04a439e40f1a01a463c2db84090c7a18fc05d80f08227007420480bb201a463c2db863d0c7e079c078c2d90acd018619a819b00c101660788059112e044c5e5418b99d633b43478c9a818f0dec06341838052052a0bac17d031504c660184391c2d042605a80e080b7370c21d8dc6808b0d6c03840438326064410b803c803f002c12a8267097a08bc02182a1045e010c14d801f0d5608b42eb84b2803f08bc0218267003e1ac42048267045e010c14d80fb00b601140988109037209c40f24043845e060c0ba8299008505d611782950305010e02181750016102400580fb00e2099c32b81e282eb06540ba81af04ce07ac01985d503a208bc021801f020603440f891768087060c133822f008603440f88225033207ac0d781d1032a00cc2ea829905590666117804301a2089411d81f10306099c14b829904d208440cc81bf03c2073c6aa81c9038a072c015804b063646340e94199836203440f88225053209a410880fb0332457c4de878e84d309a403d42ada2ee05d20c1c183055a10220c1c1b101f609c40c142ad84ce08bc35e86b7003d078e0f1803d0fbe0662134c13b01ce05ca133c0410086122402f822c808708bc1708042849b11b404d422f8016102400242118d6a10220edc2cd01c1075607082d103a9066e007819b0631075616982868387027c0e1419b814a03e405940d3855a034a07fc5ef03f2448207cc24d00d903d607a869b0d1a075207ac19b0d1e076a021c103027603e40b980ff0322006400580430f5606c480680fb045a0a6c14a81c7033218cc34688228087006407f819101f205cc02581030276038c00f803d082a403421e80f5036203ec14d82110056010c0e3418f8362082c01e417b8276078c21b803c82ef02e40bd803f02fa119a05fc0291c25007e235801f0135005e1cf801680f709a466e807a8107020c04d407b92aa09a4117807b1316063c1db86f51832003c4c282670ef101ee0c7881b00f602fc4d8407b831e01ec4c540bf82ee15ec005853f017e26ca172c4270135096632a8258817f202405f89a680fb151404d407b80f601f200bc017235d0b8e00b8a6c8113005c04442df802e23f216ec0170ffd053e00b814e828f005c0a342db802e3cf216bc01722d90b5600b83688597005c53f42c3802e2302068c01701a10b0600b8a7c853f005c57a4293802e2d62143c01714b909f600b89c484f7005c5a24277802e2b8a139c017168509be00b837084d3005c4be4265802e2bf2131c01707b1097e00b8b4681b30364713400580a2008c00288188117022c04d4259873e03ea12bc46b0135092667c8cf1086e339a04dc09b161502fe32980fa8137005c04d800b227d026e04d80be836f005c0058248834f0b4c070406b86a601ac0db40bf802e2bca04dcb09013602fc3dc8ee3144502fe05f809b01c2005c6cd86890e72037c3448b05160613cc440409b813602fe01d8a228137026c12c8b0502ee03840d389f713220b4c720834d10222cb47f086e9017e095a0d3c1a71f1602fc84882f31605069e29a861915a9026e00b809b1446005c39b8f8d02ee33140d3836a84b3278c58287c71e4a21d441086ed127a01348ef4257853e2c0a03cc0bb00f1095600b82498e7602020f6c3271d9e07ba030c2d900c107060be81ec81e7005c07984cb0905060600b8af882ab005c1b34043a22e151a00bc0170085019e00587328087060402180670159052e124814b02aa07020a5c14b0f9d09260b5814b1bad06061248180849b192c3bd4249802e0b7c124401f803e286a04bc01f012d)) (q (ReplayFast.packedGroup 6 0x472c0b0815b064e43ea028c03103e203e403780150086045c02b81b3031e00f45c78c87026e33a4028814d023a0ddc03c803b021e124a028c32d056a3f1c67a82b30bd618e434a8c1d01423b82021c1ff03e6315a01cc0390509009e0b6803b06ea009a01cc01505920382018c1f10c9600e40188051007a07c40218281029a0ad419681ab0185010e00a804303e200fc823809e807307c425c817701f100c600a803900d607c4018403980d600e44ce4051802a00f40f8807700d600e475d805080ef0c9c03b907880a307c401e8015007e3ae42d0805100ee01ae03582170d3d01de2d285a103d901ae63781fd176d014600a803d03e201cc018c1d501c2040431b869b0d3a33ca00ac03d193a00543b38c6303f2312424a8ca303e2064c3258050802b00f40f88015064e0b5200ac193007a324400a803b00ee0dd41968c96802b01ac043803d03e200c400a8243056a0a44031c10d01c1005603180c5082a2a64126801502a900c61b98c331922042c0f88315065a1ec412187b3082a1d1464c80310231021e03581b3193a064c01e806f00ae021c193832d1922053408e83750076098401a8185019e0092043cc33189200bc02b8b8703e23f1c8c385ad194202740438313022218040b08154810f31241b980c9010e05b2064c0f918f23b1c76e824e813b07c47e38c33189200bc648810b00ee0dcc04e82a7056603e463c81c318210276121808789ea008a03bcc91032607c401d80e306ea0a9c64b406b807a07c4035806f02ba05540f8803d00d601bc64e8193064e0cb4648814d023a0dd4155803b1942090c043812300c101ae0c984b900ee0c9c1968c91192e090c03540779c7616843c880631f8e055454c815f049900f601e8c9d1926086403b8ba8807b07c487a864b007901de87a81f100ee245c01e4077a1ea00e40f8811b0326411c651829100a31c6c64f403d83e203d403b821503fe1a641478c67007a03c415b82b50556305410d80fd18f900f687a81f100ee0854147803903fe319c02b8b8b01ea170c01e82790122025400a80510b4216b42ff860101b6330c09c813302b2066c8388445186e32ec04e8c7d006245a43cd8e97083501460f88077042a43d414781ff18ce015c01c8091012a00540f7813902ce03240284077807a03d413c90f5197e084c0fd8bb718de015c03b81ef01f6041616880e081f700e413c80f1056a0aac66c814d190e0ddc19c83370162068c01d40f18202036a03bc0390bfe036c08085ff01b6015c5c780c90122025407880770c0103d6660821519e5030e09b864b01b5027e119821719ee1c6c6794009829a027c01d83d122f645fc00481bb0186084c10481cd1899030e5d682071746192c11984f902c60b7a04fc14d05660ad407c8373048e038c19681e902560de40c68173007a071c1098207013e18e4770822103621e6c3cf87a10f5e1d643e881c70c96075c07d813b01ea123c07486790186166c42a403d831a085401e40e3829a0acc097803b01c605cc1bc8c0e81c704bc0a682b501f206ac01d8247020a08840728213042e082405b807b030e321c62380e318f9061e1bc809f031a00f40e381b122d217f429c85dd1c761d443cd862d1d2e089a082c03b22f6041477b803c820b00ec10a820b020a31f41bc818c820b45ec15a80f90076061c1bc81c7026e041409d4187988e322c32581370d261b2c038412f829a03e401d824718f60acc0978c12829b088c09ac187007504be5c4812f1756015c8bd9187195e32cc0828215195a04dc653412f81ca084c10b8209194e32bc62580e38bfa177471d833101c504ae6098c91054e03e4095832d1f8e2eac072801881c7055431680e282570a9c63d8c1301f20ad46598ee11d421e9464881ad194e0f8c43d8caf050e06b464883e318f6304c10982071756312c0eb864b195a32c4074869501f9009e15481b30256015c01a80270f1a02940128023025e024400c412b982632445d580e5004e1e340118018823b3364628820b192d021e1218135030d01ae1ba803b81c200ec13b8aef015e072201dc27700761a240948aef15e20474040839f05a60d340358a3b1ec62cba035cca50ca611f201dc68902520474040808705a60e7c01d8ca516aa01ac0a640878d1204a413d825f04e6021c08e8e41102a3d344088f230a6e1a243298cff081209dc08e812b05a61c944068ca5029b054453b4121831214ba060c0c10cd904760a689de80a304740908079014a0344028414d84ee053457781c98076287a00bc017003d059632980e081c70054045816480d70b3c035409581c602520e2c0e3142902460718090817b038c05e41bf81c613c2083c0e3107d034607180d080f7041c03d408d811a01ea03fc07f00f5022e045807a836b138403d4103820601ea080c10100f505e6170807a81ef03dc03d40b1816201ea05bc0b700f502be057807a810b021401e406180c204ea063c1b5018d04be0bc812e81fb09b407e41bb84520b5200dc01b0505009e0138280819717240654095886602520dcc4330c5d026e26d809a835f115c04d419b88b2026a0ccc44901350656312809a811b023404d4191883e026a0c4c453013505fe232809a827b117404d411388aa026a078c461013501fe03f809a81df150404d40d7847e2a1a00cc01900f5016602c8c00819f) (ReplayFast.packedGroup 6 0x296404782e280930ddc01d83ad0012013c00e800b0052010c0cd82a5029215840be82030486002424980b30176043c0248c77177a317c611857108f9013e2f0825280930a8404985e10039011e0058043035e066c004802919f203b45de40438032002c0e2803d801600f2004c00b007a00a401e800900e20a2400c8291016a00140238042800b00140274047893e06fa021c03d001201c400c8291008e0124021800521d6388a024c6990d36387c61490eb01ca3012023c03d00e20a2400c80051b9a43ac3e68bec808730ac0728c06807b04a403440098bd2011c32481af00120062002c4cd0009009601280808073070401d4035806a04d200bc01704ad00d612e837706ea363a00bc4d300b10056038824d09a6071402c401386e6005a004c02f0046001e005807100aa001626a8b0e8003008c2c7803d194a0014004804301d603a45de8c23006a001c67c8013002a01c4142829109821b3c6478c5f0072000408a4007994a03ac5de8007046e08fc7a98c5f0496339c0d485d500661e243f380490832065402a4049898e13441494043807a001400c403d807a00fe005898c807b00f40058071007e006201ec0e1007a0b142c7802309aa133449a82930086065c67f866f0d2e33e414480b30176317c02482a5054208f41d58c77151a292c0fa8ddf16e101265de80e7054a308a021c28d007b163c011800b00e2135401e403f832e0a6c128403d8812251c67f4005800a329201cc6490491009e04085d70bb2009a011ccf1003f002c094401580261b440384005800a002400a90e100da008c052864108120fe40ca85e1009200d405e808c802b002400f801500da008c320840907f2188c01e4015800a007c00d85e3007e192401c826b002900e664184370872321c2288ba6803f04ec030827904d633ac00d8c84802b05ec228801e8013005401c806d004619041fc80150072018401180090bae00f62f0808502f610dc0544039800e00f401c866d059500f60038019001200e41618011020e3d9413e4039834e0062004c0e1002a010c00e8007007a02ec0598039005e0b4c004816d01120abc063814719ad010e003803d002a00e4017864d050a002c03882d305960b0404481d90ad2315464288130fea087c243847708f2266201ec01503b600e600c805f004500c634d80e0805f01f42c54015807e10c401e4007802a07c401780f90456001c01881f10c9500260c5889319421a6c67d4007802a00bc003801d0c2e010a003c009002a07c40dc80090072010c003801500e20b44045810103e2103c1378056807307c43258051008600d400a85d7001200bc07c8b871926035c64d806b02fe18a42fc85fb0072284c0ad80908073022c03f817f0b6217ec01c815480d700542eb8043001201c40f8802f000e134c0a280f70bed015e02b81fb18e61a546364057908a330a021cba9001201c416881f1005e03e400c400983e2001c00a80090fc6010a004c009002a00bc0f880f90d6608aa004c007001222ea017c007002a07c4017811f00870504018c03103ee07f46244031800e029c631402f800e00540f8804300620144017817f00d6015c633406b802a00bc0bf8043006207c4035805782c2041c00c402f808600c400a81f100ae118c0178c4900de06e409e8c990066175405587890fce106414280d480df07c400a8c4908c61a2435986a9193e3284319806f1ea60352037c0150b2e00cc7a98c98805f07c400a8057008600bc231803103e6315403780710d661aa462c8c5b0c66162c7a98c530b9a12043d48831103e24e4246848f181603dc16780f280df1a5434d8c5b081e3162035c0511f3e313202bc043000e22ea017c043000e22ec003801503e200bc2318c6c805f00540038c6303e200bc359840f00e21a54639402f802a010c028800718ce3114631803103e231c434d80710d5231cc319826f170605740ad8c2f0bf600bc0cf8597090231aa028c00700a2318c1038c4480a307ec0fa8c48808700540f8811e804f33fc012c71b1a05001e00a800703e21f8a004c6170029001e00a85fd036607c40038b8718920024649820d175245ec02b802701f2007400185d7006a0a2c1c58039004a02c404a817f0241009601281a30612091c01d4039806a04e418b80910161009e003801518920024649820d1752075c64d803105563284142800b112601c2004c007032600542fe81f1066200241548031054e325c0d28027064e0aac1d0814e801300542fe81f1003a175c0048073064e0bdc01c86b50c51002600a814d065a06ea003c015000e010c028803922f60024193832d0299002600a85fd000e00742eb81b303e2010c028803900060a2c01a805722f603e40358009061200940ea80b080d731f41038c4680a30054003801d0bae07c407c85fd03660acc17b814d00060a2c18481d5016e0172021c015000e00740f885fd0d6a3b9201cc12d00f500c600a819d0045001e00a82a9008601440118007007200c48bd405182da010e0f8878d004600f60ea80188073005401182c7042201ea018c16d02fa08742eb8022802b07c401e8015006201bc0c78043022e00e400e8023054e0474028832702da0b5c0354051803a008c0134039802a00c4021811700de00f40f8803901f201441058b8100d700d402b81b3003201e416c809102ba))) (q (q (ReplayFast.packedGroup 5 0x3a9c0048030800f0014003801300ce01647538018802700143e08ecb036a013a003c05100c5001602d80070a0213fc0078051007a019c009800505b6005a009c04b00e60b9400a84950472020c0a58074800f010402880071d4e01bc00980490171001e028804100ce016c03c80050472005c2f28eab20f6001c01d407980e600a403c403b800a09fc102803a808315dc2e7853f0a0a1b6c05180410b1501762ef805c80b709bc008c00f0021016600c805f029500b667f8ca5005a33e2018c05b00b2095c02680310261004e06882390025010601480410179016602c8256800b0014070407380e6038200bc01701c1005600a80e080df01bc070406d80da0382048c1d901c1018603080e0811f1a9c070405d80ba038202bc05701c1015602a80e080a7014c070405180a20382046d15d01c1022e88080e0811319440704087898a0382042c4c901c101fe26680e0809f013c070407b8d420382038c0e10dd201c2032c0e100ca0962017c0e1095a135426984cd005e2c3a03cc0ef0a09006e0408ca504d609e4647801b19fd01de6ed816b0e36375a039c689038901c634481be802b1a2400a403b82ea00ea037c689030501b6344809680d7052401d40658d121022030c689089d01763448eb080af1a2430d40558d123dca029c6891dd1014634491a0809f1a24343404982fa00ea023c3d3007501160a9816e80870e6c13240358d9e0112005c00b1b3d00ae00587c8805300a40158043017e04a2015c04302261634014c02b050a00d402181af005600a41588067021100a600c804b0086026c01a8019033600a201ac27f005500a601488628057011c0048019001600ac0218191006a0a8c0244035837e003c2bc849b0d061a14145802902ae00d436f86dd1c563d5a023c019001606fc02380dd0086044c0078074808f003c02181990032013c00581bf0956158c731804702a2066c089805100a6140405c40538a0e0c64032813f0286014a028c04303320064027800b037e12ac2b08563053a0684089814d00ea079c122404f809e002400e85e100420064021819b1096218a027c00f0032010c089807501ba012e00581be805706dc004805100560126027801c805701440248009008606bc0cd800b054a0a840148d1f17ba36946128d5b0056012c07f4051809201440058071008606bc1468c8719121a2c64540518012010c0d78021003a17844258d8b1a3e36a40de8da4809301241d683770076083c10182430012010c089817d02921c4c028801d057e0aec175804100ba04440664051875a05242b0820f0486011c00c80430332054400581bf0956037c06e8079060a) (ReplayFast.packedGroup 4 0x360578098801700241ab80670006001415c8429001a05c4100839b00150036038896080172584023842880130604002c009001602444098f070009002e004870f010a000c033856d02ca160429a8813011e3c1c1ce871d02ca000467f8bb10052014c02a802719ce07c400585d121c2317a004c06702ca01245cb800119fe017c014805d000e0062002c0430115000e00f800d0006017c67f4003801a000c01f8cfe8007000c0168003001e339c0048c5f000a000c0078ca500320414065803303521e243f3841b003200dc0038cf0801f1784014808d00690026001800500120a440224009800a0a24004801921c201dc026800701b100360028024800f140c8d3807301dd000e002802519fe020402b864100a6181c003839b053e01a40c080850122205c421807b000608d40934003858a000a003c0570c7a19042eb802b00a6003c01c806b064a0c3c006887700be00fc0104005800a1764003823b1d960492003c06d000a17640288ecb0f7a0494005823501de007489d80a5000e15dc0b4872f062e0184336400780ce00142ec8ecb001603bc09282352276001c028801d014a08a411f8eab0f7a01b4008886301a61cba003c0050bb201447658125001608d4060806f00310016002805b02f2001c336800700a200140338059092a)) (q (ReplayFast.packedGroup 2 0x1601e8001010e019c00380050045001e000808700e6008a000c03d00ce00f414f8065000200a46738019034e01cc652828908fa022461d8c5e800b0064081805f003602b2001c16500ce000c0058df500560024032800501323b54057807f1bde00a4003400b800a002c017800c8017001459080050016) (ReplayFast.packedGroup 0 0x14000807d003e1632000c0030001))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26611 : (runProg 6 (evenMask 217) (s26611,get4 s26611 0) p26611).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1.H2 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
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
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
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
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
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
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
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
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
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
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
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
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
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
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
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
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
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
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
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
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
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
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1496 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1528 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1540 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1548 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1553 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1567 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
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
  have Z1600 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1609 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1610 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1612 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1615 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1626 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1636 := (m.upC 31 0 [29, 27, 23] (by decide))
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
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1847 := (m.upC 35 0 [34, 51, 3] (by decide))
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
  have Z1898 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1899 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2035 := (m.upC 38 1 [36, 34, 6] (by decide))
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
  have Z2072 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2083 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2084 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2085 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2092 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2093 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2094 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2095 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2098 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2113 := (m.upC 40 0 [42, 44, 32] (by decide))
  have Z2114 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2115 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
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
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2218 := (m.upC 42 0 [40, 10] (by decide))
  have Z2221 := (m.upC 42 0 [46, 10] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
  have Z2224 := (m.upC 42 0 [58, 10] (by decide))
  have Z2225 := (m.lowC 42 0 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2227 := (m.upC 42 1 [43, 46] (by decide))
  have Z2228 := (m.upC 42 1 [43, 34] (by decide))
  have Z2229 := (m.upC 42 1 [43, 58] (by decide))
  have Z2230 := (m.upC 42 1 [43, 10] (by decide))
  have Z2237 := (m.upC 42 1 [46, 10] (by decide))
  have Z2238 := (m.upC 42 1 [34, 58] (by decide))
  have Z2239 := (m.upC 42 1 [34, 10] (by decide))
  have Z2240 := (m.upC 42 1 [58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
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
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2327 := (m.upC 44 1 [60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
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
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2636 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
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
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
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
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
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
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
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
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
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
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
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
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3997 := (m.poolC true [7, 25] [16] 0 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4201 := (m.poolC true [14, 25] [16] 0 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4277 := (m.poolC true [19, 35] [16] 0 0 (by decide))
  have Z4285 := (m.poolC true [19, 38] [16] 0 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4425 := (m.poolC true [25, 28] [16] 0 0 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4429 := (m.poolC true [25, 31] [16] 0 0 (by decide))
  have Z4430 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4431 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4432 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4436 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4437 := (m.poolC true [25, 37] [16] 0 0 (by decide))
  have Z4438 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4440 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4449 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4457 := (m.poolC true [25, 59] [16] 0 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4459 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4670 := (m.poolC true [38, 62] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6172 := (m.poolC false [9, 15] [46] 0 1 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6240 := (m.poolC false [15, 18] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6252 := (m.poolC false [15, 24] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [15, 27] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [15, 39] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [15, 51] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [15, 53] [46] 0 1 (by decide))
  have Z6288 := (m.poolC false [15, 57] [46] 0 1 (by decide))
  have Z6289 := (m.poolC false [15, 63] [40] 0 0 (by decide))
  have Z6292 := (m.poolC false [15, 63] [46] 0 1 (by decide))
  have Z6649 := (m.poolC false [33, 63] [40] 0 0 (by decide))
  have Z6673 := (m.poolC false [51, 53] [40] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 15, 24] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 15, 24] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 20, 63] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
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
  have Z7309 := (m.poolC false [15, 18, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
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
  have Z7345 := (m.poolC false [15, 24, 30] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [15, 24, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [15, 24, 51] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [15, 24, 53] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [15, 24, 54] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [15, 30, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [15, 30, 57] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [18, 20, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [20, 54, 63] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 39, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 30, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [29, 30, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h16 h26 h62 h64 h70 h78 h80 h87 h90 h102 h106 h124 h126 h127
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := (R u70 Z247 70)
  have u14 := (R u78 Z671 78)
  have u23 := (R u87 Z1148 87)
  have u42 := (R u106 Z2155 106)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u110 := (R u109 (R u106 (R u78 Z2362 78) 106) 109)
  have u49 := Z2488
  have u113 := Z2489
  have u105 := (R u109 (R u107 (R u106 Z2129 106) 107) 109)
  have good : Claims4 f s26611 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3688,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z997,(R (R Z5055 u124 124) u127 127),Z997,Z997⟩,⟨(R Z1672 u80 80),(R Z6873 u64 64),(R Z1672 u80 80),(R Z1672 u80 80)⟩,⟨(R u113 Z2616 113),Z7778,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z176,Z3988,Z176,Z176⟩,⟨(R u70 Z1127 70),(R Z5379 u124 124),(R u70 Z1127 70),(R u70 Z1127 70)⟩,⟨Z1955,(R (R Z7324 u16 16) u80 80),Z1955,Z1955⟩,(R u87 Z2823 87)⟩,⟨⟨(R u70 Z392 70),(R (R Z4449 u26 26) u90 90),(R u70 Z392 70),(R u70 Z392 70)⟩,⟨(R Z1278 u26 26),(R (R (R Z5617 u26 26) u90 90) u102 102),(R Z1278 u26 26),(R Z1278 u26 26)⟩,⟨(R u106 Z2201 106),(R (R (R Z7396 u16 16) u64 64) u80 80),(R u106 Z2201 106),(R u106 Z2201 106)⟩,(R Z3073 u64 64)⟩,⟨⟨(R u109 Z659 109),(R (R (R Z4830 u26 26) u90 90) u102 102),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1493,(R (R Z6236 u16 16) u80 80),Z1493,Z1493⟩,⟨(R Z2457 u16 16),Z7567,(R Z2457 u16 16),(R Z2457 u16 16)⟩,Z3488⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3767,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1020,(R (R Z5237 u26 26) u90 90),Z1020,Z1020⟩,⟨(R u106 Z1772 106),(R (R Z7066 u16 16) u80 80),(R u106 Z1772 106),(R u106 Z1772 106)⟩,⟨Z2666,Z7837,Z2666,Z2666⟩⟩,⟨⟨(R u70 (R u65 Z221 65) 70),(R (R Z4072 u26 26) u90 90),(R u70 (R u65 Z221 65) 70),(R u70 (R u65 Z221 65) 70)⟩,⟨(R u87 Z1181 87),(R (R Z5434 u26 26) u90 90),(R u87 Z1181 87),(R u87 Z1181 87)⟩,⟨Z2035,(R (R Z7340 u16 16) u80 80),Z2035,Z2035⟩,(R Z2866 u64 64)⟩,⟨⟨(R u78 Z496 78),(R Z4560 u102 102),(R u78 Z496 78),(R u78 Z496 78)⟩,⟨Z1384,(R (R (R Z5644 u26 26) u90 90) u124 124),Z1384,Z1384⟩,⟨(R u107 Z2228 107),Z7423,(R u107 Z2228 107),(R u107 Z2228 107)⟩,(R (R u62 Z3181 62) u64 64)⟩,⟨⟨(R Z773 u80 80),(R Z4876 u102 102),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R (R Z1540 u14 14) u26 26),(R (R Z6748 u16 16) u80 80),(R (R Z1540 u14 14) u26 26),(R (R Z1540 u14 14) u26 26)⟩,⟨(R u113 Z2506 113),(R Z7622 u64 64),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3525⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3828,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z1036,(R Z5265 u124 124),Z1036,Z1036⟩,⟨Z1859,(R (R Z7184 u16 16) u80 80),Z1859,Z1859⟩,(R u113 Z2714 113)⟩,⟨⟨Z309,Z4274,Z309,Z309⟩,⟨(R u87 Z1199 87),(R Z5484 u102 102),(R u87 Z1199 87),(R u87 Z1199 87)⟩,⟨Z2059,(R (R Z7358 u16 16) u80 80),Z2059,Z2059⟩,Z2884⟩,⟨⟨(R u107 Z557 107),Z4696,(R u107 Z557 107),(R u107 Z557 107)⟩,⟨Z1411,(R Z5704 u127 127),Z1411,Z1411⟩,⟨(R u107 (R u106 Z2270 106) 107),Z7454,(R u107 (R u106 Z2270 106) 107),(R u107 (R u106 Z2270 106) 107)⟩,Z3322⟩,⟨⟨(R Z907 u26 26),(R Z4934 u124 124),(R Z907 u26 26),(R Z907 u26 26)⟩,⟨Z1591,Z6780,Z1591,Z1591⟩,⟨Z2522,(R Z7666 u64 64),Z2522,Z2522⟩,Z3585⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3873,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u87 Z1082 87),(R (R (R Z5344 u26 26) u90 90) u102 102),(R u87 Z1082 87),(R u87 Z1082 87)⟩,⟨Z1881,(R (R Z7307 u16 16) u80 80),Z1881,Z1881⟩,Z2773⟩,⟨⟨Z348,(R (R Z4422 u26 26) u90 90),Z348,Z348⟩,⟨(R u87 Z1233 87),(R (R (R Z5597 u26 26) u90 90) u127 127),(R u87 Z1233 87),(R u87 Z1233 87)⟩,⟨Z2084,(R (R Z7378 u16 16) u80 80),Z2084,Z2084⟩,Z2946⟩,⟨⟨Z611,Z4790,Z611,Z611⟩,⟨Z1445,(R Z5791 u102 102),Z1445,Z1445⟩,⟨(R u109 Z2325 109),Z7505,(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3399⟩,⟨⟨(R u87 Z969 87),(R (R Z4981 u26 26) u90 90),(R u87 Z969 87),(R u87 Z969 87)⟩,⟨Z1630,Z6820,Z1630,Z1630⟩,⟨(R u113 Z2554 113),Z7733,(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3633⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3722,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1001,Z5203,Z1001,Z1001⟩,⟨(R Z1676 u80 80),(R (R Z7037 u16 16) u80 80),(R Z1676 u80 80),(R Z1676 u80 80)⟩,⟨Z2636,(R Z7786 u64 64),Z2636,Z2636⟩⟩,⟨⟨Z183,(R (R Z3998 u26 26) u90 90),Z183,Z183⟩,⟨(R u70 Z1133 70),(R Z5387 u124 124),(R u70 Z1133 70),(R u70 Z1133 70)⟩,⟨(R Z1967 u6 6),(R (R Z7328 u16 16) u80 80),(R Z1967 u6 6),(R Z1967 u6 6)⟩,Z2840⟩,⟨⟨Z406,(R (R Z4454 u26 26) u90 90),Z406,Z406⟩,⟨Z1296,(R (R (R Z5622 u26 26) u90 90) u124 124),Z1296,Z1296⟩,⟨(R (R u106 (R Z2206 u105 105) 106) u110 110),Z7402,(R (R u106 (R Z2206 u105 105) 106) u110 110),(R (R u106 (R Z2206 u105 105) 106) u110 110)⟩,(R Z3078 u64 64)⟩,⟨⟨(R u78 (R u70 Z702 70) 78),(R (R (R Z4835 u26 26) u90 90) u124 124),(R u78 (R u70 Z702 70) 78),(R u78 (R u70 Z702 70) 78)⟩,⟨Z1501,(R (R Z6252 u16 16) u80 80),Z1501,Z1501⟩,⟨(R Z2482 u110 110),Z7574,(R Z2482 u110 110),(R Z2482 u110 110)⟩,Z3495⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3794,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1024,(R (R Z5242 u26 26) u90 90),Z1024,Z1024⟩,⟨(R u107 Z1818 107),(R Z7166 u64 64),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R Z2676 u124 124),Z7843,(R Z2676 u124 124),(R Z2676 u124 124)⟩⟩,⟨⟨(R u65 Z232 65),(R (R Z4201 u26 26) u90 90),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u87 Z1186 87),(R (R Z5439 u26 26) u90 90),(R u87 Z1186 87),(R u87 Z1186 87)⟩,⟨Z2047,(R (R Z7344 u16 16) u80 80),Z2047,Z2047⟩,Z2871⟩,⟨⟨Z512,(R Z4592 u102 102),Z512,Z512⟩,⟨Z1389,(R (R (R (R Z5651 u26 26) u90 90) u124 124) u127 127),Z1389,Z1389⟩,⟨(R u107 Z2238 107),Z7428,(R u107 Z2238 107),(R u107 Z2238 107)⟩,(R Z3234 u64 64)⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4884,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u78 Z1559 78),(R (R Z6767 u16 16) u80 80),(R u78 Z1559 78),(R u78 Z1559 78)⟩,⟨(R u113 Z2510 113),(R Z7631 u64 64),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3548⟩⟩,⟨⟨⟨Z88,Z3842,Z88,Z88⟩,⟨Z1041,Z5280,Z1041,Z1041⟩,⟨Z1864,(R (R Z7295 u16 16) u80 80),Z1864,Z1864⟩,(R u113 Z2725 113)⟩,⟨⟨Z330,(R Z4312 u127 127),Z330,Z330⟩,⟨Z1214,(R Z5493 u127 127),Z1214,Z1214⟩,⟨Z2063,(R (R Z7363 u16 16) u80 80),Z2063,Z2063⟩,Z2888⟩,⟨⟨Z573,Z4735,Z573,Z573⟩,⟨Z1419,Z5718,Z1419,Z1419⟩,⟨(R u107 Z2277 107),(R Z7460 u64 64),(R u107 Z2277 107),(R u107 Z2277 107)⟩,Z3335⟩,⟨⟨(R Z931 u90 90),(R Z4944 u102 102),(R Z931 u90 90),(R Z931 u90 90)⟩,⟨Z1601,Z6786,Z1601,Z1601⟩,⟨(R u49 Z2526 49),Z7674,(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3599⟩⟩,⟨⟨⟨Z146,Z3877,Z146,Z146⟩,⟨Z1096,(R (R (R Z5349 u26 26) u90 90) u124 124),Z1096,Z1096⟩,⟨Z1885,(R (R Z7311 u16 16) u80 80),Z1885,Z1885⟩,(R (R Z2784 u102 102) u126 126)⟩,⟨⟨Z363,(R (R Z4428 u26 26) u90 90),Z363,Z363⟩,⟨(R u87 Z1237 87),(R (R Z5601 u26 26) u90 90),(R u87 Z1237 87),(R u87 Z1237 87)⟩,⟨Z2094,(R (R Z7383 u16 16) u80 80),Z2094,Z2094⟩,(R (R (R Z2994 u90 90) u124 124) u126 126)⟩,⟨⟨Z615,(R Z4796 u124 124),Z615,Z615⟩,⟨(R (R Z1461 u90 90) u124 124),(R (R Z5815 u124 124) u127 127),(R (R Z1461 u90 90) u124 124),(R (R Z1461 u90 90) u124 124)⟩,⟨(R u45 Z2331 45),(R Z7511 u64 64),(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3432⟩,⟨⟨(R u87 Z980 87),(R (R Z4986 u26 26) u90 90),(R u87 Z980 87),(R u87 Z980 87)⟩,⟨(R (R Z1650 u16 16) u64 64),Z6824,(R (R Z1650 u16 16) u64 64),(R (R Z1650 u16 16) u64 64)⟩,⟨(R u113 Z2558 113),Z7741,(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3641⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3758,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1005,Z5213,Z1005,Z1005⟩,⟨(R u113 (R u65 Z1714 65) 113),(R (R Z7056 u16 16) u80 80),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨Z2649,(R Z7793 u64 64),Z2649,Z2649⟩⟩,⟨⟨Z188,Z4016,Z188,Z188⟩,⟨(R u70 Z1140 70),(R (R Z5394 u102 102) u124 124),(R u70 Z1140 70),(R u70 Z1140 70)⟩,⟨Z2017,(R (R Z7332 u16 16) u80 80),Z2017,Z2017⟩,Z2846⟩,⟨⟨(R u65 Z446 65),(R (R (R Z4459 u26 26) u90 90) u124 124),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R Z1305 u90 90),(R (R (R Z5628 u26 26) u90 90) u102 102),(R Z1305 u90 90),(R Z1305 u90 90)⟩,⟨(R u43 Z2216 43),Z7411,(R u43 Z2216 43),(R u43 Z2216 43)⟩,(R u45 Z3121 45)⟩,⟨⟨(R (R (R u78 Z720 78) u80 80) u110 110),Z4850,(R (R (R u78 Z720 78) u80 80) u110 110),(R (R (R u78 Z720 78) u80 80) u110 110)⟩,⟨Z1515,(R (R Z6280 u16 16) u80 80),Z1515,Z1515⟩,⟨(R Z2486 u80 80),Z7588,(R Z2486 u80 80),(R Z2486 u80 80)⟩,Z3501⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3810,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1028,Z5247,Z1028,Z1028⟩,⟨Z1833,(R (R Z7175 u16 16) u80 80),Z1833,Z1833⟩,⟨(R Z2680 u124 124),(R Z7848 u64 64),(R Z2680 u124 124),(R Z2680 u124 124)⟩⟩,⟨⟨(R u70 Z276 70),Z4220,(R u70 Z276 70),(R u70 Z276 70)⟩,⟨(R u87 Z1190 87),(R Z5451 u124 124),(R u87 Z1190 87),(R u87 Z1190 87)⟩,⟨Z2051,(R (R Z7349 u16 16) u80 80),Z2051,Z2051⟩,Z2876⟩,⟨⟨(R u43 Z531 43),(R Z4612 u124 124),(R u43 Z531 43),(R u43 Z531 43)⟩,⟨Z1394,Z5659,Z1394,Z1394⟩,⟨Z2242,(R Z7433 u64 64),Z2242,Z2242⟩,Z3310⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z4897 u127 127),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1575,(R (R Z6771 u16 16) u80 80),Z1575,Z1575⟩,⟨(R u113 Z2514 113),Z7647,(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3559⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3859,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R Z1065 u23 23),(R Z5306 u127 127),(R Z1065 u23 23),(R Z1065 u23 23)⟩,⟨Z1870,(R (R Z7299 u16 16) u80 80),Z1870,Z1870⟩,(R u62 Z2745 62)⟩,⟨⟨(R u87 Z334 87),Z4328,(R u87 Z334 87),(R u87 Z334 87)⟩,⟨Z1220,(R (R Z5587 u26 26) u90 90),Z1220,Z1220⟩,⟨Z2067,(R (R Z7367 u16 16) u80 80),Z2067,Z2067⟩,Z2892⟩,⟨⟨(R Z588 u16 16),Z4768,(R Z588 u16 16),(R Z588 u16 16)⟩,⟨Z1423,(R Z5744 u124 124),Z1423,Z1423⟩,⟨(R u45 Z2306 45),Z7474,(R u45 Z2306 45),(R u45 Z2306 45)⟩,Z3353⟩,⟨⟨Z936,(R (R Z4953 u26 26) u90 90),Z936,Z936⟩,⟨(R u87 Z1609 87),Z6796,(R u87 Z1609 87),(R u87 Z1609 87)⟩,⟨(R u49 Z2530 49),Z7679,(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3613⟩⟩,⟨⟨⟨Z161,Z3881,Z161,Z161⟩,⟨Z1102,(R Z5362 u127 127),Z1102,Z1102⟩,⟨Z1889,(R (R Z7316 u16 16) u80 80),Z1889,Z1889⟩,Z2795⟩,⟨⟨(R (R Z377 u6 6) u16 16),(R (R Z4432 u26 26) u90 90),(R (R Z377 u6 6) u16 16),(R (R Z377 u6 6) u16 16)⟩,⟨Z1242,(R (R (R Z5607 u26 26) u90 90) u127 127),Z1242,Z1242⟩,⟨(R Z2099 u102 102),(R (R (R Z7387 u16 16) u64 64) u80 80),(R Z2099 u102 102),(R Z2099 u102 102)⟩,(R u43 Z3011 43)⟩,⟨⟨(R u45 Z631 45),(R Z4805 u102 102),(R u45 Z631 45),(R u45 Z631 45)⟩,⟨(R (R Z1465 u90 90) u124 124),(R (R Z5831 u102 102) u127 127),(R (R Z1465 u90 90) u124 124),(R (R Z1465 u90 90) u124 124)⟩,⟨(R u45 (R u43 Z2393 43) 45),Z7526,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,Z3437⟩,⟨⟨Z989,Z4997,Z989,Z989⟩,⟨Z1655,Z6840,Z1655,Z1655⟩,⟨(R u49 Z2587 49),Z7759,(R u49 Z2587 49),(R u49 Z2587 49)⟩,Z3658⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3762,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1009,(R Z5219 u124 124),Z1009,Z1009⟩,⟨Z1754,(R (R Z7060 u16 16) u80 80),Z1754,Z1754⟩,⟨Z2653,Z7825,Z2653,Z2653⟩⟩,⟨⟨Z192,Z4056,Z192,Z192⟩,⟨(R u87 Z1177 87),(R Z5414 u127 127),(R u87 Z1177 87),(R u87 Z1177 87)⟩,⟨Z2022,(R (R Z7336 u16 16) u80 80),Z2022,Z2022⟩,Z2853⟩,⟨⟨(R (R (R Z484 u14 14) u26 26) u42 42),Z4498,(R (R (R Z484 u14 14) u26 26) u42 42),(R (R (R Z484 u14 14) u26 26) u42 42)⟩,⟨Z1362,(R (R Z5634 u26 26) u90 90),Z1362,Z1362⟩,⟨(R u43 Z2223 43),Z7415,(R u43 Z2223 43),(R u43 Z2223 43)⟩,(R u62 Z3165 62)⟩,⟨⟨(R Z748 u16 16),(R Z4868 u102 102),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1521,(R Z6649 u64 64),Z1521,Z1521⟩,⟨(R u49 Z2495 49),Z7601,(R u49 Z2495 49),(R u49 Z2495 49)⟩,Z3519⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3821,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1032,Z5258,Z1032,Z1032⟩,⟨Z1850,(R (R Z7179 u16 16) u80 80),Z1850,Z1850⟩,(R u49 Z2694 49)⟩,⟨⟨(R u78 (R u70 Z287 70) 78),(R Z4244 u124 124),(R u78 (R u70 Z287 70) 78),(R u78 (R u70 Z287 70) 78)⟩,⟨(R u87 Z1195 87),(R Z5473 u102 102),(R u87 Z1195 87),(R u87 Z1195 87)⟩,⟨Z2055,(R (R Z7354 u16 16) u80 80),Z2055,Z2055⟩,Z2880⟩,⟨⟨(R u107 Z548 107),(R Z4636 u102 102),(R u107 Z548 107),(R u107 Z548 107)⟩,⟨Z1401,(R Z5682 u102 102),Z1401,Z1401⟩,⟨(R u43 Z2250 43),Z7447,(R u43 Z2250 43),(R u43 Z2250 43)⟩,(R (R Z3315 u124 124) u127 127)⟩,⟨⟨Z883,Z4922,Z883,Z883⟩,⟨Z1582,(R (R Z6775 u16 16) u80 80),Z1582,Z1582⟩,⟨(R u113 Z2518 113),Z7656,(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3575⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3863,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u87 Z1071 87),(R (R Z5340 u26 26) u90 90),(R u87 Z1071 87),(R u87 Z1071 87)⟩,⟨Z1876,(R (R Z7303 u16 16) u80 80),Z1876,Z1876⟩,(R u62 Z2751 62)⟩,⟨⟨(R u87 Z342 87),Z4356,(R u87 Z342 87),(R u87 Z342 87)⟩,⟨(R u87 Z1228 87),(R (R Z5591 u26 26) u90 90),(R u87 Z1228 87),(R u87 Z1228 87)⟩,⟨Z2080,(R (R Z7372 u16 16) u80 80),Z2080,Z2080⟩,(R u113 Z2921 113)⟩,⟨⟨Z593,Z4775,Z593,Z593⟩,⟨Z1433,(R Z5763 u102 102),Z1433,Z1433⟩,⟨(R u45 Z2311 45),Z7492,(R u45 Z2311 45),(R u45 Z2311 45)⟩,Z3388⟩,⟨⟨Z960,(R Z4958 u102 102),Z960,Z960⟩,⟨(R Z1621 u127 127),Z6809,(R Z1621 u127 127),(R Z1621 u127 127)⟩,⟨(R u113 Z2550 113),(R Z7686 u64 64),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3618⟩⟩,⟨⟨⟨Z165,Z3885,Z165,Z165⟩,⟨Z1110,(R Z5372 u127 127),Z1110,Z1110⟩,⟨(R u45 Z1899 45),(R (R Z7320 u16 16) u80 80),(R u45 Z1899 45),(R u45 Z1899 45)⟩,(R Z2810 u23 23)⟩,⟨⟨(R u70 Z382 70),(R (R (R Z4438 u26 26) u90 90) u102 102),(R u70 Z382 70),(R u70 Z382 70)⟩,⟨Z1247,(R (R Z5612 u26 26) u90 90),Z1247,Z1247⟩,⟨(R u45 (R u43 Z2114 43) 45),(R (R (R Z7391 u16 16) u64 64) u80 80),(R u45 (R u43 Z2114 43) 45),(R u45 (R u43 Z2114 43) 45)⟩,(R u107 Z3045 107)⟩,⟨⟨(R u109 (R u78 Z651 78) 109),(R (R Z4826 u26 26) u90 90),(R u109 (R u78 Z651 78) 109),(R u109 (R u78 Z651 78) 109)⟩,⟨Z1471,(R (R Z5851 u124 124) u127 127),Z1471,Z1471⟩,⟨(R u109 (R u107 Z2419 107) 109),Z7535,(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,Z3463⟩,⟨⟨Z993,(R Z5026 u124 124),Z993,Z993⟩,⟨Z1662,Z6850,Z1662,Z1662⟩,⟨(R u113 Z2603 113),Z7773,(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3677⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3691,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z998,(R (R Z5195 u26 26) u90 90),Z998,Z998⟩,⟨Z1673,Z6874,Z1673,Z1673⟩,⟨(R u113 Z2617 113),Z7779,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z177,Z3990,Z177,Z177⟩,⟨Z1128,(R Z5381 u127 127),Z1128,Z1128⟩,⟨Z1964,(R (R Z7325 u16 16) u80 80),Z1964,Z1964⟩,(R u87 Z2829 87)⟩,⟨⟨(R u70 Z395 70),(R (R Z4450 u26 26) u90 90),(R u70 Z395 70),(R u70 Z395 70)⟩,⟨(R Z1279 u26 26),(R (R Z5618 u26 26) u90 90),(R Z1279 u26 26),(R Z1279 u26 26)⟩,⟨(R (R u106 (R Z2202 u105 105) 106) u110 110),(R (R (R Z7397 u16 16) u64 64) u80 80),(R (R u106 (R Z2202 u105 105) 106) u110 110),(R (R u106 (R Z2202 u105 105) 106) u110 110)⟩,(R Z3074 u64 64)⟩,⟨⟨(R u109 Z660 109),(R (R Z4831 u26 26) u90 90),(R u109 Z660 109),(R u109 Z660 109)⟩,⟨Z1496,(R (R Z6240 u16 16) u80 80),Z1496,Z1496⟩,⟨(R (R Z2458 u16 16) u64 64),Z7568,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,Z3489⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3773,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1021,(R (R Z5238 u26 26) u90 90),Z1021,Z1021⟩,⟨(R Z1780 u102 102),(R (R (R Z7067 u16 16) u64 64) u80 80),(R Z1780 u102 102),(R Z1780 u102 102)⟩,⟨Z2667,(R Z7839 u64 64),Z2667,Z2667⟩⟩,⟨⟨(R u70 (R u65 Z225 65) 70),Z4084,(R u70 (R u65 Z225 65) 70),(R u70 (R u65 Z225 65) 70)⟩,⟨(R u87 Z1183 87),(R (R (R Z5435 u26 26) u90 90) u102 102),(R u87 Z1183 87),(R u87 Z1183 87)⟩,⟨Z2043,(R (R Z7341 u16 16) u80 80),Z2043,Z2043⟩,Z2867⟩,⟨⟨(R u106 (R u78 Z498 78) 106),Z4572,(R u106 (R u78 Z498 78) 106),(R u106 (R u78 Z498 78) 106)⟩,⟨Z1385,(R (R (R Z5646 u26 26) u90 90) u127 127),Z1385,Z1385⟩,⟨(R u107 Z2229 107),Z7424,(R u107 Z2229 107),(R u107 Z2229 107)⟩,(R (R u62 Z3182 62) u64 64)⟩,⟨⟨(R Z774 u80 80),(R Z4878 u102 102),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨Z1547,(R (R Z6764 u16 16) u80 80),Z1547,Z1547⟩,⟨(R u113 Z2507 113),Z7623,(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3531⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3829,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1037,(R Z5267 u127 127),Z1037,Z1037⟩,⟨Z1861,(R (R Z7185 u16 16) u80 80),Z1861,Z1861⟩,(R u113 Z2718 113)⟩,⟨⟨(R Z323 u23 23),Z4277,(R Z323 u23 23),(R Z323 u23 23)⟩,⟨(R u87 Z1200 87),(R (R Z5485 u102 102) u124 124),(R u87 Z1200 87),(R u87 Z1200 87)⟩,⟨Z2060,(R (R Z7359 u16 16) u80 80),Z2060,Z2060⟩,Z2885⟩,⟨⟨(R u107 Z558 107),(R Z4700 u124 124),(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1412,(R Z5709 u102 102),Z1412,Z1412⟩,⟨(R u107 (R u106 Z2272 106) 107),Z7456,(R u107 (R u106 Z2272 106) 107),(R u107 (R u106 Z2272 106) 107)⟩,Z3324⟩,⟨⟨(R Z908 u26 26),(R (R Z4939 u26 26) u90 90),(R Z908 u26 26),(R Z908 u26 26)⟩,⟨(R Z1593 u23 23),Z6781,(R Z1593 u23 23),(R Z1593 u23 23)⟩,⟨(R u49 Z2523 49),Z7667,(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3589⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3874,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u87 Z1083 87),(R (R Z5345 u26 26) u90 90),(R u87 Z1083 87),(R u87 Z1083 87)⟩,⟨Z1882,(R (R Z7308 u16 16) u80 80),Z1882,Z1882⟩,(R (R Z2781 u102 102) u126 126)⟩,⟨⟨Z353,(R (R Z4424 u26 26) u90 90),Z353,Z353⟩,⟨(R u87 Z1234 87),(R (R Z5598 u26 26) u90 90),(R u87 Z1234 87),(R u87 Z1234 87)⟩,⟨Z2085,(R (R Z7379 u16 16) u80 80),Z2085,Z2085⟩,(R u62 Z2947 62)⟩,⟨⟨(R Z612 u80 80),(R Z4791 u102 102),(R Z612 u80 80),(R Z612 u80 80)⟩,⟨Z1447,(R Z5792 u102 102),Z1447,Z1447⟩,⟨(R u109 Z2326 109),Z7506,(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3412⟩,⟨⟨Z970,(R (R Z4982 u26 26) u90 90),Z970,Z970⟩,⟨Z1636,Z6821,Z1636,Z1636⟩,⟨(R u113 Z2555 113),Z7737,(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3635⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3733,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1002,(R Z5207 u127 127),Z1002,Z1002⟩,⟨(R Z1677 u80 80),(R (R Z7053 u16 16) u80 80),(R Z1677 u80 80),(R Z1677 u80 80)⟩,⟨Z2645,Z7787,Z2645,Z2645⟩⟩,⟨⟨Z185,(R (R Z4000 u26 26) u90 90),Z185,Z185⟩,⟨Z1136,(R Z5389 u127 127),Z1136,Z1136⟩,⟨(R Z1969 u6 6),(R (R Z7329 u16 16) u80 80),(R Z1969 u6 6),(R Z1969 u6 6)⟩,Z2841⟩,⟨⟨(R u1 Z414 1),(R (R Z4456 u26 26) u90 90),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1299,(R (R (R Z5624 u26 26) u90 90) u127 127),Z1299,Z1299⟩,⟨(R u43 Z2212 43),Z7405,(R u43 Z2212 43),(R u43 Z2212 43)⟩,Z3105⟩,⟨⟨(R u78 Z703 78),(R (R (R Z4837 u26 26) u90 90) u127 127),(R u78 Z703 78),(R u78 Z703 78)⟩,⟨Z1510,(R (R Z6256 u16 16) u80 80),Z1510,Z1510⟩,⟨(R (R Z2483 u80 80) u110 110),(R Z7577 u64 64),(R (R Z2483 u80 80) u110 110),(R (R Z2483 u80 80) u110 110)⟩,Z3496⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3795,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1025,(R (R Z5243 u26 26) u90 90),Z1025,Z1025⟩,⟨(R u107 Z1819 107),(R Z7169 u64 64),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨Z2677,Z7844,Z2677,Z2677⟩⟩,⟨⟨(R u65 Z233 65),(R (R Z4202 u26 26) u90 90),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u87 Z1187 87),(R (R (R Z5440 u26 26) u90 90) u124 124),(R u87 Z1187 87),(R u87 Z1187 87)⟩,⟨Z2048,(R (R Z7345 u16 16) u80 80),Z2048,Z2048⟩,Z2873⟩,⟨⟨(R u43 Z519 43),Z4596,(R u43 Z519 43),(R u43 Z519 43)⟩,⟨Z1390,Z5653,Z1390,Z1390⟩,⟨(R u107 Z2239 107),Z7429,(R u107 Z2239 107),(R u107 Z2239 107)⟩,(R Z3235 u64 64)⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4885,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R (R Z1567 u90 90) u126 126),(R (R Z6768 u16 16) u80 80),(R (R Z1567 u90 90) u126 126),(R (R Z1567 u90 90) u126 126)⟩,⟨(R u113 Z2511 113),Z7639,(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3553⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3847,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1042,(R Z5287 u102 102),Z1042,Z1042⟩,⟨Z1866,(R (R Z7296 u16 16) u80 80),Z1866,Z1866⟩,(R u113 Z2726 113)⟩,⟨⟨Z331,(R (R Z4318 u26 26) u90 90),Z331,Z331⟩,⟨Z1215,(R Z5503 u124 124),Z1215,Z1215⟩,⟨Z2064,(R (R Z7364 u16 16) u80 80),Z2064,Z2064⟩,Z2889⟩,⟨⟨Z579,Z4736,Z579,Z579⟩,⟨Z1420,(R Z5722 u124 124),Z1420,Z1420⟩,⟨(R u45 Z2299 45),Z7464,(R u45 Z2299 45),(R u45 Z2299 45)⟩,Z3337⟩,⟨⟨Z932,Z4948,Z932,Z932⟩,⟨(R u87 Z1603 87),Z6788,(R u87 Z1603 87),(R u87 Z1603 87)⟩,⟨(R u49 Z2527 49),Z7675,(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3601⟩⟩,⟨⟨⟨Z158,Z3878,Z158,Z158⟩,⟨Z1097,(R (R (R Z5351 u26 26) u90 90) u127 127),Z1097,Z1097⟩,⟨Z1886,(R (R Z7313 u16 16) u80 80),Z1886,Z1886⟩,(R (R Z2785 u102 102) u126 126)⟩,⟨⟨Z372,(R (R Z4429 u26 26) u90 90),Z372,Z372⟩,⟨Z1238,(R (R Z5603 u26 26) u90 90),Z1238,Z1238⟩,⟨Z2095,(R (R Z7384 u16 16) u80 80),Z2095,Z2095⟩,Z2999⟩,⟨⟨(R Z616 u80 80),(R Z4798 u127 127),(R Z616 u80 80),(R Z616 u80 80)⟩,⟨(R (R Z1462 u90 90) u124 124),(R Z5818 u102 102),(R (R Z1462 u90 90) u124 124),(R (R Z1462 u90 90) u124 124)⟩,⟨(R u62 (R u45 Z2332 45) 62),Z7522,(R u62 (R u45 Z2332 45) 62),(R u62 (R u45 Z2332 45) 62)⟩,Z3433⟩,⟨⟨(R u87 Z981 87),(R (R Z4987 u26 26) u90 90),(R u87 Z981 87),(R u87 Z981 87)⟩,⟨(R (R Z1651 u16 16) u64 64),Z6825,(R (R Z1651 u16 16) u64 64),(R (R Z1651 u16 16) u64 64)⟩,⟨Z2575,Z7742,Z2575,Z2575⟩,Z3653⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3759,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1006,(R Z5214 u102 102),Z1006,Z1006⟩,⟨(R u113 (R u65 Z1720 65) 113),(R (R Z7057 u16 16) u80 80),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨Z2650,(R Z7807 u64 64),Z2650,Z2650⟩⟩,⟨⟨Z189,(R Z4020 u102 102),Z189,Z189⟩,⟨Z1143,(R Z5402 u127 127),Z1143,Z1143⟩,⟨Z2018,(R (R Z7333 u16 16) u80 80),Z2018,Z2018⟩,Z2847⟩,⟨⟨(R Z455 u105 105),(R (R (R Z4460 u26 26) u90 90) u124 124),(R Z455 u105 105),(R Z455 u105 105)⟩,⟨Z1306,(R (R (R (R Z5629 u26 26) u90 90) u102 102) u124 124),Z1306,Z1306⟩,⟨(R u43 Z2218 43),Z7412,(R u43 Z2218 43),(R u43 Z2218 43)⟩,(R u109 Z3150 109)⟩,⟨⟨Z724,(R Z4856 u124 124),Z724,Z724⟩,⟨Z1516,(R (R Z6288 u16 16) u80 80),Z1516,Z1516⟩,⟨(R u49 Z2490 49),Z7593,(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3505⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3813,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1029,Z5248,Z1029,Z1029⟩,⟨Z1837,(R (R Z7176 u16 16) u80 80),Z1837,Z1837⟩,⟨(R u49 Z2682 49),(R Z7850 u64 64),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u78 (R u70 Z281 70) 78),(R Z4224 u102 102),(R u78 (R u70 Z281 70) 78),(R u78 (R u70 Z281 70) 78)⟩,⟨(R u87 Z1191 87),Z5455,(R u87 Z1191 87),(R u87 Z1191 87)⟩,⟨Z2052,(R (R Z7350 u16 16) u80 80),Z2052,Z2052⟩,Z2877⟩,⟨⟨(R u107 Z542 107),(R Z4624 u102 102),(R u107 Z542 107),(R u107 Z542 107)⟩,⟨Z1395,(R Z5662 u127 127),Z1395,Z1395⟩,⟨(R u43 Z2247 43),Z7440,(R u43 Z2247 43),(R u43 Z2247 43)⟩,(R (R (R Z3311 u124 124) u126 126) u127 127)⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z4900 u127 127),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1576,(R (R Z6772 u16 16) u80 80),Z1576,Z1576⟩,⟨(R u113 Z2515 113),Z7648,(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3560⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3860,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1067,(R Z5307 u124 124),Z1067,Z1067⟩,⟨Z1873,(R (R Z7300 u16 16) u80 80),Z1873,Z1873⟩,(R u62 Z2748 62)⟩,⟨⟨Z335,Z4342,Z335,Z335⟩,⟨Z1221,(R (R Z5588 u26 26) u90 90),Z1221,Z1221⟩,⟨Z2068,(R (R Z7368 u16 16) u80 80),Z2068,Z2068⟩,Z2893⟩,⟨⟨Z589,Z4769,Z589,Z589⟩,⟨Z1430,(R Z5747 u124 124),Z1430,Z1430⟩,⟨(R u45 Z2308 45),Z7479,(R u45 Z2308 45),(R u45 Z2308 45)⟩,Z3357⟩,⟨⟨(R Z957 u23 23),Z4954,(R Z957 u23 23),(R Z957 u23 23)⟩,⟨Z1610,Z6797,Z1610,Z1610⟩,⟨(R u49 Z2531 49),(R Z7681 u64 64),(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3614⟩⟩,⟨⟨⟨Z162,Z3882,Z162,Z162⟩,⟨Z1104,Z5363,Z1104,Z1104⟩,⟨Z1890,(R (R Z7317 u16 16) u80 80),Z1890,Z1890⟩,Z2801⟩,⟨⟨(R Z378 u16 16),(R (R Z4434 u26 26) u90 90),(R Z378 u16 16),(R Z378 u16 16)⟩,⟨Z1244,(R (R Z5608 u26 26) u90 90),Z1244,Z1244⟩,⟨Z2100,(R (R Z7388 u16 16) u80 80),Z2100,Z2100⟩,(R u43 Z3016 43)⟩,⟨⟨(R u45 Z633 45),Z4806,(R u45 Z633 45),(R u45 Z633 45)⟩,⟨Z1466,(R (R Z5832 u102 102) u124 124),Z1466,Z1466⟩,⟨(R u45 (R u43 Z2394 43) 45),Z7527,(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,Z3439⟩,⟨⟨Z990,(R Z4999 u124 124),Z990,Z990⟩,⟨Z1656,Z6843,Z1656,Z1656⟩,⟨(R u49 Z2588 49),Z7760,(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3671⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3763,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1016,(R Z5221 u127 127),Z1016,Z1016⟩,⟨(R Z1755 u42 42),(R (R Z7062 u16 16) u80 80),(R Z1755 u42 42),(R Z1755 u42 42)⟩,⟨Z2654,Z7833,Z2654,Z2654⟩⟩,⟨⟨Z193,Z4062,Z193,Z193⟩,⟨(R u87 Z1178 87),(R (R Z5431 u26 26) u90 90),(R u87 Z1178 87),(R u87 Z1178 87)⟩,⟨Z2025,(R (R Z7337 u16 16) u80 80),Z2025,Z2025⟩,Z2856⟩,⟨⟨(R (R (R Z485 u14 14) u26 26) u42 42),Z4500,(R (R (R Z485 u14 14) u26 26) u42 42),(R (R (R Z485 u14 14) u26 26) u42 42)⟩,⟨Z1365,(R (R (R Z5635 u26 26) u90 90) u124 124),Z1365,Z1365⟩,⟨(R u43 Z2224 43),Z7418,(R u43 Z2224 43),(R u43 Z2224 43)⟩,(R u62 Z3176 62)⟩,⟨⟨(R Z749 u16 16),Z4871,(R Z749 u16 16),(R Z749 u16 16)⟩,⟨(R u62 Z1523 62),Z6673,(R u62 Z1523 62),(R u62 Z1523 62)⟩,⟨(R u49 Z2496 49),(R Z7604 u64 64),(R u49 Z2496 49),(R u49 Z2496 49)⟩,Z3521⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3823,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1033,(R Z5260 u102 102),Z1033,Z1033⟩,⟨Z1853,(R (R Z7180 u16 16) u80 80),Z1853,Z1853⟩,(R u113 Z2708 113)⟩,⟨⟨(R u78 (R u70 Z290 70) 78),(R Z4252 u127 127),(R u78 (R u70 Z290 70) 78),(R u78 (R u70 Z290 70) 78)⟩,⟨(R u87 Z1196 87),Z5477,(R u87 Z1196 87),(R u87 Z1196 87)⟩,⟨Z2056,(R (R Z7355 u16 16) u80 80),Z2056,Z2056⟩,Z2881⟩,⟨⟨(R u107 Z551 107),(R (R Z4640 u102 102) u124 124),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1407,Z5698,Z1407,Z1407⟩,⟨(R u43 Z2251 43),Z7448,(R u43 Z2251 43),(R u43 Z2251 43)⟩,(R (R Z3316 u124 124) u126 126)⟩,⟨⟨(R Z904 u26 26),(R (R Z4924 u26 26) u90 90),(R Z904 u26 26),(R Z904 u26 26)⟩,⟨Z1584,(R (R Z6777 u16 16) u80 80),Z1584,Z1584⟩,⟨(R u113 Z2519 113),Z7657,(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3578⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3864,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u87 Z1072 87),(R (R Z5341 u26 26) u90 90),(R u87 Z1072 87),(R u87 Z1072 87)⟩,⟨Z1877,(R (R Z7304 u16 16) u80 80),Z1877,Z1877⟩,(R u62 Z2754 62)⟩,⟨⟨(R u87 Z343 87),(R Z4358 u124 124),(R u87 Z343 87),(R u87 Z343 87)⟩,⟨(R u87 Z1229 87),(R (R Z5593 u26 26) u90 90),(R u87 Z1229 87),(R u87 Z1229 87)⟩,⟨Z2081,(R (R Z7373 u16 16) u80 80),Z2081,Z2081⟩,(R u113 Z2924 113)⟩,⟨⟨Z599,Z4779,Z599,Z599⟩,⟨(R Z1434 u26 26),Z5769,(R Z1434 u26 26),(R Z1434 u26 26)⟩,⟨(R u45 Z2312 45),(R Z7500 u64 64),(R u45 Z2312 45),(R u45 Z2312 45)⟩,Z3390⟩,⟨⟨(R Z962 u23 23),(R Z4963 u124 124),(R Z962 u23 23),(R Z962 u23 23)⟩,⟨Z1625,Z6814,Z1625,Z1625⟩,⟨(R u113 Z2551 113),(R Z7687 u64 64),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3619⟩⟩,⟨⟨⟨Z172,Z3886,Z172,Z172⟩,⟨Z1113,Z5373,Z1113,Z1113⟩,⟨(R u109 Z1930 109),(R (R Z7321 u16 16) u80 80),(R u109 Z1930 109),(R u109 Z1930 109)⟩,Z2816⟩,⟨⟨(R u70 Z383 70),(R (R (R Z4440 u26 26) u90 90) u102 102),(R u70 Z383 70),(R u70 Z383 70)⟩,⟨Z1253,(R (R Z5613 u26 26) u90 90),Z1253,Z1253⟩,⟨(R u45 (R u43 Z2115 43) 45),(R (R Z7392 u16 16) u80 80),(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,(R (R Z3047 u124 124) u127 127)⟩,⟨⟨(R u109 (R u78 Z653 78) 109),(R (R Z4827 u26 26) u90 90),(R u109 (R u78 Z653 78) 109),(R u109 (R u78 Z653 78) 109)⟩,⟨Z1477,(R (R Z5867 u124 124) u127 127),Z1477,Z1477⟩,⟨(R u109 (R u107 Z2421 107) 109),Z7536,(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,Z3464⟩,⟨⟨Z994,(R Z5031 u102 102),Z994,Z994⟩,⟨Z1664,Z6851,Z1664,Z1664⟩,⟨(R u113 Z2604 113),(R Z7775 u64 64),(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3680⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3716,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z999,Z5198,Z999,Z999⟩,⟨(R Z1674 u80 80),(R Z6877 u64 64),(R Z1674 u80 80),(R Z1674 u80 80)⟩,⟨Z2626,Z7782,Z2626,Z2626⟩⟩,⟨⟨Z178,Z3992,Z178,Z178⟩,⟨(R u70 Z1131 70),(R Z5382 u102 102),(R u70 Z1131 70),(R u70 Z1131 70)⟩,⟨(R Z1965 u6 6),(R (R Z7326 u16 16) u80 80),(R Z1965 u6 6),(R Z1965 u6 6)⟩,(R u87 Z2832 87)⟩,⟨⟨Z398,(R (R Z4451 u26 26) u90 90),Z398,Z398⟩,⟨Z1292,(R (R Z5620 u26 26) u90 90),Z1292,Z1292⟩,⟨(R (R u106 (R Z2203 u105 105) 106) u110 110),Z7399,(R (R u106 (R Z2203 u105 105) 106) u110 110),(R (R u106 (R Z2203 u105 105) 106) u110 110)⟩,(R Z3075 u64 64)⟩,⟨⟨(R u109 Z663 109),(R (R Z4833 u26 26) u90 90),(R u109 Z663 109),(R u109 Z663 109)⟩,⟨Z1497,(R (R Z6244 u16 16) u80 80),Z1497,Z1497⟩,⟨(R (R Z2459 u16 16) u64 64),Z7569,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,Z3491⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3774,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1022,(R (R (R Z5239 u26 26) u90 90) u102 102),Z1022,Z1022⟩,⟨(R u43 Z1789 43),(R Z7106 u64 64),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨Z2673,(R Z7841 u64 64),Z2673,Z2673⟩⟩,⟨⟨(R u70 (R u65 Z226 65) 70),(R Z4112 u124 124),(R u70 (R u65 Z226 65) 70),(R u70 (R u65 Z226 65) 70)⟩,⟨(R u87 Z1184 87),(R (R Z5436 u26 26) u90 90),(R u87 Z1184 87),(R u87 Z1184 87)⟩,⟨Z2044,(R (R (R Z7342 u16 16) u64 64) u80 80),Z2044,Z2044⟩,Z2868⟩,⟨⟨(R u106 Z500 106),Z4576,(R u106 Z500 106),(R u106 Z500 106)⟩,⟨Z1387,(R (R (R Z5647 u26 26) u90 90) u124 124),Z1387,Z1387⟩,⟨(R u107 Z2230 107),Z7425,(R u107 Z2230 107),(R u107 Z2230 107)⟩,(R (R u62 Z3184 62) u64 64)⟩,⟨⟨(R Z775 u80 80),(R Z4879 u102 102),(R Z775 u80 80),(R Z775 u80 80)⟩,⟨(R u78 Z1548 78),(R (R Z6765 u16 16) u80 80),(R u78 Z1548 78),(R u78 Z1548 78)⟩,⟨(R u113 Z2508 113),(R Z7626 u64 64),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3545⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3830,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1038,Z5273,Z1038,Z1038⟩,⟨Z1862,(R (R Z7293 u16 16) u80 80),Z1862,Z1862⟩,(R u113 Z2719 113)⟩,⟨⟨Z328,Z4285,Z328,Z328⟩,⟨Z1201,(R (R Z5487 u102 102) u127 127),Z1201,Z1201⟩,⟨Z2061,(R (R (R Z7361 u16 16) u64 64) u80 80),Z2061,Z2061⟩,Z2886⟩,⟨⟨Z559,(R Z4712 u124 124),Z559,Z559⟩,⟨Z1413,(R Z5714 u124 124),Z1413,Z1413⟩,⟨(R u107 Z2273 107),Z7457,(R u107 Z2273 107),(R u107 Z2273 107)⟩,Z3326⟩,⟨⟨Z922,Z4942,Z922,Z922⟩,⟨Z1599,Z6783,Z1599,Z1599⟩,⟨(R u49 Z2524 49),Z7668,(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3591⟩⟩,⟨⟨⟨Z139,Z3875,Z139,Z139⟩,⟨Z1093,(R (R Z5347 u26 26) u90 90),Z1093,Z1093⟩,⟨Z1883,(R (R Z7309 u16 16) u80 80),Z1883,Z1883⟩,(R Z2782 u126 126)⟩,⟨⟨Z359,(R (R Z4425 u26 26) u90 90),Z359,Z359⟩,⟨(R u87 Z1235 87),(R (R Z5599 u26 26) u90 90),(R u87 Z1235 87),(R u87 Z1235 87)⟩,⟨Z2092,(R (R Z7381 u16 16) u80 80),Z2092,Z2092⟩,(R u62 Z2957 62)⟩,⟨⟨(R Z613 u80 80),Z4794,(R Z613 u80 80),(R Z613 u80 80)⟩,⟨Z1456,(R Z5801 u127 127),Z1456,Z1456⟩,⟨(R u109 Z2327 109),Z7507,(R u109 Z2327 109),(R u109 Z2327 109)⟩,Z3417⟩,⟨⟨Z971,(R (R (R Z4983 u26 26) u90 90) u102 102),Z971,Z971⟩,⟨(R (R Z1648 u16 16) u64 64),Z6822,(R (R Z1648 u16 16) u64 64),(R (R Z1648 u16 16) u64 64)⟩,⟨(R u113 Z2556 113),Z7738,(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3637⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3735,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1003,(R (R Z5209 u26 26) u90 90),Z1003,Z1003⟩,⟨(R u49 (R u1 Z1688 1) 49),(R (R Z7054 u16 16) u80 80),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨Z2646,(R Z7790 u64 64),Z2646,Z2646⟩⟩,⟨⟨Z186,Z4004,Z186,Z186⟩,⟨(R u70 Z1137 70),(R Z5392 u102 102),(R u70 Z1137 70),(R u70 Z1137 70)⟩,⟨Z1996,(R (R Z7330 u16 16) u80 80),Z1996,Z1996⟩,Z2843⟩,⟨⟨(R u65 Z434 65),(R (R (R Z4457 u26 26) u90 90) u124 124),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R Z1301 u90 90),(R (R (R Z5625 u26 26) u90 90) u102 102),(R Z1301 u90 90),(R Z1301 u90 90)⟩,⟨(R u43 Z2213 43),Z7406,(R u43 Z2213 43),(R u43 Z2213 43)⟩,(R u62 (R u45 Z3108 45) 62)⟩,⟨⟨(R u78 (R u70 Z705 70) 78),Z4845,(R u78 (R u70 Z705 70) 78),(R u78 (R u70 Z705 70) 78)⟩,⟨Z1513,(R (R Z6272 u16 16) u80 80),Z1513,Z1513⟩,⟨(R (R Z2484 u80 80) u110 110),Z7584,(R (R Z2484 u80 80) u110 110),(R (R Z2484 u80 80) u110 110)⟩,Z3498⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3799,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1026,(R (R (R Z5244 u26 26) u90 90) u124 124),Z1026,Z1026⟩,⟨(R u107 Z1827 107),(R (R Z7173 u16 16) u80 80),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R Z2678 u124 124),(R Z7845 u64 64),(R Z2678 u124 124),(R Z2678 u124 124)⟩⟩,⟨⟨(R u65 Z239 65),(R (R Z4203 u26 26) u90 90),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u87 Z1188 87),(R (R (R Z5442 u26 26) u90 90) u127 127),(R u87 Z1188 87),(R u87 Z1188 87)⟩,⟨Z2049,(R (R Z7347 u16 16) u80 80),Z2049,Z2049⟩,Z2874⟩,⟨⟨(R u43 Z522 43),Z4604,(R u43 Z522 43),(R u43 Z522 43)⟩,⟨Z1391,Z5654,Z1391,Z1391⟩,⟨(R u107 Z2240 107),Z7430,(R u107 Z2240 107),(R u107 Z2240 107)⟩,(R Z3236 u64 64)⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z4886 u124 124),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1572,(R (R Z6769 u16 16) u80 80),Z1572,Z1572⟩,⟨(R u113 Z2512 113),Z7644,(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3555⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3854,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1050,(R (R Z5289 u102 102) u124 124),Z1050,Z1050⟩,⟨Z1867,(R (R Z7297 u16 16) u80 80),Z1867,Z1867⟩,Z2734⟩,⟨⟨(R u87 Z332 87),(R (R Z4320 u26 26) u90 90),(R u87 Z332 87),(R u87 Z332 87)⟩,⟨Z1217,(R Z5505 u127 127),Z1217,Z1217⟩,⟨Z2065,(R (R Z7365 u16 16) u80 80),Z2065,Z2065⟩,Z2890⟩,⟨⟨(R Z586 u16 16),(R (R Z4738 u26 26) u90 90),(R Z586 u16 16),(R Z586 u16 16)⟩,⟨Z1421,(R Z5727 u102 102),Z1421,Z1421⟩,⟨(R u45 Z2300 45),Z7468,(R u45 Z2300 45),(R u45 Z2300 45)⟩,Z3339⟩,⟨⟨(R Z933 u90 90),(R Z4949 u124 124),(R Z933 u90 90),(R Z933 u90 90)⟩,⟨Z1604,Z6789,Z1604,Z1604⟩,⟨(R u49 Z2528 49),(R Z7677 u64 64),(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3602⟩⟩,⟨⟨⟨Z159,Z3879,Z159,Z159⟩,⟨Z1099,Z5353,Z1099,Z1099⟩,⟨Z1887,(R (R Z7314 u16 16) u80 80),Z1887,Z1887⟩,(R (R Z2786 u102 102) u126 126)⟩,⟨⟨(R (R Z374 u6 6) u16 16),(R (R Z4430 u26 26) u90 90),(R (R Z374 u6 6) u16 16),(R (R Z374 u6 6) u16 16)⟩,⟨Z1240,(R (R Z5604 u26 26) u90 90),Z1240,Z1240⟩,⟨(R Z2097 u102 102),(R (R Z7385 u16 16) u80 80),(R Z2097 u102 102),(R Z2097 u102 102)⟩,(R u43 Z3005 43)⟩,⟨⟨(R Z617 u80 80),(R (R Z4800 u26 26) u90 90),(R Z617 u80 80),(R Z617 u80 80)⟩,⟨(R (R Z1463 u90 90) u124 124),(R Z5819 u102 102),(R (R Z1463 u90 90) u124 124),(R (R Z1463 u90 90) u124 124)⟩,⟨(R u62 (R u45 Z2337 45) 62),Z7523,(R u62 (R u45 Z2337 45) 62),(R u62 (R u45 Z2337 45) 62)⟩,Z3434⟩,⟨⟨Z982,(R (R (R Z4988 u26 26) u90 90) u124 124),Z982,Z982⟩,⟨Z1652,(R Z6828 u64 64),Z1652,Z1652⟩,⟨(R u49 Z2576 49),Z7744,(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3654⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3760,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1007,Z5215,Z1007,Z1007⟩,⟨(R u113 (R u65 Z1723 65) 113),(R (R Z7058 u16 16) u80 80),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨Z2651,(R Z7822 u64 64),Z2651,Z2651⟩⟩,⟨⟨Z190,(R Z4040 u124 124),Z190,Z190⟩,⟨(R u87 Z1175 87),(R Z5409 u124 124),(R u87 Z1175 87),(R u87 Z1175 87)⟩,⟨Z2020,(R (R Z7334 u16 16) u80 80),Z2020,Z2020⟩,Z2850⟩,⟨⟨Z459,(R (R (R Z4466 u26 26) u90 90) u127 127),Z459,Z459⟩,⟨Z1360,(R (R (R (R Z5631 u26 26) u90 90) u102 102) u127 127),Z1360,Z1360⟩,⟨(R u43 Z2221 43),Z7413,(R u43 Z2221 43),(R u43 Z2221 43)⟩,(R u109 Z3151 109)⟩,⟨⟨(R Z746 u16 16),(R Z4860 u102 102),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1517,(R (R (R Z6289 u16 16) u64 64) u80 80),Z1517,Z1517⟩,⟨(R u49 Z2491 49),Z7598,(R u49 Z2491 49),(R u49 Z2491 49)⟩,Z3506⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3817,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z1030,Z5253,Z1030,Z1030⟩,⟨Z1847,(R (R Z7177 u16 16) u80 80),Z1847,Z1847⟩,(R u49 Z2687 49)⟩,⟨⟨(R u78 (R u70 Z284 70) 78),Z4236,(R u78 (R u70 Z284 70) 78),(R u78 (R u70 Z284 70) 78)⟩,⟨(R u87 Z1192 87),(R Z5456 u102 102),(R u87 Z1192 87),(R u87 Z1192 87)⟩,⟨Z2053,(R (R (R Z7352 u16 16) u64 64) u80 80),Z2053,Z2053⟩,Z2878⟩,⟨⟨(R u107 Z545 107),(R Z4630 u102 102),(R u107 Z545 107),(R u107 Z545 107)⟩,⟨Z1397,(R Z5671 u127 127),Z1397,Z1397⟩,⟨(R u43 Z2248 43),Z7444,(R u43 Z2248 43),(R u43 Z2248 43)⟩,(R (R (R Z3312 u124 124) u126 126) u127 127)⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z4902 u124 124) u127 127),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1578,(R (R Z6773 u16 16) u80 80),Z1578,Z1578⟩,⟨(R u113 Z2516 113),Z7652,(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3561⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3861,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R Z1068 u23 23),(R (R Z5311 u124 124) u127 127),(R Z1068 u23 23),(R Z1068 u23 23)⟩,⟨Z1874,(R (R Z7301 u16 16) u80 80),Z1874,Z1874⟩,(R u62 Z2749 62)⟩,⟨⟨(R u87 Z336 87),Z4344,(R u87 Z336 87),(R u87 Z336 87)⟩,⟨(R Z1223 u23 23),(R (R Z5589 u26 26) u90 90),(R Z1223 u23 23),(R Z1223 u23 23)⟩,⟨Z2069,(R (R (R Z7369 u16 16) u64 64) u80 80),Z2069,Z2069⟩,(R u49 Z2902 49)⟩,⟨⟨(R Z590 u16 16),(R (R Z4771 u26 26) u90 90),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨Z1431,(R (R Z5751 u124 124) u127 127),Z1431,Z1431⟩,⟨(R u45 Z2309 45),Z7483,(R u45 Z2309 45),(R u45 Z2309 45)⟩,Z3359⟩,⟨⟨(R Z958 u23 23),Z4955,(R Z958 u23 23),(R Z958 u23 23)⟩,⟨(R u87 Z1612 87),Z6801,(R u87 Z1612 87),(R u87 Z1612 87)⟩,⟨(R u49 Z2532 49),Z7682,(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3615⟩⟩,⟨⟨⟨Z163,Z3883,Z163,Z163⟩,⟨Z1106,Z5369,Z1106,Z1106⟩,⟨(R u45 Z1892 45),(R (R Z7318 u16 16) u80 80),(R u45 Z1892 45),(R u45 Z1892 45)⟩,Z2804⟩,⟨⟨(R (R Z379 u6 6) u16 16),(R (R Z4436 u26 26) u90 90),(R (R Z379 u6 6) u16 16),(R (R Z379 u6 6) u16 16)⟩,⟨Z1245,(R (R (R Z5609 u26 26) u90 90) u102 102),Z1245,Z1245⟩,⟨(R Z2101 u102 102),(R (R Z7389 u16 16) u80 80),(R Z2101 u102 102),(R Z2101 u102 102)⟩,(R u43 Z3018 43)⟩,⟨⟨(R u45 Z634 45),(R Z4810 u124 124),(R u45 Z634 45),(R u45 Z634 45)⟩,⟨Z1467,(R (R (R Z5836 u102 102) u124 124) u127 127),Z1467,Z1467⟩,⟨(R u45 (R u43 Z2395 43) 45),Z7532,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,Z3460⟩,⟨⟨Z991,(R Z5001 u127 127),Z991,Z991⟩,⟨Z1658,Z6844,Z1658,Z1658⟩,⟨(R u49 Z2591 49),(R Z7765 u64 64),(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z3672⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3764,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1017,(R (R Z5235 u26 26) u90 90),Z1017,Z1017⟩,⟨(R Z1756 u42 42),(R (R Z7063 u16 16) u80 80),(R Z1756 u42 42),(R Z1756 u42 42)⟩,⟨Z2660,Z7834,Z2660,Z2660⟩⟩,⟨⟨Z194,Z4064,Z194,Z194⟩,⟨(R u87 Z1179 87),(R (R Z5432 u26 26) u90 90),(R u87 Z1179 87),(R u87 Z1179 87)⟩,⟨Z2026,(R (R Z7338 u16 16) u80 80),Z2026,Z2026⟩,Z2859⟩,⟨⟨(R u78 Z486 78),(R Z4504 u124 124),(R u78 Z486 78),(R u78 Z486 78)⟩,⟨Z1371,(R (R (R Z5637 u26 26) u90 90) u127 127),Z1371,Z1371⟩,⟨(R u43 Z2225 43),Z7419,(R u43 Z2225 43),(R u43 Z2225 43)⟩,(R (R u62 Z3179 62) u64 64)⟩,⟨⟨Z767,Z4872,Z767,Z767⟩,⟨(R u62 Z1528 62),(R (R Z6732 u16 16) u80 80),(R u62 Z1528 62),(R u62 Z1528 62)⟩,⟨(R u49 Z2499 49),Z7608,(R u49 Z2499 49),(R u49 Z2499 49)⟩,Z3522⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3825,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z1034,Z5263,Z1034,Z1034⟩,⟨Z1856,(R (R Z7181 u16 16) u80 80),Z1856,Z1856⟩,(R u113 Z2712 113)⟩,⟨⟨(R (R u70 Z296 70) u102 102),(R (R Z4262 u26 26) u90 90),(R (R u70 Z296 70) u102 102),(R (R u70 Z296 70) u102 102)⟩,⟨(R u87 Z1197 87),(R Z5478 u124 124),(R u87 Z1197 87),(R u87 Z1197 87)⟩,⟨Z2057,(R (R Z7356 u16 16) u80 80),Z2057,Z2057⟩,Z2882⟩,⟨⟨(R u107 Z554 107),Z4658,(R u107 Z554 107),(R u107 Z554 107)⟩,⟨Z1408,(R Z5699 u124 124),Z1408,Z1408⟩,⟨(R u43 Z2252 43),Z7449,(R u43 Z2252 43),(R u43 Z2252 43)⟩,Z3317⟩,⟨⟨(R Z905 u26 26),Z4928,(R Z905 u26 26),(R Z905 u26 26)⟩,⟨Z1585,(R (R (R Z6778 u16 16) u64 64) u80 80),Z1585,Z1585⟩,⟨(R u113 Z2520 113),(R Z7659 u64 64),(R u113 Z2520 113),(R u113 Z2520 113)⟩,Z3581⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3866,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1076,(R (R Z5342 u26 26) u90 90),Z1076,Z1076⟩,⟨Z1879,(R (R Z7305 u16 16) u80 80),Z1879,Z1879⟩,Z2757⟩,⟨⟨(R u87 Z345 87),(R Z4366 u127 127),(R u87 Z345 87),(R u87 Z345 87)⟩,⟨(R u87 Z1231 87),(R (R Z5594 u26 26) u90 90),(R u87 Z1231 87),(R u87 Z1231 87)⟩,⟨Z2082,(R (R Z7375 u16 16) u80 80),Z2082,Z2082⟩,(R u113 Z2928 113)⟩,⟨⟨Z605,(R (R Z4786 u26 26) u90 90),Z605,Z605⟩,⟨(R Z1435 u26 26),(R Z5773 u127 127),(R Z1435 u26 26),(R Z1435 u26 26)⟩,⟨(R u109 Z2320 109),Z7502,(R u109 Z2320 109),(R u109 Z2320 109)⟩,Z3395⟩,⟨⟨(R u87 Z967 87),(R (R Z4979 u26 26) u90 90),(R u87 Z967 87),(R u87 Z967 87)⟩,⟨Z1626,(R Z6817 u64 64),Z1626,Z1626⟩,⟨(R u113 Z2552 113),(R Z7711 u64 64),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3620⟩⟩,⟨⟨⟨Z173,Z3976,Z173,Z173⟩,⟨(R Z1119 u6 6),(R Z5374 u102 102),(R Z1119 u6 6),(R Z1119 u6 6)⟩,⟨(R u109 Z1931 109),(R (R Z7322 u16 16) u80 80),(R u109 Z1931 109),(R u109 Z1931 109)⟩,(R u87 Z2817 87)⟩,⟨⟨Z386,(R (R Z4442 u26 26) u90 90),Z386,Z386⟩,⟨Z1254,(R (R (R Z5614 u26 26) u90 90) u124 124),Z1254,Z1254⟩,⟨(R u106 Z2196 106),(R (R Z7393 u16 16) u80 80),(R u106 Z2196 106),(R u106 Z2196 106)⟩,Z3061⟩,⟨⟨(R u109 (R u78 Z654 78) 109),(R (R Z4828 u26 26) u90 90),(R u109 (R u78 Z654 78) 109),(R u109 (R u78 Z654 78) 109)⟩,⟨Z1489,(R (R Z5870 u124 124) u127 127),Z1489,Z1489⟩,⟨Z2435,(R Z7538 u64 64),Z2435,Z2435⟩,Z3465⟩,⟨⟨Z995,(R (R Z5033 u102 102) u124 124),Z995,Z995⟩,⟨Z1666,Z6852,Z1666,Z1666⟩,⟨(R u113 Z2605 113),Z7776,(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3683⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3719,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1000,Z5199,Z1000,Z1000⟩,⟨(R Z1675 u80 80),(R Z6880 u64 64),(R Z1675 u80 80),(R Z1675 u80 80)⟩,⟨Z2628,Z7784,Z2628,Z2628⟩⟩,⟨⟨Z179,(R (R Z3997 u26 26) u90 90),Z179,Z179⟩,⟨Z1132,Z5383,Z1132,Z1132⟩,⟨(R Z1966 u6 6),(R (R Z7327 u16 16) u80 80),(R Z1966 u6 6),(R Z1966 u6 6)⟩,(R Z2834 u127 127)⟩,⟨⟨(R Z404 u80 80),(R (R Z4452 u26 26) u90 90),(R Z404 u80 80),(R Z404 u80 80)⟩,⟨Z1293,(R (R Z5621 u26 26) u90 90),Z1293,Z1293⟩,⟨(R (R u106 (R Z2204 u105 105) 106) u110 110),Z7401,(R (R u106 (R Z2204 u105 105) 106) u110 110),(R (R u106 (R Z2204 u105 105) 106) u110 110)⟩,(R Z3077 u64 64)⟩,⟨⟨(R u109 Z664 109),(R (R Z4834 u26 26) u90 90),(R u109 Z664 109),(R u109 Z664 109)⟩,⟨Z1499,(R (R Z6248 u16 16) u80 80),Z1499,Z1499⟩,⟨(R (R Z2460 u16 16) u64 64),Z7570,(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,Z3493⟩⟩,⟨⟨⟨Z35,Z3793,Z35,Z35⟩,⟨Z1023,(R (R Z5240 u26 26) u90 90),Z1023,Z1023⟩,⟨(R u107 Z1815 107),Z7142,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R Z2675 u124 124),(R Z7842 u64 64),(R Z2675 u124 124),(R Z2675 u124 124)⟩⟩,⟨⟨(R u70 (R u65 Z227 65) 70),Z4194,(R u70 (R u65 Z227 65) 70),(R u70 (R u65 Z227 65) 70)⟩,⟨(R u87 Z1185 87),(R (R Z5438 u26 26) u90 90),(R u87 Z1185 87),(R u87 Z1185 87)⟩,⟨Z2046,(R (R Z7343 u16 16) u80 80),Z2046,Z2046⟩,Z2869⟩,⟨⟨(R u106 (R u78 Z503 78) 106),(R Z4586 u127 127),(R u106 (R u78 Z503 78) 106),(R u106 (R u78 Z503 78) 106)⟩,⟨Z1388,(R (R (R Z5649 u26 26) u90 90) u127 127),Z1388,Z1388⟩,⟨(R u107 Z2237 107),Z7426,(R u107 Z2237 107),(R u107 Z2237 107)⟩,(R Z3232 u64 64)⟩,⟨⟨Z776,(R (R Z4882 u102 102) u127 127),Z776,Z776⟩,⟨(R u78 Z1553 78),(R (R Z6766 u16 16) u80 80),(R u78 Z1553 78),(R u78 Z1553 78)⟩,⟨(R u113 Z2509 113),(R Z7629 u64 64),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3546⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3833,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1040,(R Z5276 u127 127),Z1040,Z1040⟩,⟨Z1863,(R (R Z7294 u16 16) u80 80),Z1863,Z1863⟩,(R u113 Z2720 113)⟩,⟨⟨(R u87 Z329 87),(R Z4304 u124 124),(R u87 Z329 87),(R u87 Z329 87)⟩,⟨Z1213,(R Z5491 u124 124),Z1213,Z1213⟩,⟨Z2062,(R (R Z7362 u16 16) u80 80),Z2062,Z2062⟩,Z2887⟩,⟨⟨Z565,(R (R Z4728 u124 124) u127 127),Z565,Z565⟩,⟨Z1418,(R Z5716 u127 127),Z1418,Z1418⟩,⟨(R u107 Z2275 107),Z7458,(R u107 Z2275 107),(R u107 Z2275 107)⟩,Z3328⟩,⟨⟨(R Z930 u90 90),Z4943,(R Z930 u90 90),(R Z930 u90 90)⟩,⟨(R u87 Z1600 87),Z6784,(R u87 Z1600 87),(R u87 Z1600 87)⟩,⟨(R u49 Z2525 49),Z7673,(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3595⟩⟩,⟨⟨⟨Z141,Z3876,Z141,Z141⟩,⟨Z1095,(R (R Z5348 u26 26) u90 90),Z1095,Z1095⟩,⟨Z1884,(R (R Z7310 u16 16) u80 80),Z1884,Z1884⟩,(R Z2783 u102 102)⟩,⟨⟨Z360,(R (R Z4426 u26 26) u90 90),Z360,Z360⟩,⟨(R u87 Z1236 87),(R (R (R Z5600 u26 26) u90 90) u102 102),(R u87 Z1236 87),(R u87 Z1236 87)⟩,⟨Z2093,(R (R (R Z7382 u16 16) u64 64) u80 80),Z2093,Z2093⟩,(R (R Z2970 u26 26) u42 42)⟩,⟨⟨(R Z614 u80 80),Z4795,(R Z614 u80 80),(R Z614 u80 80)⟩,⟨(R Z1460 u90 90),Z5807,(R Z1460 u90 90),(R Z1460 u90 90)⟩,⟨(R (R u109 (R Z2328 u105 105) 109) u110 110),Z7508,(R (R u109 (R Z2328 u105 105) 109) u110 110),(R (R u109 (R Z2328 u105 105) 109) u110 110)⟩,Z3418⟩,⟨⟨(R u87 Z979 87),(R (R Z4984 u26 26) u90 90),(R u87 Z979 87),(R u87 Z979 87)⟩,⟨(R (R Z1649 u16 16) u64 64),Z6823,(R (R Z1649 u16 16) u64 64),(R (R Z1649 u16 16) u64 64)⟩,⟨(R u113 Z2557 113),(R Z7740 u64 64),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3639⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3756,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1004,Z5211,Z1004,Z1004⟩,⟨(R u49 (R u1 Z1694 1) 49),(R (R Z7055 u16 16) u80 80),(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨Z2648,Z7791,Z2648,Z2648⟩⟩,⟨⟨Z187,Z4012,Z187,Z187⟩,⟨(R u70 Z1138 70),(R Z5393 u102 102),(R u70 Z1138 70),(R u70 Z1138 70)⟩,⟨Z2006,(R (R (R Z7331 u16 16) u64 64) u80 80),Z2006,Z2006⟩,Z2844⟩,⟨⟨(R u65 Z440 65),(R (R (R Z4458 u26 26) u90 90) u124 124),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R Z1304 u90 90),(R (R (R Z5627 u26 26) u90 90) u102 102),(R Z1304 u90 90),(R Z1304 u90 90)⟩,⟨(R u43 Z2214 43),Z7407,(R u43 Z2214 43),(R u43 Z2214 43)⟩,(R u62 (R u45 Z3115 45) 62)⟩,⟨⟨(R u78 (R u70 Z714 70) 78),(R Z4848 u127 127),(R u78 (R u70 Z714 70) 78),(R u78 (R u70 Z714 70) 78)⟩,⟨Z1514,(R (R Z6276 u16 16) u80 80),Z1514,Z1514⟩,⟨(R (R Z2485 u80 80) u110 110),(R Z7587 u64 64),(R (R Z2485 u80 80) u110 110),(R (R Z2485 u80 80) u110 110)⟩,Z3500⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3800,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1027,(R (R (R Z5246 u26 26) u90 90) u127 127),Z1027,Z1027⟩,⟨(R u107 Z1828 107),(R (R Z7174 u16 16) u80 80),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R Z2679 u124 124),(R Z7847 u64 64),(R Z2679 u124 124),(R Z2679 u124 124)⟩⟩,⟨⟨(R u78 (R u70 Z275 70) 78),(R (R Z4204 u26 26) u90 90),(R u78 (R u70 Z275 70) 78),(R u78 (R u70 Z275 70) 78)⟩,⟨(R u87 Z1189 87),Z5443,(R u87 Z1189 87),(R u87 Z1189 87)⟩,⟨Z2050,(R (R Z7348 u16 16) u80 80),Z2050,Z2050⟩,Z2875⟩,⟨⟨(R u43 Z525 43),Z4608,(R u43 Z525 43),(R u43 Z525 43)⟩,⟨Z1393,(R Z5655 u102 102),Z1393,Z1393⟩,⟨(R u107 (R Z2241 u105 105) 107),Z7431,(R u107 (R Z2241 u105 105) 107),(R u107 (R Z2241 u105 105) 107)⟩,Z3237⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4894,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1573,(R (R Z6770 u16 16) u80 80),Z1573,Z1573⟩,⟨(R u113 Z2513 113),Z7646,(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3557⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3858,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R Z1064 u23 23),(R Z5295 u124 124),(R Z1064 u23 23),(R Z1064 u23 23)⟩,⟨Z1869,(R (R Z7298 u16 16) u80 80),Z1869,Z1869⟩,(R u62 Z2742 62)⟩,⟨⟨Z333,Z4326,Z333,Z333⟩,⟨Z1218,(R (R Z5507 u124 124) u127 127),Z1218,Z1218⟩,⟨Z2066,(R (R Z7366 u16 16) u80 80),Z2066,Z2066⟩,Z2891⟩,⟨⟨(R Z587 u16 16),(R Z4748 u124 124),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1422,(R Z5735 u124 124),Z1422,Z1422⟩,⟨(R u45 Z2301 45),Z7469,(R u45 Z2301 45),(R u45 Z2301 45)⟩,Z3351⟩,⟨⟨(R Z934 u90 90),(R Z4951 u127 127),(R Z934 u90 90),(R Z934 u90 90)⟩,⟨(R u87 Z1606 87),Z6794,(R u87 Z1606 87),(R u87 Z1606 87)⟩,⟨(R u49 Z2529 49),Z7678,(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3608⟩⟩,⟨⟨⟨Z160,Z3880,Z160,Z160⟩,⟨Z1100,(R Z5355 u102 102),Z1100,Z1100⟩,⟨Z1888,(R (R Z7315 u16 16) u80 80),Z1888,Z1888⟩,Z2787⟩,⟨⟨(R (R Z375 u6 6) u16 16),(R (R Z4431 u26 26) u90 90),(R (R Z375 u6 6) u16 16),(R (R Z375 u6 6) u16 16)⟩,⟨Z1241,(R (R (R Z5605 u26 26) u90 90) u124 124),Z1241,Z1241⟩,⟨(R Z2098 u102 102),(R (R Z7386 u16 16) u80 80),(R Z2098 u102 102),(R Z2098 u102 102)⟩,(R u43 Z3009 43)⟩,⟨⟨Z618,Z4802,Z618,Z618⟩,⟨(R Z1464 u124 124),(R Z5828 u102 102),(R Z1464 u124 124),(R Z1464 u124 124)⟩,⟨(R u45 (R u43 Z2383 43) 45),Z7525,(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,Z3436⟩,⟨⟨Z986,(R (R (R Z4990 u26 26) u90 90) u127 127),Z986,Z986⟩,⟨Z1653,Z6839,Z1653,Z1653⟩,⟨(R u49 Z2579 49),(R Z7758 u64 64),(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3656⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3761,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1008,Z5218,Z1008,Z1008⟩,⟨Z1731,(R (R Z7059 u16 16) u80 80),Z1731,Z1731⟩,⟨Z2652,Z7823,Z2652,Z2652⟩⟩,⟨⟨Z191,(R Z4048 u127 127),Z191,Z191⟩,⟨(R u87 Z1176 87),(R Z5412 u124 124),(R u87 Z1176 87),(R u87 Z1176 87)⟩,⟨Z2021,(R (R Z7335 u16 16) u80 80),Z2021,Z2021⟩,Z2852⟩,⟨⟨(R (R Z480 u14 14) u26 26),(R (R (R Z4468 u26 26) u90 90) u127 127),(R (R Z480 u14 14) u26 26),(R (R Z480 u14 14) u26 26)⟩,⟨Z1361,(R (R Z5633 u26 26) u90 90),Z1361,Z1361⟩,⟨(R u43 Z2222 43),Z7414,(R u43 Z2222 43),(R u43 Z2222 43)⟩,(R (R Z3153 u126 126) u127 127)⟩,⟨⟨(R Z747 u16 16),(R Z4865 u124 124),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1519,(R (R (R Z6292 u16 16) u64 64) u80 80),Z1519,Z1519⟩,⟨(R u49 Z2492 49),Z7600,(R u49 Z2492 49),(R u49 Z2492 49)⟩,Z3517⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3818,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1031,(R Z5257 u127 127),Z1031,Z1031⟩,⟨Z1849,(R (R Z7178 u16 16) u80 80),Z1849,Z1849⟩,(R u49 Z2688 49)⟩,⟨⟨(R u70 Z285 70),Z4240,(R u70 Z285 70),(R u70 Z285 70)⟩,⟨(R u87 Z1193 87),(R Z5461 u124 124),(R u87 Z1193 87),(R u87 Z1193 87)⟩,⟨Z2054,(R (R Z7353 u16 16) u80 80),Z2054,Z2054⟩,Z2879⟩,⟨⟨(R u107 Z547 107),(R Z4632 u102 102),(R u107 Z547 107),(R u107 Z547 107)⟩,⟨Z1400,Z5676,Z1400,Z1400⟩,⟨(R u43 Z2249 43),Z7445,(R u43 Z2249 43),(R u43 Z2249 43)⟩,(R (R (R Z3313 u124 124) u126 126) u127 127)⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4921,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1579,(R (R Z6774 u16 16) u80 80),Z1579,Z1579⟩,⟨(R u113 Z2517 113),Z7654,(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3572⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3862,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u87 Z1070 87),(R (R Z5314 u26 26) u90 90),(R u87 Z1070 87),(R u87 Z1070 87)⟩,⟨Z1875,(R (R Z7302 u16 16) u80 80),Z1875,Z1875⟩,Z2750⟩,⟨⟨(R u87 Z340 87),Z4354,(R u87 Z340 87),(R u87 Z340 87)⟩,⟨(R Z1225 u23 23),(R (R (R Z5590 u26 26) u90 90) u102 102),(R Z1225 u23 23),(R Z1225 u23 23)⟩,⟨Z2072,(R (R Z7371 u16 16) u80 80),Z2072,Z2072⟩,Z2916⟩,⟨⟨(R Z591 u16 16),Z4774,(R Z591 u16 16),(R Z591 u16 16)⟩,⟨Z1432,(R Z5761 u102 102),Z1432,Z1432⟩,⟨(R u45 Z2310 45),(R Z7485 u64 64),(R u45 Z2310 45),(R u45 Z2310 45)⟩,Z3384⟩,⟨⟨(R Z959 u23 23),Z4957,(R Z959 u23 23),(R Z959 u23 23)⟩,⟨(R u87 Z1615 87),Z6802,(R u87 Z1615 87),(R u87 Z1615 87)⟩,⟨(R u113 Z2549 113),(R Z7684 u64 64),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3616⟩⟩,⟨⟨⟨Z164,Z3884,Z164,Z164⟩,⟨Z1108,(R Z5370 u124 124),Z1108,Z1108⟩,⟨(R u45 Z1898 45),(R (R (R Z7319 u16 16) u64 64) u80 80),(R u45 Z1898 45),(R u45 Z1898 45)⟩,(R Z2809 u23 23)⟩,⟨⟨(R u70 Z380 70),(R (R (R Z4437 u26 26) u90 90) u102 102),(R u70 Z380 70),(R u70 Z380 70)⟩,⟨Z1246,(R (R Z5610 u26 26) u90 90),Z1246,Z1246⟩,⟨(R u45 (R u43 Z2113 43) 45),(R (R Z7390 u16 16) u80 80),(R u45 (R u43 Z2113 43) 45),(R u45 (R u43 Z2113 43) 45)⟩,(R u107 Z3041 107)⟩,⟨⟨(R u109 (R u78 Z648 78) 109),(R Z4812 u127 127),(R u109 (R u78 Z648 78) 109),(R u109 (R u78 Z648 78) 109)⟩,⟨Z1468,Z5843,Z1468,Z1468⟩,⟨(R u109 (R u107 Z2409 107) 109),Z7534,(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,Z3462⟩,⟨⟨Z992,Z5003,Z992,Z992⟩,⟨Z1660,Z6849,Z1660,Z1660⟩,⟨(R u113 Z2602 113),Z7772,(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3675⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3765,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1018,(R (R Z5236 u26 26) u90 90),Z1018,Z1018⟩,⟨(R u106 Z1771 106),(R (R Z7064 u16 16) u80 80),(R u106 Z1771 106),(R u106 Z1771 106)⟩,⟨Z2661,(R Z7836 u64 64),Z2661,Z2661⟩⟩,⟨⟨(R u1 Z206 1),(R (R Z4070 u26 26) u90 90),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R u87 Z1180 87),(R (R Z5433 u26 26) u90 90),(R u87 Z1180 87),(R u87 Z1180 87)⟩,⟨Z2032,(R (R Z7339 u16 16) u80 80),Z2032,Z2032⟩,(R Z2864 u64 64)⟩,⟨⟨(R u106 (R u78 Z492 78) 106),Z4556,(R u106 (R u78 Z492 78) 106),(R u106 (R u78 Z492 78) 106)⟩,⟨Z1383,(R (R Z5643 u26 26) u90 90),Z1383,Z1383⟩,⟨(R u107 Z2227 107),(R Z7422 u64 64),(R u107 Z2227 107),(R u107 Z2227 107)⟩,(R (R u62 Z3180 62) u64 64)⟩,⟨⟨(R Z772 u80 80),(R Z4873 u124 124),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u62 Z1534 62),Z6739,(R u62 Z1534 62),(R u62 Z1534 62)⟩,⟨(R u49 Z2505 49),(R Z7611 u64 64),(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3524⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3826,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z1035,Z5264,Z1035,Z1035⟩,⟨Z1858,(R (R Z7182 u16 16) u80 80),Z1858,Z1858⟩,(R u113 Z2713 113)⟩,⟨⟨Z300,(R (R Z4264 u26 26) u90 90),Z300,Z300⟩,⟨(R u87 Z1198 87),(R Z5481 u102 102),(R u87 Z1198 87),(R u87 Z1198 87)⟩,⟨Z2058,(R (R Z7357 u16 16) u80 80),Z2058,Z2058⟩,Z2883⟩,⟨⟨(R u107 Z556 107),(R Z4670 u127 127),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1410,(R Z5701 u127 127),Z1410,Z1410⟩,⟨(R u107 (R u106 Z2269 106) 107),Z7453,(R u107 (R u106 Z2269 106) 107),(R u107 (R u106 Z2269 106) 107)⟩,Z3319⟩,⟨⟨Z906,Z4932,Z906,Z906⟩,⟨Z1588,Z6779,Z1588,Z1588⟩,⟨(R u113 Z2521 113),Z7663,(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3582⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3868,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1077,(R (R Z5343 u26 26) u90 90),Z1077,Z1077⟩,⟨Z1880,(R (R (R Z7306 u16 16) u64 64) u80 80),Z1880,Z1880⟩,Z2764⟩,⟨⟨(R u87 Z346 87),(R Z4368 u127 127),(R u87 Z346 87),(R u87 Z346 87)⟩,⟨(R u87 Z1232 87),(R (R (R Z5595 u26 26) u90 90) u124 124),(R u87 Z1232 87),(R u87 Z1232 87)⟩,⟨Z2083,(R (R (R Z7376 u16 16) u64 64) u80 80),Z2083,Z2083⟩,(R u113 Z2937 113)⟩,⟨⟨Z607,Z4789,Z607,Z607⟩,⟨Z1444,(R Z5785 u127 127),Z1444,Z1444⟩,⟨(R u109 Z2321 109),Z7503,(R u109 Z2321 109),(R u109 Z2321 109)⟩,Z3397⟩,⟨⟨(R u87 Z968 87),(R (R Z4980 u26 26) u90 90),(R u87 Z968 87),(R u87 Z968 87)⟩,⟨Z1627,Z6819,Z1627,Z1627⟩,⟨(R u113 Z2553 113),(R Z7722 u64 64),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3632⟩⟩,⟨⟨⟨Z174,Z3984,Z174,Z174⟩,⟨(R u70 Z1124 70),Z5377,(R u70 Z1124 70),(R u70 Z1124 70)⟩,⟨(R Z1939 u102 102),(R (R Z7323 u16 16) u80 80),(R Z1939 u102 102),(R Z1939 u102 102)⟩,(R u87 Z2820 87)⟩,⟨⟨(R u70 Z391 70),(R (R Z4444 u26 26) u90 90),(R u70 Z391 70),(R u70 Z391 70)⟩,⟨(R Z1275 u26 26),(R (R (R Z5616 u26 26) u90 90) u127 127),(R Z1275 u26 26),(R Z1275 u26 26)⟩,⟨(R u106 Z2197 106),(R (R (R Z7394 u16 16) u64 64) u80 80),(R u106 Z2197 106),(R u106 Z2197 106)⟩,Z3067⟩,⟨⟨(R u109 Z657 109),(R (R Z4829 u26 26) u90 90),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1490,(R (R Z6172 u16 16) u80 80),Z1490,Z1490⟩,⟨(R Z2456 u64 64),Z7552,(R Z2456 u64 64),(R Z2456 u64 64)⟩,Z3467⟩,⟨⟨Z996,(R Z5048 u124 124),Z996,Z996⟩,⟨Z1669,Z6853,Z1669,Z1669⟩,⟨(R u113 Z2614 113),Z7777,(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3684⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26611 ok26611)
