import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1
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
private def s39727 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3195173) (lf 1153051260938453072) (lf 57349)) (node (lf 10994736881380117200906) (lf 8265006123018195828766) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 15503777927) (lf 140753059438696) (lf 15503777927) (lf 15503777927)) (node (lf 7315693605) (lf 140751448309840) (lf 7315693605) (lf 7315693605))) (node (node (lf 13490135177) (lf 3473761) (lf 13490135177) (lf 13490135177)) (node (lf 1450157) (lf 116560447045686) (lf 1450157) (lf 1450157)) (node (lf 114912858300615) (lf 7674701293364533772296) (lf 114912858300615) (lf 114912858300615)) (node (lf 62129722466349) (lf 8781713118765142343716) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 10268893319) (lf 927848737165393964) (lf 10268893319) (lf 10268893319)) (node (lf 9076653869361651925142) (lf 123158724870216) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 9002984002601856041108) (lf 7674584206371291693076) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 141303419347153) (lf 801737494722134064) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 8191210140077751713934) (lf 7084261376612771282968) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 105015911309471) (lf 1004396186398179364) (lf 105015911309471) (lf 105015911309471)) (node (lf 1728667) (lf 855775199403425830) (lf 1728667) (lf 1728667)) (node (lf 17114816699) (lf 936849882932019256) (lf 17114816699) (lf 17114816699)))) (node (node (node (lf 1597579) (lf 3178801) (lf 1597579) (lf 1597579)) (node (lf 33538393350181) (lf 123155906297886) (lf 33538393350181) (lf 33538393350181)) (node (lf 119311039013061) (lf 801728703729385480) (lf 119311039013061) (lf 119311039013061)) (node (lf 7047274535) (lf 7674611236765148987428) (lf 7047274535) (lf 7047274535))) (node (node (lf 1679533) (lf 3309933) (lf 1679533) (lf 1679533)) (node (lf 133603213598867) (lf 8855355991966666555450) (lf 133603213598867) (lf 133603213598867)) (node (lf 62127843434573) (lf 801728704132038670) (lf 62127843434573) (lf 62127843434573)) (node (lf 1080994217999302828) (lf 1044926379994873894) (lf 1080994217999302828) (lf 1080994217999302828))) (node (node (lf 84122774184073) (lf 878307492936286266) (lf 84122774184073) (lf 84122774184073)) (node (lf 1581241) (lf 123159127523406) (lf 1581241) (lf 1581241)) (node (lf 1728711) (lf 8707655917696434176020) (lf 1728711) (lf 1728711)) (node (lf 16846332147) (lf 140749300006960) (lf 16846332147) (lf 16846332147))) (node (node (lf 1466531) (lf 7379535382582227583000) (lf 1466531) (lf 1466531)) (node (lf 11806208975238779568176) (lf 950356289807319082) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 778319) (lf 828759099197292592) (lf 778319) (lf 778319)) (node (lf 140204578824383) (lf 882809985133166652) (lf 140204578824383) (lf 140204578824383)))) (node (node (node (lf 1351813) (lf 3440961) (lf 1351813) (lf 1351813)) (node (lf 11879669927) (lf 112161729380396) (lf 11879669927) (lf 11879669927)) (node (lf 15772262603) (lf 1153011673687425032) (lf 15772262603) (lf 15772262603)) (node (lf 1621353597059760200) (lf 801730897652367396) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 3288457225) (lf 3416479) (lf 3288457225) (lf 3288457225)) (node (lf 4094107685) (lf 7822320312737077985344) (lf 4094107685) (lf 4094107685)) (node (lf 7583965257) (lf 792711603769704462) (lf 7583965257) (lf 7583965257)) (node (lf 17114718443) (lf 8781442906086034505770) (lf 17114718443) (lf 17114718443))) (node (node (lf 1269787) (lf 1144019869408149568) (lf 1269787) (lf 1269787)) (node (lf 855786745484361882) (lf 1004399483054063624) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 5973286937) (lf 855765297222090772) (lf 5973286937) (lf 5973286937)) (node (lf 2023655) (lf 8781695110963702595632) (lf 2023655) (lf 2023655))) (node (node (lf 15503646887) (lf 7600977376260437671960) (lf 15503646887) (lf 15503646887)) (node (lf 1153027620231053472) (lf 950373882396278832) (lf 1153027620231053472) (lf 1153027620231053472)) (node (lf 141302345441441) (lf 1098976176351641650) (lf 141302345441441) (lf 141302345441441)) (node (lf 3162371) (lf 140751447654460) (lf 3162371) (lf 3162371)))) (node (node (node (lf 10134610055) (lf 3408207) (lf 10134610055) (lf 10134610055)) (node (lf 12819161231) (lf 9371783759039157452854) (lf 12819161231) (lf 12819161231)) (node (lf 130306155323589) (lf 9002803816279254106120) (lf 130306155323589) (lf 130306155323589)) (node (lf 1908937) (lf 1098968476816998436) (lf 1908937) (lf 1908937))) (node (node (lf 46730922074131) (lf 1144021517937393688) (lf 46730922074131) (lf 46730922074131)) (node (lf 31339772698647) (lf 8855446067257749012544) (lf 31339772698647) (lf 31339772698647)) (node (lf 1080987069898653896) (lf 1153049057485979662) (lf 1080987069898653896) (lf 1080987069898653896)) (node (lf 13577312605488510795824) (lf 1098971775351881770) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 14832378005) (lf 13825761358) (lf 14832378005) (lf 14832378005)) (node (lf 69823350956063) (lf 122607493185586) (lf 69823350956063) (lf 69823350956063)) (node (lf 1007699) (lf 1153055654958497812) (lf 1007699) (lf 1007699)) (node (lf 17248887001) (lf 936846584397135922) (lf 17248887001) (lf 17248887001))) (node (node (lf 15637880997) (lf 6863008537417445982238) (lf 15637880997) (lf 15637880997)) (node (lf 125908377215173) (lf 129757338239036) (lf 125908377215173) (lf 125908377215173)) (node (lf 1925351) (lf 17181179964) (lf 1925351) (lf 1925351)) (node (lf 3440913) (lf 8707908142365311565886) (lf 3440913) (lf 3440913))))) (node (node (node (node (lf 548875) (lf 3162407) (lf 1153051262549065832) (lf 548875)) (node (lf 102815948431499) (lf 7822320294045380313118) (lf 102815948431499) (lf 102815948431499)) (node (lf 44535120437257) (lf 140753462091886) (lf 44535120437257) (lf 44535120437257)) (node (lf 16443580645) (lf 1071986464424575084) (lf 16443580645) (lf 16443580645))) (node (node (lf 1171595) (lf 3162467) (lf 1171595) (lf 1171595)) (node (lf 1974449) (lf 139650191573046) (lf 1974449) (lf 1974449)) (node (lf 114912858267791) (lf 1153029265873731592) (lf 114912858267791) (lf 114912858267791)) (node (lf 132507057873101) (lf 1153055656032239652) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 10671546503) (lf 1144021519279570988) (lf 10671546503) (lf 10671546503)) (node (lf 1515577) (lf 8265069198701746569292) (lf 1515577) (lf 1515577)) (node (lf 974937) (lf 747678906030800916) (lf 974937) (lf 974937)) (node (lf 132506789224625) (lf 7010591507102250238000) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 106113677910169) (lf 8264852997332330070040) (lf 106113677910169) (lf 106113677910169)) (node (lf 140200551866527) (lf 116009483075620) (lf 140200551866527) (lf 140200551866527)) (node (lf 9224371956932425629850) (lf 792727003643379754) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 2089087) (lf 1098979471933276216) (lf 2089087) (lf 2089087)))) (node (node (node (lf 1089541) (lf 3506485) (lf 1089541) (lf 1089541)) (node (lf 11068532859376786292772) (lf 139648580960286) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 128106595131529) (lf 936836692550746120) (lf 128106595131529) (lf 128106595131529)) (node (lf 16040927463) (lf 1153014974101405732) (lf 16040927463) (lf 16040927463))) (node (node (lf 2080497671) (lf 3244399) (lf 2080497671) (lf 2080497671)) (node (lf 1089973376418857106) (lf 8855364999165921312826) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 5436465225) (lf 1044923084010487822) (lf 5436465225) (lf 5436465225)) (node (lf 110621361578709332567834702) (lf 140748628918310) (lf 110621361578709332567834702) (lf 110621361578709332567834702))) (node (node (lf 88520954912905) (lf 1080971125435793466) (lf 88520954912905) (lf 88520954912905)) (node (lf 34638710399027) (lf 123159530176596) (lf 34638710399027) (lf 34638710399027)) (node (lf 2023647) (lf 801722101559345172) (lf 2023647) (lf 2023647)) (node (lf 16846315699) (lf 8781505959779352690736) (lf 16846315699) (lf 16846315699))) (node (node (lf 15369281669) (lf 8855274908481676066840) (lf 15369281669) (lf 15369281669)) (node (lf 1441187618913452080) (lf 116009885728810) (lf 1441187618913452080) (lf 1441187618913452080)) (node (lf 1827023) (lf 936845490254381104) (lf 1827023) (lf 1827023)) (node (lf 9445881521099197104318) (lf 1098982770468175932) (lf 9445881521099197104318) (lf 9445881521099197104318)))) (node (node (node (lf 13221798021) (lf 3547567) (lf 13221798021) (lf 13221798021)) (node (lf 12819243175) (lf 116559775957036) (lf 12819243175) (lf 12819243175)) (node (lf 8634004080183119200394) (lf 6494019600652427411464) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 16175145191) (lf 1153019372147982372) (lf 16175145191) (lf 16175145191))) (node (node (lf 149536802717704) (lf 3441023) (lf 149536802717704) (lf 149536802717704)) (node (lf 7852204069) (lf 7600977398250670227520) (lf 7852204069) (lf 7852204069)) (node (lf 132505178595533) (lf 828740400788733966) (lf 132505178595533) (lf 132505178595533)) (node (lf 9372026984762366017742) (lf 801734196187250730) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 1302683) (lf 1008916280780783688) (lf 1302683) (lf 1302683)) (node (lf 1126002723126591642) (lf 140751649439752) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 14564368537) (lf 1062930883168141332) (lf 14564368537) (lf 14564368537)) (node (lf 17114783975) (lf 9003074054247129382960) (lf 17114783975) (lf 17114783975))) (node (node (lf 11208532105) (lf 9371864807339775852568) (lf 11208532105) (lf 11208532105)) (node (lf 565315) (lf 1062965522348212272) (lf 565315) (lf 565315)) (node (lf 9445746397716005191840) (lf 882806692772347960) (lf 9445746397716005191840) (lf 9445746397716005191840)) (node (lf 3293443) (lf 140753058463804) (lf 3293443) (lf 3293443)))) (node (node (node (lf 13356032135) (lf 3375445) (lf 13356032135) (lf 13356032135)) (node (lf 855780697633505422) (lf 8265006136212335362102) (lf 855780697633505422) (lf 855780697633505422)) (node (lf 130306960629957) (lf 828737102253850632) (lf 130306960629957) (lf 130306960629957)) (node (lf 7181262891) (lf 1153025969217847332) (lf 7181262891) (lf 7181262891))) (node (node (lf 14295408787) (lf 837759151492251678) (lf 14295408787) (lf 14295408787)) (node (lf 93694038668630720082395158) (lf 9372026958916594040896) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 1990867) (lf 801728704534691860) (lf 1990867) (lf 1990867)) (node (lf 141303419363565) (lf 8560172049193664806954) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 1302559) (lf 14228676692) (lf 1302559) (lf 1302559)) (node (lf 69823216672799) (lf 116011631378500) (lf 69823216672799) (lf 69823216672799)) (node (lf 1007643) (lf 828752502127525924) (lf 1007643) (lf 1007643)) (node (lf 1153056760913527000) (lf 140749434224690) (lf 1153056760913527000) (lf 1153056760913527000))) (node (node (lf 15637815433) (lf 100066161770526) (lf 15637815433) (lf 15637815433)) (node (lf 8412670172896167502018) (lf 17181696060) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1990891) (lf 1062953976402378814) (lf 1990891) (lf 1990891)) (node (lf 3408153) (lf 1153051259730493502) (lf 3408153) (lf 3408153))))) (node (node (node (node (lf 1335429) (lf 3326247) (lf 1335429) (lf 1335429)) (node (lf 8633913990596238000266) (lf 8855355976573503766558) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 99135754527527676485877828) (lf 7674485120582419595272) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 15906676933) (lf 140753864228980) (lf 15906676933) (lf 15906676933))) (node (node (lf 11476787339) (lf 3178857) (lf 11476787339) (lf 11476787339)) (node (lf 132504104607917) (lf 8855301948771138011194) (lf 132504104607917) (lf 132504104607917)) (node (lf 8781650092566125297862) (lf 9002947931467330224136) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 132507057823917) (lf 7674638259462424887334) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 1253401) (lf 900827140072210486) (lf 1253401) (lf 1253401)) (node (lf 4362543129) (lf 8855446073854818779212) (lf 4362543129) (lf 4362543129)) (node (lf 581655) (lf 6789167512429386874900) (lf 581655) (lf 581655)) (node (lf 8892402629997261095088) (lf 1153022671488221232) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 1008911880453079192) (lf 8264916047727113371672) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 17114325151) (lf 1062965521542905892) (lf 17114325151) (lf 17114325151)) (node (lf 6241820749) (lf 855777398426681386) (lf 6241820749) (lf 6241820749)) (node (lf 14093884494345342271550) (lf 7674728341350577111096) (lf 14093884494345342271550) (lf 14093884494345342271550)))) (node (node (node (lf 2483200005) (lf 3522871) (lf 2483200005) (lf 2483200005)) (node (lf 11611234469) (lf 105564659515436) (lf 11611234469) (lf 11611234469)) (node (lf 8560226109437932765320) (lf 140748226887688) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 16040911015) (lf 7231916400593078714404) (lf 16040911015) (lf 16040911015))) (node (node (lf 10671480971) (lf 3482023) (lf 10671480971) (lf 10671480971)) (node (lf 3825623061) (lf 116560715481146) (lf 3825623061) (lf 3825623061)) (node (lf 53331750395977) (lf 6272631653468280750094) (lf 53331750395977) (lf 53331750395977)) (node (lf 132507192090831) (lf 8781713119864653971494) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 119307817394313) (lf 1144021520219095098) (lf 119307817394313) (lf 119307817394313)) (node (lf 94905178124558541550665754) (lf 139652204838996) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 2023575) (lf 9002812830075578630164) (lf 2023575) (lf 2023575)) (node (lf 16443662549) (lf 8707746005082144538672) (lf 16443662549) (lf 16443662549))) (node (node (lf 1324114369164140578) (lf 7600923333064909127704) (lf 1324114369164140578) (lf 1324114369164140578)) (node (lf 141300197744817) (lf 1062965521945559082) (lf 141300197744817) (lf 141300197744817)) (node (lf 12986944728738600517712) (lf 1098975076840013872) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 17249067233) (lf 1062957271447273532) (lf 17249067233) (lf 17249067233)))) (node (node (node (lf 2617319431) (lf 3342661) (lf 2617319431) (lf 2617319431)) (node (lf 16040583345) (lf 7084387493895012302902) (lf 16040583345) (lf 16040583345)) (node (lf 12249052440094493458500) (lf 8560054936911655288840) (lf 12249052440094493458500) (lf 12249052440094493458500)) (node (lf 16175145189) (lf 9002839860469435924516) (lf 16175145189) (lf 16175145189))) (node (node (lf 149538950479880) (lf 1597475) (lf 149538950479880) (lf 149538950479880)) (node (lf 7852236821) (lf 9371864829330008408128) (lf 7852236821) (lf 7852236821)) (node (lf 123709085556937) (lf 1062927584633257998) (lf 123709085556937) (lf 123709085556937)) (node (lf 62129856946225) (lf 8707691958588081111082) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 10671579283) (lf 1144024269602144328) (lf 10671579283) (lf 10671579283)) (node (lf 4362575917) (lf 950352989795991572) (lf 4362575917) (lf 4362575917)) (node (lf 1777865) (lf 7674728321559367811092) (lf 1777865) (lf 1777865)) (node (lf 16577896681) (lf 828760191998033970) (lf 16577896681) (lf 16577896681))) (node (node (lf 15637815463) (lf 116558433779736) (lf 15637815463) (lf 15637815463)) (node (lf 1613893) (lf 140752455073840) (lf 1613893) (lf 1613893)) (node (lf 876647) (lf 140749837697080) (lf 876647) (lf 876647)) (node (lf 3178761) (lf 140753461166140) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1677795333) (lf 3424599) (lf 1677795333) (lf 1677795333)) (node (lf 1071961176731336846) (lf 109963377180726) (lf 1071961176731336846) (lf 1071961176731336846)) (node (lf 8707854109071898132676) (lf 882780298319200264) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 15906726059) (lf 1153029267752779812) (lf 15906726059) (lf 15906726059))) (node (node (lf 14295408773) (lf 900827138461597726) (lf 14295408773) (lf 14295408773)) (node (lf 93696104730989123407757334) (lf 8855355999663247949896) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 102762974726248130400632900) (lf 936836693356052500) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 132507192074449) (lf 8707800044979138199594) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 10551960982613777367054) (lf 15033983072) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 140200686117051) (lf 127558315409512) (lf 140200686117051) (lf 140200686117051)) (node (lf 1810635) (lf 936838893184614436) (lf 1810635) (lf 1810635)) (node (lf 1153056760108089528) (lf 8707800049377184710706) (lf 1153056760108089528) (lf 1153056760108089528))) (node (node (lf 1044931881714614408) (lf 7527109338470707314718) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 8412670172895966150788) (lf 1044951125986181200) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1990819) (lf 936856485370658884) (lf 1990819) (lf 1990819)) (node (lf 3522841) (lf 8707908145663846449220) (lf 3522841) (lf 3522841))))) (node (node (node (node (lf 1335431) (lf 3309867) (lf 1335431) (lf 1335431)) (node (lf 59926672416811) (lf 9371873817837565493278) (lf 59926672416811) (lf 59926672416811)) (node (lf 114912455614661) (lf 7674512142180183867400) (lf 114912455614661) (lf 114912455614661)) (node (lf 15369543845) (lf 6494019616045590200356) (lf 15369543845) (lf 15369543845))) (node (node (lf 1417355) (lf 3342697) (lf 1417355) (lf 1417355)) (node (lf 7718002739) (lf 8855337977568157040698) (lf 7718002739) (lf 7718002739)) (node (lf 8781650092016033906830) (lf 1153051256106614792) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 1080994218402152620) (lf 828753594928267302) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 10330573028832560988180) (lf 13087719478) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 12416639129) (lf 139651667968076) (lf 12416639129) (lf 12416639129)) (node (lf 1827033) (lf 6567833605142233874452) (lf 1827033) (lf 1827033)) (node (lf 1990771) (lf 1044931877553012784) (lf 1990771) (lf 1990771))) (node (node (lf 417827) (lf 7379517368183718068248) (lf 417827) (lf 417827)) (node (lf 35738356260913) (lf 950352991003951142) (lf 35738356260913) (lf 35738356260913)) (node (lf 14832804045) (lf 1062942981286101034) (lf 14832804045) (lf 14832804045)) (node (lf 141304358985919) (lf 1153035866164822072) (lf 141304358985919) (lf 141304358985919)))) (node (node (node (lf 10000343173) (lf 3195197) (lf 10000343173) (lf 10000343173)) (node (lf 130304007577765) (lf 109962706092076) (lf 130304007577765) (lf 130304007577765)) (node (lf 1663051) (lf 7231862342004387381256) (lf 1663051) (lf 1663051)) (node (lf 1908841) (lf 8781442902787499622436) (lf 1908841) (lf 1908841))) (node (node (lf 113810124955783) (lf 3252619) (lf 113810124955783) (lf 113810124955783)) (node (lf 7852236851) (lf 9371954898024021098554) (lf 7852236851) (lf 7852236851)) (node (lf 6510223437) (lf 747675607495917582) (lf 6510223437) (lf 6510223437)) (node (lf 16175194343) (lf 7231916403891613597738) (lf 16175194343) (lf 16175194343))) (node (node (lf 7969822190145161576596) (lf 1008913531800387648) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 105015911211163) (lf 139654083887216) (lf 105015911211163) (lf 105015911211163)) (node (lf 5973385289) (lf 7231952420594004721684) (lf 5973385289) (lf 5973385289)) (node (lf 8523800691) (lf 8781587024572645507120) (lf 8523800691) (lf 8523800691))) (node (node (lf 1368199) (lf 7600959361861928157208) (lf 1368199) (lf 1368199)) (node (lf 141300197695649) (lf 116010288382000) (lf 141300197695649) (lf 141300197695649)) (node (lf 1585320401457315920) (lf 855781796473192498) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 17248952545) (lf 1044949469739221052) (lf 17248952545) (lf 17248952545)))) (node (node (node (lf 9597689991) (lf 3391821) (lf 9597689991) (lf 9597689991)) (node (lf 16040419495) (lf 7822257256844736544822) (lf 16040419495) (lf 16040419495)) (node (lf 14027432139) (lf 7231916385199915925512) (lf 14027432139) (lf 14027432139)) (node (lf 15638241481) (lf 936838887815741476) (lf 15638241481) (lf 15638241481))) (node (node (lf 12013723795) (lf 1008913529116033048) (lf 12013723795) (lf 12013723795)) (node (lf 34638441930803) (lf 113262583201856) (lf 34638441930803) (lf 34638441930803)) (node (lf 1008921229322191048) (lf 1153029266276384782) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 62129722695761) (lf 936842186350624810) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 12550627467) (lf 13691805772) (lf 12550627467) (lf 12550627467)) (node (lf 35738356244511) (lf 122606553661476) (lf 35738356244511) (lf 35738356244511)) (node (lf 1007709) (lf 1153049057888632852) (lf 1007709) (lf 1007709)) (node (lf 17248985305) (lf 9002839868166017318962) (lf 17248985305) (lf 17248985305))) (node (node (lf 12416589989) (lf 9371954879332323426328) (lf 12416589989) (lf 12416589989)) (node (lf 97926681115943859833552900) (lf 122609505796156) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1925349) (lf 127554087092284) (lf 1925349) (lf 1925349)) (node (lf 3326217) (lf 8560226103384309628990) (lf 3326217) (lf 3326217)))) (node (node (node (lf 110511187370119) (lf 3318163) (lf 110511187370119) (lf 110511187370119)) (node (lf 62126769446957) (lf 8265069186607118663734) (lf 62126769446957) (lf 62126769446957)) (node (lf 100948774286038799349235726) (lf 1071931485487333384) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 16846250155) (lf 9002947946860493013028) (lf 16846250155) (lf 16846250155))) (node (node (lf 3691192343) (lf 10940039198) (lf 3691192343) (lf 3691192343)) (node (lf 135802102669491) (lf 9371873840927309676616) (lf 135802102669491) (lf 135802102669491)) (node (lf 134704470204565) (lf 6567779561946705330196) (lf 134704470204565) (lf 134704470204565)) (node (lf 132507191877809) (lf 8781713122063677227050) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 8191075032088930599054) (lf 1144046259834699888) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 12953575583) (lf 134155385176180) (lf 12953575583) (lf 12953575583)) (node (lf 2056415) (lf 1098968479770247204) (lf 2056415) (lf 2056415)) (node (lf 8523833451) (lf 9003074055346641010738) (lf 8523833451) (lf 8523833451))) (node (node (lf 1400875) (lf 9371783745845017919518) (lf 1400875) (lf 1400875)) (node (lf 15503794375) (lf 140752455336016) (lf 15503794375) (lf 15503794375)) (node (lf 7852597349) (lf 1044949473497514064) (lf 7852597349) (lf 7852597349)) (node (lf 3473695) (lf 9003056057440805912656) (lf 3473695) (lf 3473695)))))) (node (node (node (node (node (lf 90117) (lf 3227941) (lf 1153052360450097232) (lf 90117)) (node (lf 12550774955) (lf 8855301933377975222302) (lf 12550774955) (lf 12550774955)) (node (lf 8486430125394151096454) (lf 1071986467847127148) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 7852564549) (lf 1062977066146562152) (lf 7852564549) (lf 7852564549))) (node (node (lf 900803497552822404) (lf 3490145) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 12953460909) (lf 123157516910646) (lf 12953460909) (lf 12953460909)) (node (lf 131405666967755) (lf 8560145008904202862600) (lf 131405666967755) (lf 131405666967755)) (node (lf 13429734148749317144620) (lf 9003074047650059616292) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 12282175639) (lf 1080971124496269356) (lf 12282175639) (lf 12282175639)) (node (lf 9076626847213796245654) (lf 131954818023496) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 9003002017000365523092) (lf 8707601874500905631764) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 141303419347121) (lf 7674647272159237783600) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 10805829785) (lf 7379409281792660979736) (lf 10805829785) (lf 10805829785)) (node (lf 140200551866551) (lf 950356289404665892) (lf 140200551866551) (lf 140200551866551)) (node (lf 2056395) (lf 936839992696242214) (lf 2056395) (lf 2056395)) (node (lf 16846315707) (lf 1044936275599523896) (lf 16846315707) (lf 16846315707)))) (node (node (node (lf 1335443) (lf 3211569) (lf 1335443) (lf 1335443)) (node (lf 59926672416805) (lf 9371954882630858309662) (lf 59926672416805) (lf 59926672416805)) (node (lf 128107132035269) (lf 87970057519112) (lf 128107132035269) (lf 128107132035269)) (node (lf 7449927719) (lf 8560054952304818077732) (lf 7449927719) (lf 7449927719))) (node (node (lf 112161729888388) (lf 3342701) (lf 112161729888388) (lf 112161729888388)) (node (lf 837769598262853778) (lf 112162668904506) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 5436465229) (lf 828750301896310798) (lf 5436465229) (lf 5436465229)) (node (lf 1957999) (lf 1062940778772791334) (lf 1957999) (lf 1957999))) (node (node (lf 88520954929289) (lf 900822190994817082) (lf 88520954929289) (lf 88520954929289)) (node (lf 12953526425) (lf 131955220676686) (lf 12953526425) (lf 12953526425)) (node (lf 2023635) (lf 9002803822876323872788) (lf 2023635) (lf 2023635)) (node (lf 16443662515) (lf 7674701315354766327856) (lf 16443662515) (lf 16443662515))) (node (node (lf 10773348923200854310916) (lf 7600896311467144855576) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 1441187619047702584) (lf 1004399485335765034) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1040479) (lf 96767761154096) (lf 1040479) (lf 1040479)) (node (lf 140204310388927) (lf 936853181466918972) (lf 140204310388927) (lf 140204310388927)))) (node (node (node (lf 1613957) (lf 3473729) (lf 1613957) (lf 1613957)) (node (lf 12819243179) (lf 8265069181109560524844) (lf 12819243179) (lf 12819243179)) (node (lf 13758980235) (lf 747672308961034248) (lf 13758980235) (lf 13758980235)) (node (lf 1621357445551800392) (lf 7010564478907416199204) (lf 1621357445551800392) (lf 1621357445551800392))) (node (node (lf 5435940873) (lf 3359103) (lf 5435940873) (lf 5435940873)) (node (lf 4094107669) (lf 8265042170506912530496) (lf 4094107669) (lf 4094107669)) (node (lf 7584096337) (lf 7674638246268285353998) (lf 7584096337) (lf 7584096337)) (node (lf 17114718439) (lf 9002803834970951778346) (lf 17114718439) (lf 17114718439))) (node (node (lf 2080595987) (lf 1144021520621748288) (lf 2080595987) (lf 2080595987)) (node (lf 1126004372998078634) (lf 116007604027400) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 15101272277) (lf 882786895388966932) (lf 15101272277) (lf 15101272277)) (node (lf 2023607) (lf 9003056039848619868208) (lf 2023607) (lf 2023607))) (node (node (lf 15503515783) (lf 8265060162915189489688) (lf 15503515783) (lf 15503515783)) (node (lf 9445602264933327044768) (lf 1004417077924724784) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 141302345375905) (lf 140749435043890) (lf 141302345375905) (lf 141302345375905)) (node (lf 3187075) (lf 1062977062656868412) (lf 3187075) (lf 3187075)))) (node (node (node (lf 11208351879) (lf 3440975) (lf 11208351879) (lf 11208351879)) (node (lf 16040583335) (lf 7527136373262611120182) (lf 16040583335) (lf 16040583335)) (node (lf 14027432133) (lf 1153018270757289992) (lf 14027432133) (lf 14027432133)) (node (lf 7449976939) (lf 140748494700580) (lf 7449976939) (lf 7449976939))) (node (node (lf 5704425491) (lf 878296495940796446) (lf 5704425491) (lf 5704425491)) (node (lf 65424767508519) (lf 123158187999296) (lf 65424767508519) (lf 65424767508519)) (node (lf 696403) (lf 1153051256509267982) (lf 696403) (lf 696403)) (node (lf 13577312605488242360368) (lf 140748897353770) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 1810593) (lf 13826023502) (lf 1810593) (lf 1810593)) (node (lf 34638576148511) (lf 122607895838776) (lf 34638576148511) (lf 34638576148511)) (node (lf 679963) (lf 765702107344224292) (lf 679963) (lf 679963)) (node (lf 17248886969) (lf 1044932977064640562) (lf 17248886969) (lf 17248886969))) (node (node (lf 15637717129) (lf 7084369466302363254814) (lf 15637717129) (lf 15637717129)) (node (lf 117111478853765) (lf 17180549180) (lf 117111478853765) (lf 117111478853765)) (node (lf 1990887) (lf 882809991307231294) (lf 1990887) (lf 1990887)) (node (lf 3457297) (lf 8781695118660283990078) (lf 3457297) (lf 3457297))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3211559) (lf 1153052362060709992) (lf 77978150488493595035746308)) (node (lf 129205167038635) (lf 8855337962174994251806) (lf 129205167038635) (lf 129205167038635)) (node (lf 48933166948361) (lf 720654014831771656) (lf 48933166948361) (lf 48933166948361)) (node (lf 15638241477) (lf 140753327358060) (lf 15638241477) (lf 15638241477))) (node (node (lf 1269899) (lf 3195235) (lf 1269899) (lf 1269899)) (node (lf 16174817457) (lf 7527136375461634375738) (lf 16174817457) (lf 16174817457)) (node (lf 131405666967695) (lf 8560226073697495678984) (lf 131405666967695) (lf 131405666967695)) (node (lf 132507057873069) (lf 6567806593440074252326) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 12282224791) (lf 837769597188259894) (lf 12282224791) (lf 12282224791)) (node (lf 4362543159) (lf 8855365009061525962828) (lf 4362543159) (lf 4362543159)) (node (lf 729111) (lf 8707610881700160389140) (lf 729111) (lf 729111)) (node (lf 141303419117745) (lf 7674674293757002055728) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 12953329817) (lf 8855148807692109463576) (lf 12953329817) (lf 12953329817)) (node (lf 12819292319) (lf 122606552842276) (lf 12819292319) (lf 12819292319)) (node (lf 1810525) (lf 801734202898137130) (lf 1810525) (lf 1810525)) (node (lf 14093884496544902529118) (lf 140749836877880) (lf 14093884496544902529118) (lf 14093884496544902529118)))) (node (node (node (lf 1409359877) (lf 3359031) (lf 1409359877) (lf 1409359877)) (node (lf 11068532865974057410602) (lf 8855256905078282829868) (lf 11068532865974057410602) (lf 11068532865974057410602)) (node (lf 128107132035209) (lf 1044923083607834632) (lf 128107132035209) (lf 128107132035209)) (node (lf 15638257863) (lf 6789194542823244169252) (lf 15638257863) (lf 15638257863))) (node (node (lf 5301723143) (lf 3342703) (lf 5301723143) (lf 5301723143)) (node (lf 8929061901273685835922) (lf 113262180548666) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 62128917192783) (lf 1062937482520002574) (lf 62128917192783) (lf 62128917192783)) (node (lf 13503584177088541573222) (lf 8707745999584586399782) (lf 13503584177088541573222) (lf 13503584177088541573222))) (node (node (lf 101715631349909) (lf 12483584058) (lf 101715631349909) (lf 101715631349909)) (node (lf 34638710399019) (lf 9371954912317672259668) (lf 34638710399019) (lf 34638710399019)) (node (lf 1826967) (lf 7010564470111323176980) (lf 1826967) (lf 1826967)) (node (lf 9224480056519836713138) (lf 1153025970023153712) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 1026915284114751620) (lf 102264782405656) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 106115691389089) (lf 122606955495466) (lf 106115691389089) (lf 106115691389089)) (node (lf 2089183) (lf 1044931881311469616) (lf 2089183) (lf 2089183)) (node (lf 9445881518900173848766) (lf 140750239547452) (lf 9445881518900173848766) (lf 9445881518900173848766)))) (node (node (node (lf 1105927) (lf 3178821) (lf 1105927) (lf 1105927)) (node (lf 11879637135) (lf 123156845821996) (lf 11879637135) (lf 11879637135)) (node (lf 1679437) (lf 765686707470549000) (lf 1679437) (lf 1679437)) (node (lf 15638257865) (lf 828752495416639524) (lf 15638257865) (lf 15638257865))) (node (node (lf 149538950201352) (lf 3473791) (lf 149538950201352) (lf 149538950201352)) (node (lf 7852204053) (lf 8265060184905422045248) (lf 7852204053) (lf 7852204053)) (node (lf 123709085573321) (lf 882783596854083598) (lf 123709085573321) (lf 123709085573321)) (node (lf 1974385) (lf 8707664936990316838954) (lf 1974385) (lf 1974385))) (node (node (lf 1269907) (lf 1080973874818842696) (lf 1269907) (lf 1269907)) (node (lf 4362575931) (lf 87970460360718) (lf 4362575931) (lf 4362575931)) (node (lf 15101272265) (lf 1098959680723976212) (lf 15101272265) (lf 15101272265)) (node (lf 17114783927) (lf 1153051258790969392) (lf 17114783927) (lf 17114783927))) (node (node (lf 15637733541) (lf 8855364980474223640600) (lf 15637733541) (lf 15637733541)) (node (lf 1614019) (lf 1062972119417978928) (lf 1614019) (lf 1614019)) (node (lf 9445746397716005126304) (lf 936849888300892216) (lf 9445746397716005126304) (lf 9445746397716005126304)) (node (lf 3326211) (lf 1071986461069115452) (lf 3326211) (lf 3326211)))) (node (node (node (lf 7305658333200028598407) (lf 3391829) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 1071961176731369638) (lf 105565330604086) (lf 1071961176731369638) (lf 1071961176731369638)) (node (lf 14832738501) (lf 7674674271766769500168) (lf 14832738501) (lf 14832738501)) (node (lf 16040960235) (lf 7674728330355460833316) (lf 16040960235) (lf 16040960235))) (node (node (lf 10268876933) (lf 864780749256523806) (lf 10268876933) (lf 10268876933)) (node (lf 93696104730989123407855654) (lf 139650862661696) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1728659) (lf 828750302298963988) (lf 1728659) (lf 1728659)) (node (lf 132507192107217) (lf 8707746001783609655338) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 10551960965571011592206) (lf 1144030866671910996) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 106115691405495) (lf 116012436684880) (lf 106115691405495) (lf 106115691405495)) (node (lf 104576584825608356753915930) (lf 90170691387428) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 1153056760913526968) (lf 7674701316454277955634) (lf 1153056760913526968) (lf 1153056760913526968))) (node (node (lf 15637880969) (lf 9371765731446508404766) (lf 15637880969) (lf 15637880969)) (node (lf 7822338331541218279556) (lf 950373883738456132) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1925315) (lf 1071961175657136190) (lf 1925315) (lf 1925315)) (node (lf 3424537) (lf 1153052359242137662) (lf 3424537) (lf 3424537))))) (node (node (node (node (lf 1597573) (lf 3162411) (lf 1597573) (lf 1597573)) (node (lf 1417261) (lf 112160789856286) (lf 1417261) (lf 1417261)) (node (lf 99135164195684672269221896) (lf 1152999579059339272) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 15906676901) (lf 747687702123823140) (lf 15906676901) (lf 15906676901))) (node (node (lf 13624270987) (lf 3211625) (lf 13624270987) (lf 13624270987)) (node (lf 1466419) (lf 105565599039546) (lf 1466419) (lf 1466419)) (node (lf 8191291231262545068174) (lf 1153035862943596552) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 132507057627309) (lf 8707655927592038826022) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 31337759285257) (lf 1008906378532012067) (lf 31337759285257) (lf 31337759285257)) (node (lf 12953526455) (lf 123158993305676) (lf 12953526455) (lf 12953526455)) (node (lf 974871) (lf 765693304540315668) (lf 974871) (lf 974871)) (node (lf 9445818464107209818288) (lf 855780690384879664) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 303139) (lf 94568200896536) (lf 303139) (lf 303139)) (node (lf 9371810785588751548574) (lf 1062972118612672548) (lf 9371810785588751548574) (lf 9371810785588751548574)) (node (lf 15101305045) (lf 882798996190953514) (lf 15101305045) (lf 15101305045)) (node (lf 115457101795695841518534718) (lf 9002893914660080746552) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))) (node (node (node (lf 4630683653) (lf 3359035) (lf 4630683653) (lf 4630683653)) (node (lf 130303739125925) (lf 7527172396562072010796) (lf 130303739125925) (lf 130303739125925)) (node (lf 8560262138234951729288) (lf 6272631650169745866760) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 16577781927) (lf 7674638258362913259556) (lf 16577781927) (lf 16577781927))) (node (node (lf 113810124955787) (lf 3506545) (lf 113810124955787) (lf 113810124955787)) (node (lf 7852204083) (lf 9371900854828492554298) (lf 7852204083) (lf 7852204083)) (node (lf 62127843418185) (lf 738668408241160206) (lf 62127843418185) (lf 62127843418185)) (node (lf 16175194347) (lf 6789194546121779052586) (lf 16175194347) (lf 16175194347))) (node (node (lf 119309428072601) (lf 900827140743299136) (lf 119309428072601) (lf 119309428072601)) (node (lf 105015911276715) (lf 131956428636256) (lf 105015911276715) (lf 105015911276715)) (node (lf 9076798002143725928598) (lf 1153019371074240532) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 16443547861) (lf 1153029268558086192) (lf 16443547861) (lf 16443547861))) (node (node (lf 1324114368157466630) (lf 7822284261949826400280) (lf 1324114368157466630) (lf 1324114368157466630)) (node (lf 141300197744801) (lf 1098994318964588586) (lf 141300197744801) (lf 141300197744801)) (node (lf 12986944728738600517712) (lf 140749300826160) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 17249067201) (lf 1071964470836232252) (lf 17249067201) (lf 17249067201)))) (node (node (node (lf 4764803079) (lf 3375433) (lf 4764803079) (lf 4764803079)) (node (lf 16040468623) (lf 7379535399074901999670) (lf 16040468623) (lf 16040468623)) (node (lf 12249124497688531386436) (lf 8707628889501600137224) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 16175145189) (lf 1153022670682914852) (lf 16175145189) (lf 16175145189))) (node (node (lf 3422724115) (lf 878288798956634136) (lf 3422724115) (lf 3422724115)) (node (lf 7852040213) (lf 7822347334334842257472) (lf 7852040213) (lf 7852040213)) (node (lf 132505178579145) (lf 1071934784022216718) (lf 132505178579145) (lf 132505178579145)) (node (lf 62129856913489) (lf 9002839863767970807850) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 10671579275) (lf 1008918479804039244) (lf 10671579275) (lf 10671579275)) (node (lf 1423172670715281452) (lf 950357387842568212) (lf 1423172670715281452) (lf 1423172670715281452)) (node (lf 14564270233) (lf 8707745989688981749780) (lf 14564270233) (lf 14564270233)) (node (lf 16577896633) (lf 7010591508201761865778) (lf 16577896633) (lf 16577896633))) (node (node (lf 12416508041) (lf 9371900836136794882072) (lf 12416508041) (lf 12416508041)) (node (lf 46734412161093) (lf 116010422599730) (lf 46734412161093) (lf 46734412161093)) (node (lf 876611) (lf 104464342564924) (lf 876611) (lf 876611)) (node (lf 3211529) (lf 140753863868476) (lf 3211529) (lf 3211529)))) (node (node (node (lf 4899151881) (lf 3473751) (lf 4899151881) (lf 4899151881)) (node (lf 1071961176328683662) (lf 7600977392753112088630) (lf 1071961176328683662) (lf 1071961176328683662)) (node (lf 1695823) (lf 936823494652952584) (lf 1695823) (lf 1695823)) (node (lf 16846282987) (lf 8560226089090658467876) (lf 16846282987) (lf 16846282987))) (node (node (lf 954846693886673028) (lf 954870333990141982) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 105015777091763) (lf 112163608428616) (lf 105015777091763) (lf 105015777091763)) (node (lf 102762089264516544363790356) (lf 1098966279941685268) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 132507192074417) (lf 1153035865225297962) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 86441664369572064459407374) (lf 1144037463741677664) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 12953575607) (lf 129756533358700) (lf 12953575607) (lf 12953575607)) (node (lf 2056413) (lf 1044925284241702948) (lf 2056413) (lf 2056413)) (node (lf 1153055660596461752) (lf 8781587025672157134898) (lf 1153055660596461752) (lf 1153055660596461752))) (node (node (lf 1044936279761125512) (lf 8264979101420431556638) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 1630279) (lf 1062965524495695952) (lf 1630279) (lf 1630279)) (node (lf 1597603) (lf 1062957274937262148) (lf 1597603) (lf 1597603)) (node (lf 3359007) (lf 1153051260133146692) (lf 3359007) (lf 3359007))))) (node (node (node (node (lf 1597575) (lf 3326251) (lf 1597575) (lf 1597575)) (node (lf 33538124898341) (lf 8855392005370522796062) (lf 33538124898341) (lf 33538124898341)) (node (lf 128106595147973) (lf 8707529810309797806088) (lf 128106595147973) (lf 128106595147973)) (node (lf 9003074085041038983332) (lf 6789167521225479897124) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 1679499) (lf 3178861) (lf 1679499) (lf 1679499)) (node (lf 102816619585683) (lf 109963645616186) (lf 102816619585683) (lf 102816619585683)) (node (lf 1712209) (lf 666610814203101198) (lf 1712209) (lf 1712209)) (node (lf 8855504637150434525356) (lf 855775192826740774) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 84628054252196339615170568) (lf 1144014371850010678) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 1515703) (lf 116562057658446) (lf 1515703) (lf 1515703)) (node (lf 1777863) (lf 6789194534027151147028) (lf 1777863) (lf 1777863)) (node (lf 7852679219) (lf 1062946276330930224) (lf 7852679219) (lf 7852679219))) (node (node (lf 1351843) (lf 8264961083723387158552) (lf 1351843) (lf 1351843)) (node (lf 35738356228145) (lf 1004399485067329574) (lf 35738356228145) (lf 35738356228145)) (node (lf 1810645) (lf 1098971778305130538) (lf 1810645) (lf 1810645)) (node (lf 141304358887615) (lf 8707908139066776682552) (lf 141304358887615) (lf 141304358887615)))) (node (node (node (lf 11074084997) (lf 3350935) (lf 11074084997) (lf 11074084997)) (node (lf 15906250925) (lf 7600977387255553949740) (lf 15906250925) (lf 15906250925)) (node (lf 5302231115) (lf 7674584199774221926408) (lf 5302231115) (lf 5302231115)) (node (lf 13282160193960349040712) (lf 9002803831672416895012) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 13892706439) (lf 3449251) (lf 13892706439) (lf 13892706439)) (node (lf 3422855189) (lf 131953878499386) (lf 3422855189) (lf 3422855189)) (node (lf 7583965261) (lf 8707610878401625505806) (lf 7583965261) (lf 7583965261)) (node (lf 140203907735759) (lf 7674638261661448142890) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 7969822186296669536392) (lf 1080971125838446656) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 138001528610987) (lf 122606285029384) (lf 138001528610987) (lf 138001528610987)) (node (lf 5973385241) (lf 7674674278363839266836) (lf 5973385241) (lf 5973385241)) (node (lf 8523800631) (lf 9002947953457562779696) (lf 8523800631) (lf 8523800631))) (node (node (lf 1892519) (lf 8855337958876459368472) (lf 1892519) (lf 1892519)) (node (lf 141300197630113) (lf 122607358148656) (lf 141300197630113) (lf 141300197630113)) (node (lf 141302345474257) (lf 882803394237464626) (lf 141302345474257) (lf 141302345474257)) (node (lf 17248952513) (lf 1062963868517138492) (lf 17248952513) (lf 17248952513)))) (node (node (node (lf 10134560903) (lf 3490125) (lf 10134560903) (lf 10134560903)) (node (lf 12819193999) (lf 8264979114614571089974) (lf 12819193999) (lf 12819193999)) (node (lf 130305886871749) (lf 7674638242969750470664) (lf 130305886871749) (lf 130305886871749)) (node (lf 16175145161) (lf 1044925280483246116) (lf 16175145161) (lf 16175145161))) (node (node (lf 12013756563) (lf 10939990040) (lf 12013756563) (lf 12013756563)) (node (lf 31339772796967) (lf 9371873836529263165504) (lf 31339772796967) (lf 31339772796967)) (node (lf 1080978823360118984) (lf 8560226076996030562318) (lf 1080978823360118984) (lf 1080978823360118984)) (node (lf 62129722695729) (lf 1044928579018129450) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 1319067) (lf 1008919579315667022) (lf 1319067) (lf 1319067)) (node (lf 69823350956091) (lf 122606687879206) (lf 69823350956091) (lf 69823350956091)) (node (lf 761883) (lf 9003074038853966594068) (lf 761883) (lf 761883)) (node (lf 17248985273) (lf 1153022671622438962) (lf 17248985273) (lf 17248985273))) (node (node (lf 11879620745) (lf 131951596797976) (lf 11879620745) (lf 11879620745)) (node (lf 117111747322053) (lf 127557509644348) (lf 117111747322053) (lf 117111747322053)) (node (lf 1990885) (lf 129753110380604) (lf 1990885) (lf 1990885)) (node (lf 3293455) (lf 8781587032269226901566) (lf 3293455) (lf 3293455)))) (node (node (node (lf 13490004103) (lf 3375457) (lf 13490004103) (lf 13490004103)) (node (lf 7583703085) (lf 113261912113206) (lf 7583703085) (lf 7583703085)) (node (lf 100949364644900102929465358) (lf 1098953083654209544) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 15772246187) (lf 1153035864822644772) (lf 15772246187) (lf 15772246187))) (node (node (lf 3691241495) (lf 13087522846) (lf 3691241495) (lf 3691241495)) (node (lf 105015642841255) (lf 116561655005256) (lf 105015642841255) (lf 105015642841255)) (node (lf 9003002018649834406084) (lf 6789140490831622602772) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 141303419347177) (lf 9003074050948594499626) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 8191210140627843104918) (lf 17046986878) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 17114341567) (lf 17181597856) (lf 17114341567) (lf 17114341567)) (node (lf 1826971) (lf 140748495519780) (lf 1826971) (lf 1826971)) (node (lf 8523833403) (lf 1153055656971763762) (lf 8523833403) (lf 8523833403))) (node (node (lf 10994520700901422022666) (lf 7379562407478526738462) (lf 10994520700901422022666) (lf 10994520700901422022666)) (node (lf 13490512007) (lf 1062977069569114216) (lf 13490512007) (lf 13490512007)) (node (lf 7047258181) (lf 1062963872007028816) (lf 7047258181) (lf 7047258181)) (node (lf 3490079) (lf 1153049061915164752) (lf 3490079) (lf 3490079)))))) (node (node (node (node (node (lf 90119) (lf 3309861) (lf 1153055658985029712) (lf 90119)) (node (lf 11611234443) (lf 105563719991326) (lf 11611234443) (lf 11611234443)) (node (lf 1646665) (lf 140753327775852) (lf 1646665) (lf 1646665)) (node (lf 6778560549) (lf 1071984265401319528) (lf 6778560549) (lf 6778560549))) (node (node (lf 1138699) (lf 3514795) (lf 1138699) (lf 1138699)) (node (lf 16174686381) (lf 9371954895824997842998) (lf 16174686381) (lf 16174686381)) (node (lf 114912858300559) (lf 7674728314962298044424) (lf 114912858300559) (lf 114912858300559)) (node (lf 110016382146554406048989228) (lf 1153051257985663012) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 10671546515) (lf 11544059948) (lf 10671546515) (lf 10671546515)) (node (lf 9076653869361651826838) (lf 9372026963314640552008) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 729171) (lf 9002749779680795328532) (lf 729171) (lf 729171)) (node (lf 132507057660081) (lf 8707664940288851722288) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 12953329823) (lf 7526983234382605828120) (lf 12953329823) (lf 12953329823)) (node (lf 12819325087) (lf 1004399484933111844) (lf 12819325087) (lf 12819325087)) (node (lf 1663131) (lf 1062940782262845478) (lf 1663131) (lf 1663131)) (node (lf 16846250171) (lf 1062950674377441336) (lf 16846250171) (lf 16846250171)))) (node (node (node (lf 1597587) (lf 3244337) (lf 1597587) (lf 1597587)) (node (lf 59927477755949) (lf 131951999451166) (lf 59927477755949) (lf 59927477755949)) (node (lf 114912455598217) (lf 855771899257929736) (lf 114912455598217) (lf 114912455598217)) (node (lf 7986798631) (lf 8707628904894762926116) (lf 7986798631) (lf 7986798631))) (node (node (lf 1171471) (lf 3162479) (lf 1171471) (lf 1171471)) (node (lf 1089973376620322978) (lf 9371864826031473524794) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 53331750412361) (lf 87970460172302) (lf 53331750412361) (lf 53331750412361)) (node (lf 69826572574799) (lf 1071947978161750054) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 101715631349911) (lf 900827140340645946) (lf 101715631349911) (lf 101715631349911)) (node (lf 1515673) (lf 9372026966613175435342) (lf 1515673) (lf 1515673)) (node (lf 1728663) (lf 1153018271562596372) (lf 1728663) (lf 1728663)) (node (lf 16846348531) (lf 8560145030894435418160) (lf 16846348531) (lf 16846348531))) (node (node (lf 11611185285) (lf 7822257240352062128152) (lf 11611185285) (lf 11611185285)) (node (lf 1441187619047702576) (lf 950357389318963242) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 778271) (lf 855780696961564720) (lf 778271) (lf 778271)) (node (lf 9445881521099734106334) (lf 1044939574134423612) (lf 9445881521099734106334) (lf 9445881521099734106334)))) (node (node (node (lf 11074183301) (lf 3506497) (lf 11074183301) (lf 11074183301)) (node (lf 11879669903) (lf 113261241024556) (lf 11879669903) (lf 11879669903)) (node (lf 15772278987) (lf 7674593206973476683784) (lf 15772278987) (lf 15772278987)) (node (lf 1621357445551784008) (lf 7674647265562168016932) (lf 1621357445551784008) (lf 1621357445551784008))) (node (node (lf 5436219407) (lf 3383707) (lf 5436219407) (lf 5436219407)) (node (lf 7852236857) (lf 8855337980866691924032) (lf 7852236857) (lf 7852236857)) (node (lf 114912858317001) (lf 8707655914397899292686) (lf 114912858317001) (lf 114912858317001)) (node (lf 16040911055) (lf 1153018273038991402) (lf 16040911055) (lf 16040911055))) (node (node (lf 2080595979) (lf 918844288233209928) (lf 2080595979) (lf 2080595979)) (node (lf 1126004372998078618) (lf 122604673794056) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 14564368585) (lf 936830091722719252) (lf 14564368585) (lf 14564368585)) (node (lf 17114783987) (lf 1153049059767681072) (lf 17114783987) (lf 17114783987))) (node (node (lf 11879637157) (lf 8855355973274968883224) (lf 11879637157) (lf 11879637157)) (node (lf 1153027619828400288) (lf 1044951123838697520) (lf 1153027619828400288) (lf 1153027619828400288)) (node (lf 9445746397716005191888) (lf 101165807665208) (lf 9445746397716005191888) (lf 9445746397716005191888)) (node (lf 3219847) (lf 1071984262045827132) (lf 3219847) (lf 3219847)))) (node (node (node (lf 13355835527) (lf 3457359) (lf 13355835527) (lf 13355835527)) (node (lf 16040386703) (lf 7600923349557583544374) (lf 16040386703) (lf 16040386703)) (node (lf 14832771277) (lf 801715504489578504) (lf 14832771277) (lf 14832771277)) (node (lf 7315742763) (lf 8707718976887310499876) (lf 7315742763) (lf 7315742763))) (node (node (lf 5704458261) (lf 819744752982736926) (lf 5704458261) (lf 5704458261)) (node (lf 34638307680295) (lf 9371954901322555981888) (lf 34638307680295) (lf 34638307680295)) (node (lf 1745107) (lf 738678309751390228) (lf 1745107) (lf 1745107)) (node (lf 13577312604388730732592) (lf 8707718980185845383210) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 1810581) (lf 1008922877850550356) (lf 1810581) (lf 1810581)) (node (lf 69823216705591) (lf 14161281084) (lf 69823216705591) (lf 69823216705591)) (node (lf 1007691) (lf 792723705108496420) (lf 1007691) (lf 1007691)) (node (lf 17248755897) (lf 1062947375842558002) (lf 17248755897) (lf 17248755897))) (node (node (lf 12416589961) (lf 7379517371482252951582) (lf 12416589961) (lf 12416589961)) (node (lf 125907571875973) (lf 17181597756) (lf 125907571875973) (lf 125907571875973)) (node (lf 1892547) (lf 936853186835775550) (lf 1892547) (lf 1892547)) (node (lf 3522833) (lf 1153049060707205182) (lf 3522833) (lf 3522833))))) (node (node (node (node (lf 1106053) (lf 3227943) (lf 1153052362329145452) (lf 1106053)) (node (lf 12550758539) (lf 109961766567966) (lf 12550758539) (lf 12550758539)) (node (lf 57729259970569) (lf 6272532570977943535624) (lf 57729259970569) (lf 57729259970569)) (node (lf 15638241445) (lf 1099009161700474990) (lf 15638241445) (lf 15638241445))) (node (node (lf 1400971) (lf 3228003) (lf 1400971) (lf 1400971)) (node (lf 12953460909) (lf 7600923351756606799930) (lf 12953460909) (lf 12953460909)) (node (lf 131405532717199) (lf 8707800026287440527368) (lf 131405532717199) (lf 131405532717199)) (node (lf 130307900154029) (lf 765703200144965670) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 12282159239) (lf 864791194952532022) (lf 12282159239) (lf 12282159239)) (node (lf 3825655833) (lf 113263388508236) (lf 3825655833) (lf 3825655833)) (node (lf 778263) (lf 6494019607249497178132) (lf 778263) (lf 778263)) (node (lf 9445818464107210014928) (lf 8560118009296671146032) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 15100813465) (lf 86871619387416) (lf 15100813465) (lf 15100813465)) (node (lf 17114325175) (lf 950373881590972452) (lf 17114325175) (lf 17114325175)) (node (lf 6510321749) (lf 828755800662409258) (lf 6510321749) (lf 6510321749)) (node (lf 14093884496544902398014) (lf 7674701319752812838968) (lf 14093884496544902398014) (lf 14093884496544902398014)))) (node (node (node (lf 2483101701) (lf 3424567) (lf 2483101701) (lf 2483101701)) (node (lf 11879686315) (lf 100067101294636) (lf 11879686315) (lf 11879686315)) (node (lf 8560262142083443769540) (lf 1062937482117349384) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 16577847527) (lf 792723698397610020) (lf 16577847527) (lf 16577847527))) (node (node (lf 5301854223) (lf 3375473) (lf 5301854223) (lf 5301854223)) (node (lf 4094107699) (lf 9371873833230728282170) (lf 4094107699) (lf 4094107699)) (node (lf 6510223439) (lf 1071944681774759950) (lf 6510223439) (lf 6510223439)) (node (lf 13503521126143666995278) (lf 8707908129171172032550) (lf 13503521126143666995278) (lf 13503521126143666995278))) (node (node (lf 101715094446217) (lf 13087752250) (lf 101715094446217) (lf 101715094446217)) (node (lf 33539064487979) (lf 131955623329876) (lf 33539064487979) (lf 33539064487979)) (node (lf 2023623) (lf 7674647256766074994708) (lf 2023623) (lf 2023623)) (node (lf 2007157) (lf 7674728336952530599984) (lf 2007157) (lf 2007157))) (node (node (lf 1368103) (lf 7379562404179991855128) (lf 1368103) (lf 1368103)) (node (lf 141300197744825) (lf 950367284923760682) (lf 141300197744825) (lf 141300197744825)) (node (lf 1826975) (lf 1062946279820984368) (lf 1826975) (lf 1826975)) (node (lf 9408965512754617893054) (lf 936856480001851452) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 1006706695) (lf 3195205) (lf 1006706695) (lf 1006706695)) (node (lf 16040468647) (lf 131952938975276) (lf 16040468647) (lf 16040468647)) (node (lf 59928820162629) (lf 7231889363602151653384) (lf 59928820162629) (lf 59928820162629)) (node (lf 1908967) (lf 7674674287159932289060) (lf 1908967) (lf 1908967))) (node (node (lf 149538950479886) (lf 3506559) (lf 149538950479886) (lf 149538950479886)) (node (lf 4093943829) (lf 8855355995265201438784) (lf 4093943829) (lf 4093943829)) (node (lf 132505178595529) (lf 936826793187835918) (lf 132505178595529) (lf 132505178595529)) (node (lf 62129856946281) (lf 9002812842170206535722) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 1269899) (lf 13423108168) (lf 1269899) (lf 1269899)) (node (lf 35738222026797) (lf 122606285078542) (lf 35738222026797) (lf 35738222026797)) (node (lf 1843417) (lf 140747420958740) (lf 1843417) (lf 1843417)) (node (lf 16577781943) (lf 1153052358302613552) (lf 16577781943) (lf 16577781943))) (node (node (lf 12416589991) (lf 113259898847256) (lf 12416589991) (lf 12416589991)) (node (lf 1630403) (lf 1071972721602969648) (lf 1630403) (lf 1630403)) (node (lf 843877) (lf 1062950677867495480) (lf 843877) (lf 843877)) (node (lf 3350935) (lf 1099008059235991612) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1122313) (lf 3359063) (lf 1122313) (lf 1122313)) (node (lf 1071953479747289230) (lf 9371810780636921724982) (lf 1071953479747289230) (lf 1071953479747289230)) (node (lf 15906480325) (lf 1153022668803866632) (lf 15906480325) (lf 15906480325)) (node (lf 16846266603) (lf 8560172045895129923620) (lf 16846266603) (lf 16846266603))) (node (node (lf 14295441557) (lf 878307491057238046) (lf 14295441557) (lf 14295441557)) (node (lf 93696104730989123407855638) (lf 7600977402648716738632) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1744981) (lf 87970862825492) (lf 1744981) (lf 1744981)) (node (lf 132507192107185) (lf 1153029268155433002) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 10551960982613777399830) (lf 1080987068958376032) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 12953575611) (lf 122609506451536) (lf 12953575611) (lf 12953575611)) (node (lf 1827037) (lf 855774099891798052) (lf 1827037) (lf 1827037)) (node (lf 1153056760913395896) (lf 8707718984583891894322) (lf 1153056760913395896) (lf 1153056760913395896))) (node (node (lf 828759099600830600) (lf 7084387480700872769566) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 8412634141899923931268) (lf 1062965523690389572) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1925283) (lf 1098982773421408318) (lf 1925283) (lf 1925283)) (node (lf 3473689) (lf 8707800059272789360708) (lf 3473689) (lf 3473689))))) (node (node (node (node (lf 1138823) (lf 3195179) (lf 1138823) (lf 1138823)) (node (lf 26941055131685) (lf 8855364983772758523934) (lf 26941055131685) (lf 26941055131685)) (node (lf 99135754527527676485877768) (lf 6493920521460625080328) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 16443547845) (lf 8707610890496253411364) (lf 16443547845) (lf 16443547845))) (node (node (lf 11476885643) (lf 3228009) (lf 11476885643) (lf 11476885643)) (node (lf 3959873587) (lf 9371810782835944980538) (lf 3959873587) (lf 3959873587)) (node (lf 8781650092566125297806) (lf 8707908112678497615880) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 130307497500845) (lf 1153018272770555942) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 10330428896601853558792) (lf 1008913531129298998) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 106115288719513) (lf 131955086458956) (lf 106115288719513) (lf 106115288719513)) (node (lf 103367511432038938879508502) (lf 8707628896098669903892) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 9445818464106941382832) (lf 882802288551755824) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 319523) (lf 6863008534118911098904) (lf 319523) (lf 319523)) (node (lf 1581121) (lf 140751649669156) (lf 1581121) (lf 1581121)) (node (lf 15101305037) (lf 936842191719497770) (lf 15101305037) (lf 15101305037)) (node (lf 141304358985975) (lf 8560226100085774745656) (lf 141304358985975) (lf 141304358985975)))) (node (node (node (lf 4630814725) (lf 3391803) (lf 4630814725) (lf 4630814725)) (node (lf 15906218155) (lf 7600959372857044434988) (lf 15906218155) (lf 15906218155)) (node (lf 8560262142083443769480) (lf 6493992579054663139336) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 15503777959) (lf 8560081973902582349860) (lf 15503777959) (lf 15503777959))) (node (node (lf 13892706443) (lf 3539313) (lf 13892706443) (lf 13892706443)) (node (lf 4094058533) (lf 8855446063959214129210) (lf 4094058533) (lf 4094058533)) (node (lf 5436448841) (lf 8707601871202370748430) (lf 5436448841) (lf 5436448841)) (node (lf 140203907735783) (lf 792726996932493354) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 6789122479188201341064) (lf 918841539252813888) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 105015911276699) (lf 9372026976508780085344) (lf 105015911276699) (lf 105015911276699)) (node (lf 1777753) (lf 828743699323617300) (lf 1777753) (lf 1777753)) (node (lf 134706416615636) (lf 8560226095687728234544) (lf 134706416615636) (lf 134706416615636))) (node (node (lf 10847144912192639614982) (lf 8265006119719660945432) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 106115288670369) (lf 140751649718314) (lf 106115288670369) (lf 106115288670369)) (node (lf 1585320401457348696) (lf 828760198708920370) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 141304358904033) (lf 1098986069003108412) (lf 141304358904033) (lf 141304358904033)))) (node (node (node (lf 2617368583) (lf 3408201) (lf 2617368583) (lf 2617368583)) (node (lf 12819194023) (lf 7527109351664846848054) (lf 12819194023) (lf 12819194023)) (node (lf 12249124504285802504266) (lf 1153014972222357512) (lf 12249124504285802504266) (lf 12249124504285802504266)) (node (lf 15638241481) (lf 855774093315112996) (lf 15638241481) (lf 15638241481))) (node (node (lf 10134659219) (lf 878301993096364056) (lf 10134659219) (lf 10134659219)) (node (lf 11363716799950966112276) (lf 8265069192104676802624) (lf 11363716799950966112276) (lf 11363716799950966112276)) (node (lf 132506252353741) (lf 140747018305550) (lf 132506252353741) (lf 132506252353741)) (node (lf 62129856913457) (lf 855777391849996330) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 12550660251) (lf 1080976073842098252) (lf 12550660251) (lf 12550660251)) (node (lf 1564735) (lf 116008409333780) (lf 1564735) (lf 1564735)) (node (lf 1777817) (lf 9002947938064399990804) (lf 1777817) (lf 1777817)) (node (lf 17249001657) (lf 7231952437086679138354) (lf 17249001657) (lf 17249001657))) (node (node (lf 15637880999) (lf 8855446045267516456984) (lf 15637880999) (lf 15637880999)) (node (lf 97926681079912863791333380) (lf 116011630624828) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 106994141370981130044981282) (lf 107762877497404) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3227913) (lf 7674728344649111994430) (lf 3227913) (lf 3227913)))) (node (node (node (lf 9740205143286557491204) (lf 3490135) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 1450033) (lf 8265060179407863906358) (lf 1450033) (lf 1450033)) (node (lf 61028331806735) (lf 1044909887320457224) (lf 61028331806735) (lf 61028331806735)) (node (lf 16040943819) (lf 8707800041680603316260) (lf 16040943819) (lf 16040943819))) (node (node (lf 1237015) (lf 1008913529518686238) (lf 1237015) (lf 1237015)) (node (lf 101717107957927) (lf 8855365006862502707272) (lf 101717107957927) (lf 101717107957927)) (node (lf 102762974726248130400632852) (lf 140748226986004) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 141303419363537) (lf 8707908131370195288106) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 105014166282391) (lf 16107462768) (lf 105014166282391) (lf 105014166282391)) (node (lf 106115691372703) (lf 129757338665068) (lf 106115691372703) (lf 106115691372703)) (node (lf 1810587) (lf 1062939682751217700) (lf 1810587) (lf 1810587)) (node (lf 2056315) (lf 1153035865762168882) (lf 2056315) (lf 2056315))) (node (node (lf 1044936280432230536) (lf 8855274911780210950174) (lf 1044936280432230536) (lf 1044936280432230536)) (node (lf 5302198343) (lf 1071972723750453328) (lf 5302198343) (lf 5302198343)) (node (lf 8929278100447367282850) (lf 1098986071956291652) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3408159) (lf 8707908152260916215888) (lf 3408159) (lf 3408159))))) (node (node (node (node (lf 1204363) (lf 3391789) (lf 1204363) (lf 1204363)) (node (lf 59926403964965) (lf 116558836432926) (lf 59926403964965) (lf 59926403964965)) (node (lf 110514274869385) (lf 765699906710355976) (lf 110514274869385) (lf 110514274869385)) (node (lf 1892455) (lf 765702100633337892) (lf 1892455) (lf 1892455))) (node (node (lf 1417349) (lf 3195245) (lf 1417349) (lf 1417349)) (node (lf 133603213631667) (lf 9371846811632964010042) (lf 133603213631667) (lf 133603213631667)) (node (lf 44535523156041) (lf 738678309348737038) (lf 44535523156041) (lf 44535523156041)) (node (lf 1080994218401956012) (lf 882796790993616934) (lf 1080994218401956012) (lf 1080994218401956012))) (node (node (lf 10330573028832560988168) (lf 1144021519950659638) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 12416639129) (lf 9371900865823608832078) (lf 12416639129) (lf 12416639129)) (node (lf 2023641) (lf 792714902304587796) (lf 2023641) (lf 2023641)) (node (lf 111830139851395719213236274) (lf 1071953475719888944) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 1368227) (lf 100065759117336) (lf 1368227) (lf 1368227)) (node (lf 35738222010417) (lf 116009617293350) (lf 35738222010417) (lf 35738222010417)) (node (lf 1810637) (lf 140748898172970) (lf 1810637) (lf 1810637)) (node (lf 140204578889967) (lf 9003074058645175894072) (lf 140204578889967) (lf 140204578889967)))) (node (node (node (lf 13221568645) (lf 3375425) (lf 13221568645) (lf 13221568645)) (node (lf 15906218149) (lf 8265060173910305767468) (lf 15906218149) (lf 15906218149)) (node (lf 5167996939) (lf 8560027915313891016712) (lf 5167996939) (lf 5167996939)) (node (lf 1621357445551800420) (lf 1153018272636338212) (lf 1621357445551800420) (lf 1621357445551800420))) (node (node (lf 13892837519) (lf 3187075) (lf 13892837519) (lf 13892837519)) (node (lf 7852154917) (lf 139650460008506) (lf 7852154917) (lf 7852154917)) (node (lf 62128917192777) (lf 765690006005432334) (lf 62128917192777) (lf 62128917192777)) (node (lf 17114734831) (lf 8560081977201117233194) (lf 17114734831) (lf 17114734831))) (node (node (lf 7969822190145161576584) (lf 12886237248) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 102816351084699) (lf 950352988990685192) (lf 102816351084699) (lf 102816351084699)) (node (lf 6510288969) (lf 8707691946493453205524) (lf 6510288969) (lf 6510288969)) (node (lf 2023667) (lf 1153035865627951152) (lf 2023667) (lf 2023667))) (node (node (lf 12282290311) (lf 109961363914776) (lf 12282290311) (lf 12282290311)) (node (lf 869299194036617376) (lf 950363986791481392) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 141302345441489) (lf 936846589766008882) (lf 141302345441489) (lf 141302345441489)) (node (lf 17248821441) (lf 1071971067906097212) (lf 17248821441) (lf 17248821441)))) (node (node (node (lf 11208302727) (lf 3539277) (lf 11208302727) (lf 11208302727)) (node (lf 16040583339) (lf 8855274924974350483510) (lf 16040583339) (lf 16040583339)) (node (lf 13758980293) (lf 8560081958509419560968) (lf 13758980293) (lf 13758980293)) (node (lf 1974505) (lf 1062939679261163556) (lf 1974505) (lf 1974505))) (node (node (lf 7748434236364146507923) (lf 13087473688) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 31339772796951) (lf 8265096213702441074752) (lf 31339772796951) (lf 31339772796951)) (node (lf 1080987069898670284) (lf 8707800029585975410702) (lf 1080987069898670284) (lf 1080987069898670284)) (node (lf 62129722499121) (lf 1062942977796046890) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 1269909) (lf 1080977171206242382) (lf 1269909) (lf 1269909)) (node (lf 35738356211743) (lf 116010289201200) (lf 35738356211743) (lf 35738356211743)) (node (lf 1007711) (lf 1153051256911921172) (lf 1007711) (lf 1007711)) (node (lf 16443580601) (lf 855781789896507442) (lf 16443580601) (lf 16443580601))) (node (node (lf 15637815461) (lf 139648178307096) (lf 15637815461) (lf 15637815461)) (node (lf 125907840344261) (lf 127558314950716) (lf 125907840344261) (lf 125907840344261)) (node (lf 1876163) (lf 130852622024764) (lf 1876163) (lf 1876163)) (node (lf 3375377) (lf 9002947961154144174142) (lf 3375377) (lf 3375377)))) (node (node (node (lf 10268778629) (lf 3408225) (lf 10268778629) (lf 10268778629)) (node (lf 7583834161) (lf 9371873831031705026614) (lf 7583834161) (lf 7583834161)) (node (lf 100949364644900102929432590) (lf 140746615652360) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 9224444023324234301610) (lf 8707908128071660404772) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 10268893331) (lf 1144003926154002462) (lf 10268893331) (lf 10268893331)) (node (lf 7010591510958326464662) (lf 9371900862525073948744) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 8117540287063797563540) (lf 738671706776043540) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 132507057856721) (lf 1153051258388316202) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 8191210140627843104910) (lf 17047249022) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 140200686117023) (lf 17181696160) (lf 140200686117023) (lf 140200686117023)) (node (lf 1728715) (lf 792724804620124198) (lf 1728715) (lf 1728715)) (node (lf 17114816755) (lf 855785088431390776) (lf 17114816755) (lf 17114816755))) (node (node (lf 10994736881380184383522) (lf 7527136360068471586846) (lf 10994736881380184383522) (lf 10994736881380184383522)) (node (lf 15503843527) (lf 1071984268823871592) (lf 15503843527) (lf 15503843527)) (node (lf 7047258149) (lf 1071971071261786192) (lf 7047258149) (lf 7047258149)) (node (lf 3522847) (lf 8781713142954398154832) (lf 3522847) (lf 3522847)))))) (node (node (node (node (node (lf 548871) (lf 3326245) (lf 8781713156148537688168) (lf 548871)) (node (lf 15772000427) (lf 9371810767442782191646) (lf 15772000427) (lf 15772000427)) (node (lf 57729796874309) (lf 140753327874156) (lf 57729796874309) (lf 57729796874309)) (node (lf 15906709733) (lf 140753058922600) (lf 15906709733) (lf 15906709733))) (node (node (lf 2885804043) (lf 3539297) (lf 2885804043) (lf 2885804043)) (node (lf 1581233) (lf 131953610063926) (lf 1581233) (lf 1581233)) (node (lf 131405666967751) (lf 8707745983091911983112) (lf 131405666967751) (lf 131405666967751)) (node (lf 13429720636300764741676) (lf 1153052357497307172) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 12282159251) (lf 13087637548) (lf 12282159251) (lf 12282159251)) (node (lf 9076653868811560468630) (lf 139651399532616) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 729159) (lf 1153011674492731412) (lf 729159) (lf 729159)) (node (lf 141303419314385) (lf 828759092486406192) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 15100813471) (lf 7822131139562495524888) (lf 15100813471) (lf 15100813471)) (node (lf 17114325179) (lf 950357388916310052) (lf 17114325179) (lf 17114325179)) (node (lf 2056347) (lf 140748629737510) (lf 2056347) (lf 2056347)) (node (lf 1144052310303654074) (lf 1071957873766400056) (lf 1144052310303654074) (lf 1144052310303654074)))) (node (node (node (lf 7158066364012550996100) (lf 3326257) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 59927477723173) (lf 9372026940224896368670) (lf 59927477723173) (lf 59927477723173)) (node (lf 119310502109321) (lf 882793497022201864) (lf 119310502109321) (lf 119310502109321)) (node (lf 6912794663) (lf 8781415881189735350308) (lf 6912794663) (lf 6912794663))) (node (node (lf 5301723147) (lf 3211631) (lf 5301723147) (lf 5301723147)) (node (lf 1089971177395601554) (lf 7822347331036307374138) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 62127843434569) (lf 936836692953399310) (lf 62127843434569) (lf 62127843434569)) (node (lf 69826438291535) (lf 1098969576328626214) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 101715094462601) (lf 1080966176089964602) (lf 101715094462601) (lf 101715094462601)) (node (lf 1531963) (lf 139651802185806) (lf 1531963) (lf 1531963)) (node (lf 1827015) (lf 6789203541226405904404) (lf 1827015) (lf 1827015)) (node (lf 16577880243) (lf 8707718983484380266544) (lf 16577880243) (lf 16577880243))) (node (node (lf 15369347237) (lf 8264979098121896673304) (lf 15369347237) (lf 15369347237)) (node (lf 1441187619047669808) (lf 950360687853895722) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 1843423) (lf 882802294725836848) (lf 1843423) (lf 1843423)) (node (lf 9445881521099733975230) (lf 1062953972912341052) (lf 9445881521099733975230) (lf 9445881521099733975230)))) (node (node (node (lf 13221666949) (lf 3522881) (lf 13221666949) (lf 13221666949)) (node (lf 16040468651) (lf 8265096202707324796972) (lf 16040468651) (lf 16040468651)) (node (lf 13893197963) (lf 8707610875103090622472) (lf 13893197963) (lf 13893197963)) (node (lf 16175145191) (lf 9002812838871671652388) (lf 16175145191) (lf 16175145191))) (node (node (lf 5436219401) (lf 3408255) (lf 5436219401) (lf 5436219401)) (node (lf 3825508373) (lf 109964048269376) (lf 3825508373) (lf 3825508373)) (node (lf 123709085573325) (lf 1153018271159943182) (lf 123709085573325) (lf 123709085573325)) (node (lf 17114718415) (lf 6789203553321033809962) (lf 17114718415) (lf 17114718415))) (node (node (lf 3959676955) (lf 954873085252239432) (lf 3959676955) (lf 3959676955)) (node (lf 1126004372998013082) (lf 1062965519663857672) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 1777877) (lf 1044916484390223892) (lf 1777877) (lf 1777877)) (node (lf 16577880247) (lf 8781713125362212110384) (lf 16577880247) (lf 16577880247))) (node (node (lf 12416508069) (lf 112160387203096) (lf 12416508069) (lf 12416508069)) (node (lf 1597507) (lf 1044957720908464176) (lf 1597507) (lf 1597507)) (node (lf 8302034753247350751392) (lf 855785095008075832) (lf 8302034753247350751392) (lf 8302034753247350751392)) (node (lf 3252619) (lf 1099005860212703292) (lf 3252619) (lf 3252619)))) (node (node (node (lf 11208417415) (lf 3539279) (lf 11208417415) (lf 11208417415)) (node (lf 16040583311) (lf 7822284278442500816950) (lf 16040583311) (lf 16040583311)) (node (lf 15906513101) (lf 7674647250169005228040) (lf 15906513101) (lf 15906513101)) (node (lf 7449960491) (lf 9002866882067200196644) (lf 7449960491) (lf 7449960491))) (node (node (lf 10268876947) (lf 878301993499017246) (lf 10268876947) (lf 10268876947)) (node (lf 34638307581975) (lf 131954281152576) (lf 34638307581975) (lf 34638307581975)) (node (lf 1728707) (lf 792721505279934484) (lf 1728707) (lf 1728707)) (node (lf 132507192107241) (lf 7674728333653995716650) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 120957017735316) (lf 14228414548) (lf 120957017735316) (lf 120957017735316)) (node (lf 69823216705567) (lf 14966587452) (lf 69823216705567) (lf 69823216705567)) (node (lf 614427) (lf 801730904363253796) (lf 614427) (lf 614427)) (node (lf 15638143161) (lf 1098976173398392882) (lf 15638143161) (lf 15638143161))) (node (node (lf 15637881009) (lf 8264961087021922041886) (lf 15637881009) (lf 15637881009)) (node (lf 125908377247941) (lf 17180647484) (lf 125908377247941) (lf 125908377247941)) (node (lf 1892515) (lf 1044939577892864062) (lf 1892515) (lf 1892515)) (node (lf 3375385) (lf 8781713133058793504830) (lf 3375385) (lf 3375385))))) (node (node (node (node (lf 1204357) (lf 3309863) (lf 1204357) (lf 1204357)) (node (lf 15772115115) (lf 7600977379558972555294) (lf 15772115115) (lf 15772115115)) (node (lf 57729796874249) (lf 639585917903945736) (lf 57729796874249) (lf 57729796874249)) (node (lf 16443613413) (lf 140753461575790) (lf 16443613413) (lf 16443613413))) (node (node (lf 1663115) (lf 3342691) (lf 1663115) (lf 1663115)) (node (lf 16174686381) (lf 8265006138411358617658) (lf 16174686381) (lf 16174686381)) (node (lf 131405532684431) (lf 8781587002582412951560) (lf 131405532684431) (lf 131405532684431)) (node (lf 132507057823949) (lf 792724797909237798) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 6715326495144419672198) (lf 878307492667850806) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 35737953558553) (lf 116561923440716) (lf 35737953558553) (lf 35737953558553)) (node (lf 974919) (lf 6567806583544469602324) (lf 974919) (lf 974919)) (node (lf 9445818464107210014896) (lf 8707691961886615994416) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 15101075617) (lf 7822194189957278826520) (lf 15101075617) (lf 15101075617)) (node (lf 140200551833759) (lf 1004417077119418404) (lf 140200551833759) (lf 140200551833759)) (node (lf 6510321741) (lf 93469226270762) (lf 6510321741) (lf 6510321741)) (node (lf 14093884496544365527102) (lf 1153025970560024632) (lf 14093884496544365527102) (lf 14093884496544365527102)))) (node (node (node (lf 4630585349) (lf 3506487) (lf 4630585349) (lf 4630585349)) (node (lf 130304007577771) (lf 102266124582956) (lf 130304007577771) (lf 130304007577771)) (node (lf 7969930299079227113608) (lf 1098966279136378888) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 16040911047) (lf 7010555471708161441828) (lf 16040911047) (lf 16040911047))) (node (node (lf 9961593097067773902854) (lf 3457393) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 3825623077) (lf 8855392020763685584954) (lf 3825623077) (lf 3825623077)) (node (lf 7583965263) (lf 140748226936846) (lf 7583965263) (lf 7583965263)) (node (lf 140203907735787) (lf 1153049059096592422) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 101715631349897) (lf 1144016570873266234) (lf 101715631349897) (lf 101715631349897)) (node (lf 34638576115755) (lf 9372026969911710318676) (lf 34638576115755) (lf 34638576115755)) (node (lf 1630359) (lf 8707664924895688933396) (lf 1630359) (lf 1630359)) (node (lf 7852679253) (lf 8560172052492199690288) (lf 7852679253) (lf 7852679253))) (node (node (lf 1324087979878400006) (lf 7527136356769936703512) (lf 1324087979878400006) (lf 1324087979878400006)) (node (lf 106115691323553) (lf 1044951123436044330) (lf 106115691323553) (lf 106115691323553)) (node (lf 1843297) (lf 1071953479075741744) (lf 1843297) (lf 1843297)) (node (lf 17249067249) (lf 1044942872669356092) (lf 17249067249) (lf 17249067249)))) (node (node (node (lf 1543577607) (lf 3293509) (lf 1543577607) (lf 1543577607)) (node (lf 12819243151) (lf 139649520484396) (lf 12819243151) (lf 12819243151)) (node (lf 100344827939109294114947140) (lf 7674611221371986198536) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 15638257865) (lf 8707691955289546227748) (lf 15638257865) (lf 15638257865))) (node (node (lf 1225023082331226120) (lf 3539327) (lf 1225023082331226120) (lf 1225023082331226120)) (node (lf 7852236837) (lf 112163071557696) (lf 7852236837) (lf 7852236837)) (node (lf 132506252353743) (lf 1044913185855340558) (lf 132506252353743) (lf 132506252353743)) (node (lf 62129856946257) (lf 828755793951522858) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 1532059) (lf 13423370312) (lf 1532059) (lf 1532059)) (node (lf 4094124077) (lf 950349691261059092) (lf 4094124077) (lf 4094124077)) (node (lf 15101272217) (lf 1153025968144105492) (lf 15101272217) (lf 15101272217)) (node (lf 17249001717) (lf 1153055656837546032) (lf 17249001717) (lf 17249001717))) (node (node (lf 11879637129) (lf 9371873814539030609944) (lf 11879637129) (lf 11879637129)) (node (lf 1663171) (lf 140751649767472) (lf 1663171) (lf 1663171)) (node (lf 876645) (lf 1098979474886524984) (lf 876645) (lf 876645)) (node (lf 3547567) (lf 140753326932028) (lf 3547567) (lf 3547567)))) (node (node (node (lf 4899020807) (lf 3408215) (lf 4899020807) (lf 4899020807)) (node (lf 1071961176731369614) (lf 8265042165009354391606) (lf 1071961176731369614) (lf 1071961176731369614)) (node (lf 15906611405) (lf 855758700152324104) (lf 15906611405) (lf 15906611405)) (node (lf 15906726091) (lf 8707745998485074772004) (lf 15906726091) (lf 15906726091))) (node (node (lf 117108257235077) (lf 900809546275553310) (lf 117108257235077) (lf 117108257235077)) (node (lf 93696104703966975552176150) (lf 8265060189303468556360) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 64327135043605) (lf 855771900063236116) (lf 64327135043605) (lf 64327135043605)) (node (lf 141303419363561) (lf 8560226092389193351210) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 10551960982613777399822) (lf 15033720928) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 106115691405471) (lf 127557510103144) (lf 106115691405471) (lf 106115691405471)) (node (lf 1810643) (lf 882795697656070180) (lf 1810643) (lf 1810643)) (node (lf 1108019664322756792) (lf 9002866889763781591090) (lf 1108019664322756792) (lf 1108019664322756792))) (node (node (lf 1044936280432230564) (lf 7379535385880762466334) (lf 1044936280432230564) (lf 1044936280432230564)) (node (lf 8412670170696942895236) (lf 140751649931332) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1990851) (lf 140750240350270) (lf 1990851) (lf 1990851)) (node (lf 3490073) (lf 1153035866970128452) (lf 3490073) (lf 3490073))))) (node (node (node (node (lf 1204359) (lf 3244331) (lf 1204359) (lf 1204359)) (node (lf 33538393350187) (lf 113260301500446) (lf 33538393350187) (lf 33538393350187)) (node (lf 99135754527527676485861384) (lf 666607515668217864) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 16443547813) (lf 1153012775078117412) (lf 16443547813) (lf 16443547813))) (node (node (lf 13624500363) (lf 3309929) (lf 13624500363) (lf 13624500363)) (node (lf 7717969971) (lf 7600959380553625829434) (lf 7717969971) (lf 7717969971)) (node (lf 8781650092566125265038) (lf 1153049057083326472) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 1080994218402152652) (lf 801731997163995174) (lf 1080994218402152652) (lf 1080994218402152652))) (node (node (lf 10330573011789929414664) (lf 12215148598) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 12953526455) (lf 9372026965513663807564) (lf 12953526455) (lf 12953526455)) (node (lf 1777875) (lf 9002776801278559600660) (lf 1777875) (lf 1777875)) (node (lf 9445818463007429755056) (lf 936845484885508144) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 352291) (lf 7084369463003828371480) (lf 352291) (lf 352291)) (node (lf 35738356260921) (lf 140752454975524) (lf 35738356260921) (lf 35738356260921)) (node (lf 1843421) (lf 1044928582776586282) (lf 1843421) (lf 1843421)) (node (lf 141304358985967) (lf 8707800052675719594040) (lf 141304358985967) (lf 141304358985967)))) (node (node (node (lf 1122437) (lf 3506491) (lf 1122437) (lf 1122437)) (node (lf 11879686309) (lf 8265042159511796252716) (lf 11879686309) (lf 11879686309)) (node (lf 8560262142083443753096) (lf 738665109706276872) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 9076870068535266164902) (lf 8707655926492527198244) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 10671480967) (lf 3391859) (lf 10671480967) (lf 10671480967)) (node (lf 4094058517) (lf 123157785346106) (lf 4094058517) (lf 4094058517)) (node (lf 62128917192781) (lf 1153011674090078222) (lf 62128917192781) (lf 62128917192781)) (node (lf 132507192058063) (lf 7010555475006696325162) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 7969714099905612644488) (lf 954870336271843392) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 138001528610995) (lf 139653010145376) (lf 138001528610995) (lf 138001528610995)) (node (lf 6510288981) (lf 7010591491709087449108) (lf 6510288981) (lf 6510288981)) (node (lf 2023543) (lf 8707800048277673082928) (lf 2023543) (lf 2023543))) (node (node (lf 1499303) (lf 105563317338136) (lf 1499303) (lf 1499303)) (node (lf 141300197695665) (lf 140752455024682) (lf 141300197695665) (lf 141300197695665)) (node (lf 1585320401457348688) (lf 97867272781874) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 141304358904001) (lf 140750642249788) (lf 141304358904001) (lf 141304358904001)))) (node (node (node (lf 4765048839) (lf 3424585) (lf 4765048839) (lf 4765048839)) (node (lf 11476983951) (lf 7600896327959819272246) (lf 11476983951) (lf 11476983951)) (node (lf 12249124504285802504260) (lf 792708305234821128) (lf 12249124504285802504260) (lf 12249124504285802504260)) (node (lf 1908965) (lf 882795691481989156) (lf 1908965) (lf 1908965))) (node (node (lf 12013707411) (lf 878304192119652376) (lf 12013707411) (lf 12013707411)) (node (lf 1499191) (lf 8855365002464456196160) (lf 1499191) (lf 1499191)) (node (lf 132506252353737) (lf 7674728318260832927758) (lf 132506252353737) (lf 132506252353737)) (node (lf 62129856716849) (lf 882798990016872490) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 12550627475) (lf 13691543628) (lf 12550627475) (lf 12550627475)) (node (lf 35738356244535) (lf 116009483894820) (lf 35738356244535) (lf 35738356244535)) (node (lf 761931) (lf 1153035863748902932) (lf 761931) (lf 761931)) (node (lf 17248985321) (lf 8707691962986127622194) (lf 17248985321) (lf 17248985321))) (node (node (lf 15637733513) (lf 123155503644696) (lf 15637733513) (lf 15637733513)) (node (lf 97926681115941660810297348) (lf 116012436029500) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1892581) (lf 114359947362364) (lf 1892581) (lf 1892581)) (node (lf 3293449) (lf 8560172060188781084734) (lf 3293449) (lf 3293449)))) (node (node (node (lf 10268778631) (lf 3391835) (lf 10268778631) (lf 10268778631)) (node (lf 4362477613) (lf 112162400469046) (lf 4362477613) (lf 4362477613)) (node (lf 100949364644900102929465414) (lf 1062924286098374664) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 16040943787) (lf 8781587017975575740452) (lf 16040943787) (lf 16040943787))) (node (node (lf 2080579607) (lf 1080971123556745246) (lf 2080579607) (lf 2080579607)) (node (lf 101717107957911) (lf 113263120072776) (lf 101717107957911) (lf 101717107957911)) (node (lf 134704738771093) (lf 6493992585651732906004) (lf 134704738771093) (lf 134704738771093)) (node (lf 141303419363505) (lf 1153049059365027882) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 105014166282383) (lf 16107724912) (lf 105014166282383) (lf 105014166282383)) (node (lf 140200686117047) (lf 130856044986478) (lf 140200686117047) (lf 140200686117047)) (node (lf 1827019) (lf 1071946882005975076) (lf 1827019) (lf 1827019)) (node (lf 8523833459) (lf 1153049059901898802) (lf 8523833459) (lf 8523833459))) (node (node (lf 1044936280432214152) (lf 102265185058846) (lf 1044936280432214152) (lf 1044936280432214152)) (node (lf 13893181639) (lf 140751650029648) (lf 13893181639) (lf 13893181639)) (node (lf 7315726437) (lf 140750643003460) (lf 7315726437) (lf 7315726437)) (node (lf 3440927) (lf 8781695128555888640080) (lf 3440927) (lf 3440927))))) (node (node (node (node (lf 1335435) (lf 3506477) (lf 1335435) (lf 1335435)) (node (lf 59927477723179) (lf 8855446048566051340318) (lf 59927477723179) (lf 59927477723179)) (node (lf 114912455614601) (lf 792721504474628104) (lf 114912455614601) (lf 114912455614601)) (node (lf 7449944167) (lf 7010528450110397169700) (lf 7449944167) (lf 7449944167))) (node (node (lf 1679493) (lf 3244397) (lf 1679493) (lf 1679493)) (node (lf 133602945163411) (lf 7600977394952135344186) (lf 133602945163411) (lf 133602945163411)) (node (lf 53331750412365) (lf 792721504877281294) (lf 53331750412365) (lf 53331750412365)) (node (lf 1067481769849749676) (lf 936839987327369254) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 10330573028832560971784) (lf 864793393975787578) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 12953526425) (lf 8855446074954330406990) (lf 12953526425) (lf 12953526425)) (node (lf 1777815) (lf 7674638249566820237332) (lf 1777815) (lf 1777815)) (node (lf 16577896691) (lf 1098975073886765104) (lf 16577896691) (lf 16577896691))) (node (node (lf 1400995) (lf 9371765728147973521432) (lf 1400995) (lf 1400995)) (node (lf 11806208975238779568176) (lf 950373881725190182) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 794719) (lf 801737501433020464) (lf 794719) (lf 794719)) (node (lf 140204578889919) (lf 1153055657374416952) (lf 140204578889919) (lf 140204578889919)))) (node (node (node (lf 1220741) (lf 3408193) (lf 1220741) (lf 1220741)) (node (lf 1062946280693907620) (lf 8855355984270085161004) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 13893214411) (lf 8707601867903835865096) (lf 13893214411) (lf 13893214411)) (node (lf 13282160193960349040712) (lf 6789203550022498926628) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 927828394254614662) (lf 3219847) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 7852154901) (lf 7600959383852160712768) (lf 7852154901) (lf 7852154901)) (node (lf 6510223433) (lf 8707628892800135020558) (lf 6510223433) (lf 6510223433)) (node (lf 16175194319) (lf 8707655929791062081578) (lf 16175194319) (lf 16175194319))) (node (node (lf 7969822190145161560200) (lf 13087801408) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 138001260109995) (lf 950356287525617672) (lf 138001260109995) (lf 138001260109995)) (node (lf 6510288921) (lf 9002839851673342902292) (lf 6510288921) (lf 6510288921)) (node (lf 2089207) (lf 8707908134668730171440) (lf 2089207) (lf 2089207))) (node (node (lf 12282290311) (lf 9371846792941266337816) (lf 12282290311) (lf 12282290311)) (node (lf 1153027620231119024) (lf 950367285326413872) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 123709622460577) (lf 1071954578587369522) (lf 123709622460577) (lf 123709622460577)) (node (lf 1157564758318907584) (lf 1098992666072973372) (lf 1157564758318907584) (lf 1157564758318907584)))) (node (node (node (lf 13355786375) (lf 3359055) (lf 13355786375) (lf 13355786375)) (node (lf 16040419471) (lf 102266795671606) (lf 16040419471) (lf 16040419471)) (node (lf 15906480331) (lf 8707655911099364409352) (lf 15906480331) (lf 15906480331)) (node (lf 16175145161) (lf 1071946878650122276) (lf 16175145161) (lf 16175145161))) (node (node (lf 1220629) (lf 1144003925751349272) (lf 1220629) (lf 1220629)) (node (lf 34638441930791) (lf 116561118134336) (lf 34638441930791) (lf 34638441930791)) (node (lf 1080987069898670280) (lf 8781587005880947834894) (lf 1080987069898670280) (lf 1080987069898670280)) (node (lf 62129454063665) (lf 1071950177185005610) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 1319061) (lf 1080977173353726030) (lf 1319061) (lf 1319061)) (node (lf 69823350956087) (lf 122607358967856) (lf 69823350956087) (lf 69823350956087)) (node (lf 680011) (lf 1153052356423565332) (lf 680011) (lf 680011)) (node (lf 16443449529) (lf 882803388063383602) (lf 16443449529) (lf 16443449529))) (node (node (lf 12416491657) (lf 94568603549726) (lf 12416491657) (lf 12416491657)) (node (lf 112713432342661) (lf 129756532932668) (lf 112713432342661) (lf 112713432342661)) (node (lf 1876131) (lf 134151156957244) (lf 1876131) (lf 1876131)) (node (lf 3408145) (lf 1153035866567475262) (lf 3408145) (lf 3408145)))) (node (node (node (lf 13490004101) (lf 3440993) (lf 13490004101) (lf 13490004101)) (node (lf 1369155863667154988) (lf 8265096208204882935862) (lf 1369155863667154988) (lf 1369155863667154988)) (node (lf 100949364644899552838074382) (lf 7231979435594699227144) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 1941613) (lf 1153049058962374692) (lf 1941613) (lf 1941613))) (node (node (lf 10671562903) (lf 1144021518340046878) (lf 10671562903) (lf 10671562903)) (node (lf 9076653869361651925158) (lf 8855446071655795523656) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 9003002018649834406036) (lf 7010501419716539875348) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 132507057856689) (lf 6789203556619568693296) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 8191210140627843072142) (lf 6862900447727854010392) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 12819325111) (lf 950352990869733412) (lf 12819325111) (lf 12819325111)) (node (lf 2056403) (lf 91270203015206) (lf 2056403) (lf 2056403)) (node (lf 17114816747) (lf 882806686598266936) (lf 17114816747) (lf 17114816747))) (node (node (lf 10994736873683535806474) (lf 7822284265248361283614) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 13893165191) (lf 140753059340392) (lf 13893165191) (lf 13893165191)) (node (lf 7315693637) (lf 1098992669026058320) (lf 7315693637) (lf 7315693637)) (node (lf 3178789) (lf 9003074071839315427408) (lf 3178789) (lf 3178789)))))))
set_option maxRecDepth 524288 in
private def p39727 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x21e4427508186a61ffa83fc45f08de162283dc3f90869416e22e8588a02711ac2c44c918cca1a1a645c22d042132161fd802698cf0f2427783d6988b1b2c34b4c198a8a14ca3b9c04720b51dae3b5851d0ee5225645c8894914719ac34c488d82b2055c013483986da0d0240ac8170f8e41e23e0c7c10015204e3098698901b187c3f8c6d50c790fc61e5846d07e11f3e1e4860309de0f623e2c19b202511a6234845b0b110a6608e87cf0fe10a5e032853283570f2c1f8406980d214ca003c297000e0c9c0cd87c5035631ac4098c670362324416588148363066c83f41ab8f8a429c3e28297000e066c64881ab18ce31cc40682d1189e20e460c41ab83c2322c2fc81c7188a18843e28297000e066c14c8295057e306402281ab0c2618646468c85079220e462786650362175440588bf111520e680a8297000e0c9c0cd808d0421205660c804501ae06ac2ed82a89013066c83d47c5852e001c0cd8231189e1f14633880918d631cc406c3270656320417982a505461c8c06b8c9105a23062404c7c518ce0a5c0038327033631cc16182c5183232443e6c0d7210d1f161188c4f052e001c1968c728f871f344514353917a202214bc19b032a065c0cc8c45189e319c0e38c6b06a631cc16182c51832324406b829686a7065462281c718d60664633819b210230640229090852f080c843400786a6319c0038c6b055a31ca003c35318ce203400382332126316c0f08c8b191a1b6c2fb81c7188a1884847909318b607846458c8d0db617dc0e38c450c420b9464090b70f86202412d81b300aa3042003c80d1072078464581c7188a18841a98c67189e42cc8588297102a1f1440581b3000e42e464685f7111942e611e880ca16b1ba4649480d80822032847c1b1111f42e4404480d86a6319c0cd81ab0c2e324415c8c728f8f1f1c406488d991e199440d85d50f9a223a41cc2132126316c0cd80410356184c41c8c8c9027066c15882b318323244022861703550d4e8498c5b033642d460c8045102606ac30686131916323436d888d06a620e61128c7286a709fc41187c510720d4c6394c8f8cca07f2446d0b51832066c02288130356176c80886171922424c62d8c73058a0e6463582f31901204e85a8c1901ae01140cd90c5189e423c4098c6b038e07848598c4519160b5c85886212022205440b85ef0e321c8c3c187c50f8e3244405888d0bf206cc83c8007009630442ea80270cce05646478267068d204e11e8812a18f1a5c850c66d0cde1622409d0c5189e42c440987c3104231cc64682132126316c162839d192209fc36d90a1191542c610990b0a11f431485a8c1901ae066c84382a319220b5c859908f18d542ce62782132165431685a8c1901ae424c62d819b18e6080c84382a319220b14635831305e632041cc8a92a18709fc860c809117a208285fc10d060942f63e388950c7942068408c6b18e60b44648831b2177066c30b87230356003c15350b5a10242d463550b98f8642de448863ca16b31cc1688c910eb6324a859c1c703c2311464586210362202c3e28815216307f4332823d191942be2028642a1431d5c6495093833608dc0ec8c6b212630641658c910c2e4282856c80b215722fc40a50a9829e0d12853c617214b066c85050a3833606aa850c0410355427e1e580490c320fb284ec3cb009218641f745018a8e140284dc1950361426645e8812a12f057c61450958e860c0c28f876ea127011411b81d918d6066c848c1ab0c2e3244847c2c518e5423628f8304a1171514844c59b09fd421e39182a8a10b227c401c8b91005420e33d8097042142061618c72a0ff185c39182a9001e06aa83ec685102622f444d507b85460a9400785db03551a862c985430b8d1a7634e85d90d4141e60cb8055036541de3ee9075918a1fca838c5150fee22ec4384af5987631cc1668c1895db41c45768af109462bd2576c4bb095e2bb2839c1a10296053c1545071898212d42548b0aa0df0b3c1698c16a0db014431081b2a0d7025c2c450698b4e17042df87a50b061242833c5a709ca150c29950658b4e15343dc85c8a0c7169c263843f09253e6e0a481789e1f16a48204f0d9e1a1b7c36e8f9a9e1b3c3436c8f0ea0c319cc364505f869241763c287830be910de818818102a7054c0134431886e146c218505b879613e430a83f0a0b3066c30c81aa8ce719d43398588a0af154c09d50558296053401350538aa604f2828c87d0c8b230443546438c8a1734321504f88761142826c4470931412e2d585330f3e1622824c38507222a72286c5130a1a1e32823c5a907ee10fc2628492a08b080c140826ea087169c265904187ee125a81fc3f70b4e132c249503d8f021ea281dc5a709a216542e25039887e11c281bc5ab0e961e043d6825f068d40d63f988c50fcd0d0e18e8555027904fe3c687fb110a233209ac13f0a3e04d21a0c3430b0e0d02819c61f0cce1ab2818c10502a20602817c15502f540b61858357052a0bb208dc0f901ca046a815c52d0a3a40a6040843285ab0a541a582d4a04f060c80f502586ba4072811c6d30d9e3f0a810c59f0a6e16342da501f829205ea80ec0fb02d9406e2c784b908a140662cf84c30a7e16e280bc58f0b3e12e42d8c53f0b61022e045808f0b1140562f685d9202701140d5501181ae0a9a807c1930345) (ReplayFast.packedGroup 6 0x172a2e4c5a70b91171e2d385c68b8b169c2e2450389ca140a27ec4e509f911261e7844887d70f2c1f543ed87960fb2249c5a90925100e1e684028423067c10844958b521252248c5a90921125e2d48496893316a424c47ad8b561eb23d2c5ab0f491ea62d587a89877001c61d42a983420aa2155c1a105550a9e0d082a68547068415142a583420a92808c1a120210d0e081834282ff16b40bf501f8b5a407a0bcc5ad02f105ee2d6817a82fb16b40be47a78b561e9a3d5c5ab0f5547562a591d4a3530e048d44375830a0dd28aac74522a943460cf90d0a107067c841503b8a9640ea818c5ad2061479e01390ff01fa04da0c0c5ad030144ee2d58355227547961fc8532a3c70f4c20951e182d6159c23c51df802e03ca8eec0f90b6314fc2cf811d22d616c214cc299110d476e2d483f70a65476609c81350a6201b43b78639082d475e16582d31c9521562d5873f10a947562d3859509a2171a42dc88510b513562d384d4a3a71cfc3d790eb8b5621563c090ea88232154208502f81fe40ba2dac59f0b69474621f91cf8b2a131c23851cd8b4a03dc0b651cb81be045286cd0d9074d472641e83a490af22ec42b486ba2d604523f5c7eb117621041d147fb8ff621ac1cf51c78d7e410251ec49d1479230e46285a311861e328e2c77b0b460d9439d878ca1db43b48e1c50b0a1204fa8e0c743063a1dc2820c5ad017a4102279c4e309e5468e2d291a28c571dc43158532a37f1cfc3b647c9801621e43e451058b4a44128dec0f7023140762d28369203946ee2608f34909303443f2c8490fc9217e8b487e0823f231442f4115823e142c08a51b9823246de8b4884089f7139427d503f89ca40fa8dac887108e0ea2457c8b1115d46ce28f85310ed946c641e83a6a1bb169486e51af86b203dc8d6c3a321b643e281bc38302aa40dc8d451ab86ce04fe2d1813ea207168c88151a98b5a042c0aa818085ff10fc2c442fd85fa14c417f413f827e05b28d3c0ed0206152409c51a58ae615d41a251078b5a441a8d1c16d2343436c1d3508b89ca422a41ac8c11069467e27183d309e1467601b80a290572314415510f8b36443a8cdc6c1232d46661fa886d918a21b428a51978e8a1d242fa5195a23a0e9a844c4e52111464e2b4910aa323169c26b854b0b89211e4248846a31f232c432c8b110c94636039811ca05f16b41c4902ea2f7169c0c3917aa31701cc8c4c0e5022d442682e9108a30f0b2c08b518586d60ef21bac14906e9460e2748588a2130dfc1a28347053a44228c0c4bf22ff01cc57a517d8116009a8bdc10b0716407a8bcc0b1004d13562ca84d50b8945de0398116910716b444151758a7a12fc2d951358a5214c4441c36f205d1fce41e8845118a22143f98883226a05b2882d10501ee221c0b687fd90921ff28b9c74306fe0c028b8cdc51bbe0b246b5516f859e3922416c8bb105945b608c916b90fe45a645d87eaa2cf1d0439e85f4a2cb15348b1c597229d437686e816ca2c314543f388c510d9457e41e8845118a22143f9888302da156c2da515d918609f4462915ca2030d7c8809114a1b34364461515d907a0e828adc5ad22b5409e2d680ff070a409a8adc385205d435e2d6838521ad45662d5837d203d448e89187f2a2af1dfc3be85f4a2ab13a43be872a8a03139428051538ff621ac1d251518b561e041c487ac89ff13942cc84fea29f139427f44fb87b613ea8a6c6070d31452e6e3839d1b49452627284faa28f2214441514581ae0a8a8a1d0350231450607b90f8a27f0294066513d8b560e4489dc6bd0f5544e61668d24a26f0fec29950e78ca2439a89ac50b0b6944ce1848770a2631cc4399912f8d821b0c2fa512d8c121cd2895c2951eb944a635786b50be9449e2aa8138a24b0c3417650ed8b4643b2891c8c510f50dd62d68375021605ea876c5b510f623143f988c321d943962aa90e48fd30c443f450f18a76138c8784831909220c2890d021223f0e8c88ec88310d7221442247e989c614ec07b80e502321f9c3f488c511821fcc435816d0ab613d288dc5510cb61dc287bc5a70a9a43da88cc87b222f231446151158b461cec1af878ca22721ec810511187821d6c1de510f81da059a886c11d0586045a885c5a30e760da43c65109841e17d2883c381021640ba87bc18f21ed441629f85b4a2071e34880c8c3118a20f41d150ff81d6039c01350fd8b4e165c2e450fb87ee10d2879c53b09c6163487950f98b4a0d640a3816ca1e7039487950f78b2e1ef42e4485590d6230442a50f589c614dc879c4f520a24082878c4f5023243be43588c10fd143b60b685130f1943ae1c387a686e31e0439f85ab0f660dc43d350e981fe04e2873c73f0b56191c2fa877f0d5e1e92872c1030271438e05680cea1c3139439986730be9437e44287faa1bb0e8c86dc7f321b3231441e50d781fe40ba350c5a70d4143562a3876c834700d40d150d38a8a166c27e503f8b320f6c27e4635888e40fa319c6350c6614ca06dc5e90bda036c15447ef910a1fba868c671011a08d41084095812a1622867c5550275433663590cb800e30ec1608c72a19319b483f50c58bd21a623e6c1a10f9942e633390b0a167018429950698a36147483450b1810e07fa84bc74321271544330876e95eb001c84b8af4a123068439182a6a11f068439482a6909f)) (q (ReplayFast.packedGroup 6 0xa6c013531f8f4e1eac8df931d8ee21dfc3be86290c1217d298dca49146206144ef902110fe45a407b80e5022e4c660398a38a62f1df439a5315a2ae1e92989c3632623051c43d907523e14c3e417882d21be4c36464901ca1db051c1b3877b21d94c2e30990a48cb306dc0f7464f8c9e19642fa5309837207b2983c60f0cd617d2948d291149146fe3d991bea52328c44c783211326292c2c69021030a21f443f89df0c8a45a407b80e509ea046408b872d25214c163638a44a60719641ee842ca6031e041a25295815a4a5423d52ff8cc21dc297ec20f068d4bee05680caa5f302b40b5529180da044c948920aa5ef16742c45287850e0efa864c147250d291e220859d08e2056c864499186e60efa4c7c991131e14fc52349918a7614dc4c852f590a2201a979c65d0ed54bc630883eca5df100c29952ed88c613f28ffc0fb23fd4bae051800d017d4ba694e816aa5cf1ec48df52e5a28e16d2971c0ad194d4b863c087aca5bf14b421a52dd836e07ca96dc3f709214b6603b8101026d4b5e8a385b6a5ab01dc08092a88e571cf439552d380860faa968c53102714b3e021861507dd4b36056816ea5970fd487a52c98aaa19741928770a58f163429b84b107a64842962c65d064a1daa90ad21509e94b0e0c092c1816202dc01352bf814a4af6264843f24354aee2ce905502cd22c61fa88b0a073132481c52b987061eb295bc7af0e7e1dc295ac1b900d54ace39f87a4a5630a7439552af8a3614bc09d52ad8cae17d2955c43f09314aa62aa92a7864a04ea952c61903554a8e298813ca5432194440529f81fe04f294ec51108f14a6e1b1814723e1479e08091e6a5331a9494bc47d08f6144494ac56702d54a4e1fb84dca5230f44279528f8cd61a6a946c05d03dd4a2e44888750d554a262968498a50f0d9c8e6528580860fb2941c729202121be2d180f90e7621bc466878aa503165c832527f88ee463c3c5527d991607da93dc0f7015a045c431d16910c549e604480a2a4ef14c40bd527589ae49ce2cb854b0b8d49c60a4926f82160e2c0bd526b87ea02b49358862a4db042c7cd526b90ae1052934c0430355499e1e880df09f94996288811ca09f0f4482752638e861dc2930c03d0105497e0528180a4bb19848f951ff828e47fa92dc059010522c605688b0a4b30e4492bc7810f4d49563d387a506aa1a8c0b8925388f6494643287f8a26f018489b50f181ca43c2927c52d0ee149361c591e0a49715943c552498ad21e32923c20d068d491604580a2a4871f9c8c9d075222e40768c9901c917b150c45e5241888a1ac4248523f8cc617dc31f923d8d0a21e4449523b867e162291cc155030148de01c8082a46b10fc363849490c71fdc43188b0a46714ec8c4521f86d2487c8855231806e028c00a8082a45f19cc2468448a45b03e4186811ca45718f44398892a45300f41f55227814a032a912c3db02be434a911c60f0d31488622085889177043445d521f919a437c0b8521d8a9a1ee42e2521b8d7e1252828d05109e1486643d907502d5485e88c85b4a42b191443e85b4a42706b40f8521189e6191443e85b2882316441e9841109e5483e0828026a41b14fc2dc520b8aa21984870d0e1086548260368412a40f18541f65205887e1242901c54d2403165c2e351ff8ef60d8c09f51fd8ace11e28fdc5fd201d47e62d9905109e947de08280dca3eb1d6c8a751f38c160fb28f0c1b7060942fe0de90bea3b306dc0fa51d7823a45a443f85b8a2eb41d48afc87b0b7143d621d8476a1cf18e40fb50e18a5a1dba858c1b705f941663a1876e991f0fdc2164c8b807200f427e48c5821a230602f8532917f0f9c8a448bd8b26171245dc107004d22e62aa91d8916f1cc487048b18b4247822cfc59f22bd1fce2cf87f2886f16b421b48ab8f5e439a3f4c58d21e916962d287e8914b010482c42d586160b5208dc53b0235227616891d69133167c8ba41a38c0a068a445c19f191522260ca90b0910b065c647416f8b4a05ba0d7c195035d16e62cf85b8836706540d941ff832e07fa0fdc19703f507f60cb81fc8403065c10043d587920f521ebc3c907ad0f661e483d888f3168423c44f589c613d2278c4e309e116de2cf85b68f1b168c3c641738b4a05ca0b5c5a502d505c62d281708f1f168c3c7478b8b461e2a3c9c5a30f2511fe2d0847e88fb168423e44778b4211da23dc5a108f521be442886e8fab22e43ea4873917e21ca426c8bf1099200645f880090f322fc44e47e391621f8a438c8bb10e11c76460871c8ad723042b548599182216240ec8c1103920ce4628832907720ec455487790762262428c83b10a11f6e43c87da8faf21e43eb45d5917a17523e0c8bd0f8121d645e88a48e3b22dc38e45d591121752439c88b0ba915ae43b856a8a2b21cc28a487190e21452437c8750a291f2e437851480171f2c00551ab8ef6051c8d541b5832a06d28f8c0fb02db16940b651ef8a7e16ce2cf85b2a3db007415451eb8e46036417b82a689f715142cc84faa3d305240c180ff02f51e462d18790a04b169481251c18aaa47028e3c4cd238d439618e90e4a28b06848a250d389ca434a3e7c0330f9d42e60cb90b8a12f0c6c84b4f9b8b5a3e6a843c1a1210d40f62d5903ca09b16a482643e987960fa21f7c3cb07dd1cae274872a81bb13ac06e45cb8b4e) (q (ReplayFast.packedGroup 6 0x169c38587bea92716ac2d387030f7d52462bd857926ed523e13486310d91523602e805904d924862d585ad1242250c1b388ec93f727fc1e989faa91302b45a6547b8b5616b4a3d948913da522ea398a06a91351ec2d585ad13c629b4528c36714a1521e40b862300aa1f1c0da54858cca07faa41c6630d09520623a9032a3ff1cec8ff547f8daa09faa3ec1bb03dd51ee2d6947b13c30d841af835b13c151ee2d585ad28f629841ac89eaa8f716ac2d6835706ba27e29bac57b0af216ac2d69375072551e65b38b5f073a2d8aa3bc58d21d927b61b4836513d951d6028945ea8e70d8c54a547185be426aa37c08703fd51b602881b4a8d716a42d68089289951a633381fea8cf1b54a32c61f0c7d518e19983928f970154a2f471d8e3a1f2aa30c0550365517e31181b2a8bb1b2ca1c468d8d1a17d2a2dc089017d516602a86210365515e43d93298a6e4ca2a2ac4ad0b71448e8918170a8a706cca28c63f289f21dc408544d80b202faa25c54f0b9151262aa877085d70b0c1638e6085d30bac28982e8824304849cf5447805a403aa22c61304661a7aa21d09f07da00f40fb5441884a427a2e6c5cd0ba21a12a1fd43f1a4e0b3471f543f856e0ad467d543d87ea129423c543b817a46a2a1cc66b0d2d50de6ab8e7b058e3e6235bc6b707fa1242a1ac599087e132434783e708e150ce214860b007a0fba870c55121c150c60c69274a5f7128c97d542f8c0e183c3b4542d8a7a16e2a15c5070a2216cc891816ca85312ac35294270f16142428785b3254211daa13c8cb119a21948a384770a0e16ca88fd11f0b69509632b876ea84700f4305842907d950867cb8f0b0db63e52702ce091b5e1b6c702541f81da13f2457c8af110150760af84fca837506c76d8e5b042a3c62a0dd41b042e0884711541b9c6a086c75e541981ae0aaa4adc46709b925564aa895b1cca089472a495b8442088c7d349559c5e3c9c1138f129297256c4aa894b096e25124aac4bd096225524adc96d1292129c4ad51f98a6e47e2a0bc7e5110d505626385c4a8270cbc6ce5411850e0f0aa07c5930a861722a06c4b909862712a05c155068209140be540988f6501e2ab85b2a80b1ea43d5874922ad4dae32f936aa807163c2d940b98b1e12dc2d940b3817202cc0135401818232ba9ffd3ff09b1002e00583d6a7ff1c5c245870ea7fb011402484fca7f7166c8a453f9a68a16d29c9d39310f94fde2cd93a8a7eb192435c8714a7e7159423b4727854a1ca439387a6a7e331f49edc0c119a945e69e493db203e05240be80f1021245e29f7c5730aea0d1a9f6c65f08694fae0dd8636888f111c01353e9892e12542978585030140fe2a2903ea7cf19bc22453e58a8a10d29f1c0dd004d4f8601f804309f94a0e1a3928306814f7e30381f082a74f240bf817d0212054a9eed1970f554f6e2cd901f2792052428f810902fa13f40448043004d4e460209390a3371e9c8cd87a8a7b314fc2da53d790ee201a9eac1490b3a059a9e9cd9f1b460cb46c453d18d7e12629e7c58308e14f360aa817ca74f147c2978432a64b4c948f84d678bfa403c84081b299d333a49d382bb056e35aa674cce91b6e0b346b352158b1a48529e5c73b05d947de97a83d482a305448fb4883820a220a9e4c105203d4f1e0a48166a78b1f5c44b51358f0244d43d353c3891613729e0c43b08f54efe1018340a77b160c3d453bb8d4a1e420abc157054d483e084920ea77301cc08a4d2b856a34aa9dbc36d078146662d09198a76b1af438753b3817a05f29d8c06d085d4ebe0a584490b114eb6351837b0f554eae0a58166a753053c0b353a799da0ad4672514381f6450c8f8527b87ea49ea9d2c21104be1dfc3d653a3842a088c1108edca743086c10e8f1aa73f035408751df801a477a9cec0452737185c851539981ee450c8e6527b80e649ea9cbc5590b6913d62c884f4a72b124c1338490a727216422a537d832e08540d1537b84360884762516fa6f64df48b78f68a6fb0ae415e8e62a6f73a249bd8fd29b834df46e053818e764d7e9af85b2a6fb4df415c9380a723184c11e90a2a71f45b480b538381f204626e0cddf270637029c6ca81143a0da4598538b87a613ca9c4c72720214e1e3919010a70b021c0fd5383856a35e29c0c2cf1acd4df69be8db6a6ff133c2e5537d857a35aa9bdc2b51ef54de61b6937784060d1a9bac20306914dce0568cd4a6e3082c2fa536f807e03ca418c831119d1fbe3f78118a6db152c2e4536b87ee133421a5369898616da9b3c35d01f6167c1d15301829e4c029b2c3e301e2434a9b1c7c30d094d8618b8743265d4d7e461887aa6bb154432d842ca50f0c4c943535b850e4762005c85100154d6603d8026a6af02f424c53558cc21382409c67110254d4e26786bf0e294d463a59338a69f43240a383670ef61fd43fb883522d24d3608b910d023a0ac4198534b81ca4d261868118a68f40849a2d19310f54d0e2648494a68312e425f8a32a67f0a9c00e800f01454cf601e81aaa6770f3c2c453398d7a1eaa99bc87700154cd635e903ca6670c5c1458990a663221c3f280cea65f1eec88d532d85164cae1b683bea65316342d95327a53628ba992d1232041263e518818f131e292a991c37b0d8e1eaa98dc62922ad4a462988180931f4a444c7931b13254c860db90bf05fa) (ReplayFast.packedGroup 6 0x56ae0ae8588ab53088474255a78ce2084222bc2b51ca1114e229855708ad5696ad2836706c62a12ad2cab906d2296a6a7cfab1a9e0b3473455a3837209b2ad0cf07056e3bfaacfd5990c2216243c28696a3e7108c8f9559d8c321f12acdc14f0f020d1aaccc6110cde1a5aacbc2870779565636392e0ab27178434b5591808a03caac7cc31280350046d9554b8506552aac6c7210f0d562e1fd807b086556260dc81f093a702b423c49bf93a60f4c4df423984721a72083c1b705fa0c1408382a8ab0f22ec01381bf837e0c12ac2c22d2add560e30a9268ab031d2c3d5557f84761a72abec5190b1155ee2d59083011a16243bf8210aaf306dc13455778bb617a434b557585160f12ab9c3fb086955c630990a2a2870da48a1556f811a028aab6c59b2a7b422ca9e530d8fee4c32ab5cee31d8a0884714556987fe1262ab3c3ab1bc155962cd8588aac7080c137556183b6398aaafc5a907ee3062aaec20304d5556e05d8026aab31c3c35f84d8aaaf0b3473d528da51a07daaaacb0721922a6aaa9c07314e155461fc86368e931d2499c554f8d1617d2846c51d21194a369468082aa9b0dec99c554b86e60ef29a8c3770f6e4d42aa4c28b078153d626694f4aa8f127c56b554581f24e3a9d2c149203e05f404493a4a52710cc94984309093221c25c8848a0a312c41e990510b65550e24a849907ee1382835c5ab0f0241ac1a3554185060efaa9fc04329d554f684f8502aa7712e4a0154e98a9253a29adc31326b554e6a758041006e07daa9bc113019554d65c2878ca2d745ac9ec55338a3a147ca254a6181ee46aa4f5c35d06b229824f0c9e113d627e287dc54b099643ea8d0d1a102e154c66e385c31f1954a6a948f4aaa3f547c6d0552f869646baa96c35104ee0ea286ec36121ba15a4881514381f204648a187e70ad2445c8854f4f9e9e36c42e18f3aaa57051c1ac91a2aa5336b42e18f36aa4f54846ed535981d203c4013464f8c9e152c26583f7085a10d401e9358aa4b368ca91cf210b863c5aa90cfcf0b863eeaa8fcf0b0b863c42a8ec6811575546e324865322ad546635e838d04e1545e9b78166aa2b38dc9d08ebeaa270e1c3c08cbe9edb0a040db88bb040a09a2601cbc917f61b546014cbf829e4dda65accd1196a086c65f4ecb9d963b947b6832d1f4d3b2ea898edd06523b2aa89c32f06563d92a88c2110bb2428aa87c3cd09ce14ca9d7c01d09d64ebaa86c6810dc1542e12682490f5954268e78549240e53a28f3c51f23cd541e12182410609541607e80dcaa073c5471882271e614b4628e92d0aa03040403552b587f64ad2a7fc1a1033a0c0aa7ecf151e3e13bc68e49eb86b227aaa7dc435085e182c0d554ed8b361524a7654f99de63dd41968fc0a9ef231c41a8330a9eb1afc96d54f3871a1d2c08194f186324782473c8e511ce009aa77c8f911f6009a09bc10100f204daa76d1cf29d218549f083eca9d7083410180a2a9d303b484454e7870a4f32a10c54b0996171a9c5c59127154e9608480d5004d27ae1ab835b13d53c367869420812302449d2521f81f6487a208c539082108be338822e93db0d7c4f651f98b1a47e2a22c67128890bae16582eaa26b0e2489a53a1842a4e8208dc30d023553562d594e6a63b185498e54158b2a5052090c05b02414b9e2a692e68347064c0d152118a6e163490854b58a8652d25d5c18d17554fce35293f30f1d20de1988837106a437c46394d4888f125c24a83ff088d44a60a4818302cd1d263a4874522ae44a43d44c1989ca3062917c589012648ba874c18321d1539e27383cd0aaa539639f8532a2971deca144399a2960e5c1cc8da0a9c73bc479b82171f75259629f853b12c953863dd83c4a9bb5374a7082c5059e393aa70cf851f9a0b2472e54df920e25643408976a9bb3e7474182c11f99507e2a393faa39f166ca0f490987960f3c8e749038a86164c8a44901920224243528902a8930c8c39f87b32891536e3c38588a37f0c8c2aa91be9fef3fd479a86d11fed53662c6935ea9af0f2c1e68553086553560a394d386ce53463c694cf8a2605b219cc3390b1140a62a983cb079a197c81454c38e96530a966c367259953362ab847aa83f1524a0f53938b1e127c21d939326514d761e583cd26b9532e2a394c98b3613f2a63c54709f953162aa84e7079a1d0ca61c1030a6553060568ca0845f08bc34d54bf821e14ca146c28d214552f649a83d3126d222e046888aa9771ebc9595439a8721a5c33687a4a973133464754b78d4618e438754b58b2613f2a25c1b706fe0c1298ec4f907dd4ab632692aca20b15343d8873f25ce1eac98e87a69757165ca254ba384b207ba5c5d17502e12e162ac856922092e065c28b8b175608845c04b8b842e2e2a5c2cbbb170a086c5d154b386da4342a4fc00d002a028a5c9d49f172608841138bca97272e141128b9287e3010c30883f0a9632e5c5f4822117a15296a528b8ea95f1ae435985f4a95b06dc1814b5f96be2d9c1128b74976f2edc10d8be892b716a42d3895a980f16a42d38bf912b6301aa55cb6716ea089c5ac54a98342067c1a454a796be2d9c1108b58a0db065483654a5978608845ec54a3a7ae18f2a50c19f042217ac0134b8b842a2e2aa4fcbe11776088c5c5549d8b1e43b2a4dc66703f952660978190a92f051c8e654958b56)))) (q (q (ReplayFast.packedGroup 6 0xb3469d55b18a7e475cb5855578b3a05a42d781910142027c1f3903f061213fcaab82c302260b1c61b8e6301060eec3ab95b0aaaf5bbcaab8d4c87cf4e6c1f390a2addf4e6c16182c11a0e555e1d983bb2aad4d6e330935aad9f0db4b2983170e865b3aaabd39b06120efc3ab928ca30f461c08e4d579aae3f04aab82d127364012b76c1690b5e0644b75c7bb2dd30c8499656e789d613a41535557aaae3f02b72c03b27354fce3c8850f27e55b8e32e91d8adb31f9c8b4907510fe5b62b70c3d12d395b7e82382532d0d5b761a38589048a091c2908498adb710fcab450dfa28e437cb6cd3d90ab64732b6bc53f01ee0da439d93f9170a156c09f56d58e7604fab69c7430cba54cc3b744ff8a8e13fab68c65b08615b3e04d809f26414b5e96b88ccad9b1d5c0fb553781ee221c3f2887f22d254dc08e56cb8f765b2618b932cad8f047c83a80ad23fb05c40b7851123f95b1607b8170ad87130c88e56bf81025afa88ed11d0b715b06020960cad7f154c9d3813aad7b0c24180533b89ce4ceab5dc12903e95ae681085b909862cb2b5bd02116615ad60568aaaad67130c2dc56b189862c0a46fc8df0d6e273ab57c4ad157d5ab68e783db158d5aae25f84c315895aa62618ae6ad4f12b456956a59f9a3b8410c8f1eab831c04ae056a3869e2a4ab50c43f09295a7eb368a70ad3b1634278569b89d613a4155562b887e58ac24c4a2b84fa09dc5155639869a58e2afac4ad2be95a6605280ad257a29ea904c3f324124abaa1ac93d158e1adc2528ad8a68710fc9a146b789ca16a421f84c90d6e50d217fc5a905fd5a5e95f816aa9eb10fca7a56958b5210fc26486b720721a3c344918294fb051c94d816b014a02b495e8a7ca3af12fc03991d6a53302b494c56939f820ee47c0568d88ce117c248555b816a556ab44d6892d195a4631f83d52d1f2134449568d895a4a52b45c0ad252d543613d950cad13144423e5537aa6e045a372c27b0dc95a1e21f84c525b54a1e1b99286ad0b01cc06754078ff241d4432887b280e11e28fcc0e523f15a0e950847aabf312b42c785b310f641d408f967ca86b50d4afc5681899210fc35b85a907ee49048c1868f07ba40e28c1c5f520ba460ab3fc55b0b6559f621d92e9815a4ba290dc0a5243559ee0b592950ab6047c43d91eea8131fe483a886510f65022b3cc0e5156159de14d80dca2fb1494080917caceb06b4351826cace70ff42995547896e551a951c51d2545491e4469247004d59c630881aaa953053ca54547394a251cc536566f843a363ab35d66b1ba120a60db8828a5731d2c95c531d808e4c720dec1bd00d559b625e85b8acd736cc1ce8de0acd321eca16516ba73246f42ad916aaccf20ec408566582060e4ab31c39d1b3d598627e9207229d558e1bf9562a5cb4b94422565f81f60d740b8565da23a4082b2dc1a1033a0c1a4f5c36113d522be45786e2acb30e5c1cd8da2acaf4d6484556558732374ab29c1a1033e0d02b28c5730f4d593e308860f2291219e43387fd02d559362f08698ac97592c25e84a51551592e54b84ab153159262f68698a1670194859564780b2009ab22d0ad0401590e07b80fb133959061ae80fb234541de83b80ceabab57540b74503897e03421f3c3e70a0558fe42383a4ac7b09f41d2563b828e4b32b1cc277074958de0458448a2a7454c0b65069a0d21aec26785710ae6124429687a4a59712749655635a25e5772b19c1b70e960e34182563187b6473ab17d1df246d58b61a58ab6ac5714842c45629870e4c02b13c4c70b8d5896220820f0cf9588e41d8806ac431af4aee561f895e13044dc49bb937612a44e5561d823e4a52b0dc4870a65586636395dcac2f1afc38755958e960e0caca561581f60fd4afd4a5186d22942b09c43b2bad41ae8358588ac230f4c53f560f86fe06dc1448270abf702b421d95faac1b08c4ab7560b84264912b04cc8b0275581e3a5838325c1581608183190275580e1bf8cbeac03040c040831920ad57ce21d80ad2be557fe0db81f090bb12ec42e95d6abfb152c26585c4abf705c492895f2a0d71e0483583470cf719ec22455f9a0ba1622afbc6a325c157d605680ccabe7128c23c55f185ee14caaf7c7b5266b0e1c99a55ed8a960fdc265842e990b0f34642427984f20d441d455eb896a0342af4c27701a1217606687e510b9579ea7d8043085d57963ee80cca2c7150c9f09162abc71a8c24855e184fa2c0aaefc841074d57763a5838d0f59576e3a5838d2671576604c88baabaf12ec3408454abab41dc066537f850228c2834c7b50d76133c9bf90690b8954660db82892a31574e3da9190aba31d2c1c687aaab9f085473155cd86c20d7454253c1815a05ac92893c0ab970d441d055c9880218da414c37f04e105360a685888fdf1fbc41455c7ab8e2a3c1b08ab8ab8f0d641b38ae49ca33e241668e50a87f50fc7258f51057634d2ae2c57d0931564e2eb9592a9b717bc2f583cf29b5570e0818304863f03b48e7818b063e04d4040803d2a114a9602492a487d30fac1f4909f007a182c0fb55c18dd61e92adfc0731861217e42f80ce845f183c11755bda61e0da417655bba17e020aadcc113185d56de0229570ab6b17642ed8786ab67035c15455b1a51a01ec0fb55af9f9a3d241108e82a2c7150c8b19207296956b62128c8b07d9) (q (ReplayFast.packedGroup 6 0x296453e887b2e1a40840b485af03222becb8687bb0a8e4e348ff8a71062e1d0cb694a5994fa21ec81081690b5e064409f8a9d24364d8455989a52dae296254ed70d153529f60b485af032241d49998a9d268a4a6c57c9361133e03dc53e4af995f24084b868afc95f3051c43f916913ba03dcb4b814701ee14fc0b580ad15f2462c58e4a9da66604fc54e94f5252a40844d28aa70a7e515294ac4d302d216bc0c889ab0cb6047c83a87bb01ee515c8c98aad095a5bdc94a54578a7e21f432283210aa2196c3dd932f0ed614b43a1872d085a5b8452c524f8a36493a999d07502d216bc0c8921b153a051c9a29333257a02940b580f713b94e36b868b06a66741d49a289dd028e03dc0b580ad164d486e2a387bb09a6196c1ed842d0a5a0c843b84a9d82d216bc0c8813f271a10fc2648a9d097e486cb864a9d953a464c999521ba43626aa4c8c3171321486e3dd8fc110fe45a407b853f24362a74039910ca437464c999807324354cce3dd933314a550ceb8685b90a7e26829c6c13f271a26ac55580f7023e41d44589554a71b12b425f8a96a68b051c88b90750ef6534a90dd21b2a6d494e07d96d4a4a312b4b349456a24702b425697050b72156c2ab850702de49444e946b78a16219a1ddc55b0b6d04fe1dd9345027d0eee1dd813f0d6e448ca79938d0d461cfc3c0925304fa130ca1993690b7240842ad85570a164ae4433c0ad10ce11eaa19c4c30d461cfc43d8887023e211ca198a7b06ba4852a19c0ad299a28aa929ca87164603ec1ae80ad095a28ac0b8855724a54e3639f96f0a5735c3cb188b1aa2470eec0c5813f0d6e053c2ce938d15b21b1c3c082ff09ca2b7c2c6873f257229ac07d9122a71b5aa439f8781015a4e343518a2b2d32155cb41538d8e7e4b841aa96992cd221ea891c7810b564b841aa82ff0a4258ac90280a50936448a9a2c73f23a71b1cb785123a24616da515c0ad095a5c142db835510f61eb483a811f0d465a2235bd1d3027f0eec0c586b7027e2bac59c827d14565c0c5444a2b81f60d745158b310a6e167c90a4a2bac6202845839709149d04fe9c696f92e0604fc1b08a2b232620f443d9021165a09f490ac30b074d28ae1b08a87150209f429b8d57074a48541d3413f829e1674272963101424d1417f877506c228aca1980fb0e7604fc2ad85b711325ac2a19ca8714e214f4b4f4a2b86c221ec4439193108e28b45159432a68b29ec9a2970eadf35a6443d91932e0629aab4cd0212d3258c456f56ed8a6e485616182c5242958feb1f88869a9f464c6a7538dae064e32a1ac31d2e014e36a1a938d10f658c4b4c83612e0d5a66b54942d158d259e1fa94068d6f0eec0c589670d6d50ce1a883a4a57f50cc01e83ef0c2a1dba4b3d70307751ade0a7859d0d6e259c5758b311512163481080fb06ba21ecb829075164e4afc0b84967a71a5a6443d902112ce25a458d96812e1a2beab4cd075222e464c535969906c214360b781710ad214329c6c169286a21ec8108a81271a5bb2a1ad19314d612b41b096c68d6f053c2ce91cf2c620f2c050970b286a1adc8c9887b2e1e5c34b7c570f95ee5c3625f942c8d6f245c35b8a7aae172bac5838a4f15125c2618583510a7a4d9aa1ad43506c259a443d9707ae0a156405684ad243e50b45385669895a5b1aa1aca6b158e50d48c99668ae0b12b42db96c710f55c0e18e87432e03040ca2556ff87f210b2976c59d25d95bf6188830d14d55bee25f807321995be64a6894f0d6d5bde351828b0e295bd61859366ade7151c299516da2da16e2b78c38725c15bbe35e94baada719743b843bb877616bc0b483710321230e461883ca99f41d488b878f0f2215a4a6756c98e463c2630b87349aaf0d8441e88450b3e445c8a393970a190eee1dd81690b5e0e540c84cf78616440246fc31b2da50eee1dd81690b5e06421ddc15f19ee237c1dd8f091aae2772784c8dd2d9d38be3a087709aaf27449a3899c8777167404f80a1207e531c1f383cb08c65b3c4ee89932d92276c4ce827b1aae0da41d983b907763c4c78482c11c5d237e0af88deaddb02b4256921f2d8e15646a7c87b0b6d237e67b88df13a214dc2c696cb13ba4fe44ce48df8b3a053c04f80a10f76531c1e584631aae353c25688dead9312fc4de4d4f8142167404f87bb298e118c6ab83e7207e353cb6496ec9a9f0da41b68d4eaddb12fc4cc56b9804a004c079559181ae564267bc15f19ed5a4e00985f4aaaf4ab40fb50cb8c1a1f12691c1bb03e933de67b96ed01ee16742d781690322027c86595571a4656c60728b30aaaf0c344be96cf1511432e29f903f298e2ce458384630986475c583807306120c34544836b0e8656ec8654cf7adae5bb42d7816903220284aab898f19ee348c0728a8112d25b3a691c53f237a45a443f96b899ef027c05096d719ee0394161811305960b1c6918e6307762cb413d8e2c9a474e6c9c890a318f63f3432b81db1f8e3c7c36d8b2c99ef348c67b8d4d19fa0eec16482af1a3a352c69482230e463524681c60f0e6933de16282ad058234146838cf907761c8c67b8735044a183c6814d23813e02849cd93912146348c6a485dd0cae35346a383bb1a3a1b6cb678a869a470b146ad8d61044a0eec69155578b3a05a42d78191013e028407b903f07ce555ca6384632b625a4c6ab83b91c9a) (ReplayFast.packedGroup 6 0x33942778d6ea51318cc97742f18e760bc2943c285295e1c3a925c2830779489639095b50e69463e08f907525d1323e2628c8e9167163c25c85b688ef22b4459811f228e16dc2dc85570a0e11da4dfc9bf1391220e2728882a0e3476caaf888389d21cd235bc4bf2d0911fe0a4836f11064ea4a8b80f1274911ee23e847b0a1e492a0b9c5690ac241c40b943bb895a27ac43d83bb0d6d05be0b8816f0a22144c2b3856908fe463c3c94a9590f62a5290dc187203d470e3c087a4a31703941eb51758bd20aa269fc40d07a933ee1199570995b5aac56184c115c12c1669a8d3f059e33ea54bc54d0f6217224e5c73f0f5e4b22286c6a5195913fe1b0850c87570eac27f818b20422a5a1d5cb05075653cc43d907513964a6c1d5818b14d5448e081874324352c1643d89cb0756062c9a28aea9397448c1d5c4ff0b5e05a40c8816b0f661cfc991416b875605ac25689cb20424ae24e5c16b075612b425f84c3139645d41ac887b20ea051c0b780c5110e211c5825175827e05ac2568aaa9397062c09f8a8d157e2b5cb18865b2d4e444c2aa90752536299418e92b722e905ae1d5816b13964ca495c49cb9396462c1ac816b110e211cb1c91c2a4370c74a7f51c3814229128c5c16b0756062c56c5189a2ae58d24e5c13f155605ae4e5816b06b22aba0b5c3ab027e05ac994970d153658c4558416b82d6272c39f813f10f6221c58e87e50f5e2aec13e95f49397272c5574a97ae1a5ab456f49cb952e0d8c1d5818b139629aa891c18b027e2a4a54bc13f0756062c54949b98caa192c8ab416b8756062c09f816b1372448c9948a97164e2a9e0a3877b238616e254bcaa72c625c3454b512382d621ec8919345164d45d69a28adaa24704fc0b58aaa8a1b445c83a850c937326e41b3835915b526e65468361155905ae1d5818b02d626e4891836706b20d8c4e58a6c937305ac1d589b91396448a4dcc18b027e26e48914a9582e205bc285967e82d702b41d5818b10f641d4b638355152a051c94d963b06b205ac53680f50e8653c2823d1c10eda182452b4a95827e0eac0c5887b2d8e272c4dc49eb823e41d4b4549cb863a1d0c1aa810323c126e64f58a5115290eae36185af02d2064427f9047095a12fc26189b90756272a823c6c3139a13fc2d7816903221ecc39f8b1d10f61b0c2ce912326521cfc1aa87a70f561df44e888db11ba22fc8974b2f8ff25024592c8650a0e11f235bc5b70b72155c35b4b1d815a41d408f96c706aa1eac3519296960b0d2c1d24af986c22ace2568aafad8e21ec89146c3822213fc2d7816903221ecc39f93230d8522fe3998547117d2aa68ba9496953b01ec95a4a7d862254ba4f0c9eb13c1296629b969c8e8f1d1c958445b88b656624afc539271504de2a9813692bb0dfc99046c389fe05a42d781910a7e167454e8a5920ea21ec53e8aa90aa21cfc3d985ab06f61eac3d386c30b06161c3be8aaf0936130c4af895d225e0f74a178470955f4ca458d896112c622dc27d4aa98e7e1ecc5544a7d94b21fdc8b484ff0e7e05a42d781910f6614fc5548af700e648b453e4aa9815a12b49d6940894b32a7427f873f02d216bc0c887b301ee04fc52c8147253605ac0568a7da50e29ea52cca7d14b22aaa54ec1690b5e064452e84fe87571cfc3d98551265e134c90d865b076a0eac3b487170f4e183c98b4a5d8e7e1eccaa64a5981ee02b40b581710ab60d548f787ab10f61a8cb0e49a5a5121eaa4d1c3fd093126561b38147015a12b4966942b280d22c629e88b092cf0f6c9b2903f0a8a026c06f80e9190a4ec408b49278a1e1e4a458c4bf015a259a27fca59116213fc49389dd14b222c427f8927028e03dc9128995203221ec83a816b014a02b48238b26932b2cbc810887b20ea05ac05280ad208e2c92493d0ed0ef60d9c9a2858d10f6448c493922513a1249e86f9019119a1e3c3519687164513fe27f8a591162249c4ee44ff94b222c449389a309fe03dc29f85b910f641d443f9169027e2654ad881169347130c25f8b0489ff14fc2dc887b20ea21fc8b4813f292e0d5494d853f01ee265408e81170612037c27f873115121d0c083499580e65552493d34510f65c344de934510f65c3480c8b029163296409f88b1157a15440b485af032204fc9128927134a26a429b858d2042130c9fc887b132a41d408f83172532268c1b990472d0e0fdc2628265212e4c0c17e8a578e461cd2493d22502d216bc0c8813f2dae295c2618a7d1252249c52e8aaf208e5a1c18b874320421a8c43d94cf06aa02d41328305013e22ea52bc53f244a05a42d781910b72295c82380a5098a0fdc29f85512a6e01b4330843494af04fcb6b853f0b7221ec52b887f22d2047c83a80f715524a645538a9d23112aa629f8aa9015a54dc54ec06d26b529f626184ad155122c609f89ab0a7e03dc458813f14b22a74a19887f22d22a6c0399679022d22c609f8a59157a04fc4d5813f153a50cc43d919302d216bc0c8859d14fa22c254ec4c3097e2a6253ec43f0a7e03dc43f916910ae04fc2ce8a9b00e6045ca9b80df014a531c1e8841307e6118c24948b181ee151c2d784df2c96295c18b874311622a5cb7d8373191656ea458c11f20ea4a644588a9894af047c83a8a5d2532295a52cc1690b5e064453e887b14b22a7490d936120422a048ff96b6953b))) (q (ReplayFast.packedGroup 6 0x103401785ff26c241b434094508c77225c31d4d8dacde358cbc78d8d1b1e08940ec8d88af1f59bc6b197832f1e363a633c03318cd5e4610988a4af1f0b146cd578d8c1a4292a29c62100aa514abc5c4252d5a020abc4c62100aa223abc3c62100a2223abc2c40508c64a12bc1c213214d5e0642887d900e95dfe6b18d75043e35aabbec31b21215dee2778df6a117010c1f6908b03555de6bbc966f844e59babbccd990436376a8c5c893112e462c3eb8074aeef18844475775807a4bc2bb9c52d0ed15dc63b487430e7a0a9a9e2c641278a01d2bb7d44f0c815db61a9906c82671884099576b83b21daabb4ce03081a37cabb3d68f0c855d962f4869eaec7101404151e18e864782bb0c361299d5ab6a8483eaa3fb0634b56447b8ffa233c3fc8865015a1a9423d486190c21fd48fe575f8aa21d0c18d92feaebb18141eb92f5a5ea068abadc361299e46c2bacc50902395d5e01b8082ae8f5d1c4af575580e612a40655753a41e14caba8c0ed0a9204eaba7c555064a04f2ba6c73f0f5e22ac3b4574b8b3603b48944bfd8da21b6c5fe5749830603fc05e8f9aae8f21a408f92caae8b1ec492bc73f24ad4ef60aa8588a4770cf491d51b7a36e04524d2d3bd13494c7e330973ea1b70dec1918555263d0e7e1cf90db2281140e0398502ae0f03fc66d824f23d15976b2e867586965c1a224c6750891577e8b495deae87175c31487350ed15d062a891daa3cf479c09e573f8aa210d2b28c73f2ca22a5a7edc1a1033a0bf269fc5fb1a7d3b9e0aa878107120d1a444c6230cce3f6a2e8c353213241e42e8888899b7060c7cd488f911e06ca66bc36101ee57ea608ccdb1822103466b4c4f9dce1034627573d8c0e1a5ab9dc8ab0e195ce61c880bd0f5a160c2c384990a5e0602b9bd413056e4372823c743063a15548235735adce40443948588a0a702048295733a582096c9e45731a9aa250a435c86b0b6902568418671012a0842b97cde90d9a37aab96c34b13ed5cae3328814ae5313a415457278b561e5c04590230b113ca67928f290d9a3c9aa5ed4bd1265530e2d594c2ae4b04044605723ac6e1622b26c5d72c995c8620f805f08054e860ce819f04d945f607e917ca04719cc241844887df151c1f74e519ca2408c7dc86cd1f7539467de8fc50db23f2a582cb0527464e8475a4b059c5a397410c8e1c913b2c1444e8e509c7f0b3c71f571f8572115ab8ed71d05660b24720571d9c960af47a8571b81ae40441b582a8ae33155419292feae2f1bc44555715805617e420684ef07ae04ceb478640824b04cc0928532a8db00b4a369081201d43d608f911721ea143c3c5538d807e4e32b13c5952c4d5c4e18a818b23095c4625b85b6ae1f1cd43b7554986f25522b85c379030a0ef241bc77b028e0d9c41b531f8f664c7aa7bc77b06ca0a54a7b91c4adcb0a240db86592dca07d2b84d2e507495c1e1ad83a2ae0b0c6cb195701899e4872b7dc73f21d71ec487556f9a44217d2b50c4c72d41441e0c39106adef1ee4b6a56e18a9a5b562cb81870b9156ee07b95ba915722ac3be94baad7b0e3488256b78f622eaa8d6c34b23595ac61c891e8ad5b153c90056ab832237ba6abc83d1aae1fcc88b92498a124922b54c38123d1486e085921aad4f0c441d3561d87165872b4fc37923d15a76080807920a55a661879100ad2f3f3c7319693843a3b8a553caa7268a21ea88ec3110a7e44741d15291a5221eb23e4c7c9103147c61b094cf23911fee18587fb23e1596634785f4acab181c3b54399acaa0e64b2c8dc4ad130db41084815902a2222b42c73f0f555a0eb418ced1bbe0b2c6e25683ad0633ac1628cf2ad070b0c1688dcea8df1994a37567f889a10241ea567984261a6ab25cd911ba60ca41978d8ea4d3182c9344d9186520cb46c84e47958612a456a4d319c8e592cb3c82cf056a34c2723d67f1c8e398415f8e409c8f0adc1688e46acff33e467e82b91a0959e6b258d29057a352ab25c2d3059a0aec7b3563b8da2520ab1ac6cf29053fae408881b1fb706cc00281fe9bd73f6c6f585c31fd54e0e1879382ac57152c2e2518d8a8246329d9c3792765587608580bd2beb05240c055e5889613b41e992d3184d56f605689eb2bc956ee0a39152ab3353a48e7861501da166c2a4818d026a56b4350554d871647a29fbc0ed03164fdaa09c73b2b79370e6f794131b85324610e8c90aa6f0bcc151552fa8aa53fe94984e0a9eb53d4a7f8d07056e3922a7fc2cd056a34caa7ace631a9a0aec7b454f198fa10347db54d38042004c05154cd803e004405154578c2a4a12a2ac5510a9a1382a19c035100221340d1868107a950ae2228498a82f1b5436d900ca4970db49255409897222cca03d417019945660c480ff22b14ec61bc83c2a75b4eb47a286d31e794eb636b86d51ff54e9639182a4a71b057c9d2538b8bee188420786d90c7d4d862fd906d26b70f54999c84d1015462e302884d23154c86270818f15891446285851108293d6633c821088af115c7238f6705823d6222bc4571cc20abc7c44457855a115a98bcb6b16da1622146c19b2d260a32981c5ad02924cea977c87b110e20cc423833107460a4cb5e52e98a26230a966c7430636512a95cc11f222e11ea8d3c18b062a469a95ac54d0b2e1712958c5550ed94a5ea63873482fb05240be52959af2) (q (ReplayFast.packedGroup 6 0x10ec4e983f327ee28c4b2f8361145a530c527414189e2292c90489df24d62904459887b1492050451c854909ca28ac5279193145a040c3a191da945713c4525926b148222cc43d90750b1e29240a08a390a921394515873f23b549b62788a4b2412277c9358a41116621ec08f90750972163c524814114721524272814721da4a6cb3e8a4f145a29141fb94c2a4d729240a0963114714826ba58a48828313c4525970d10f641d4ba589df0282469c9fb9327145905062a4974b13be28c4076887b20ea4b549048907120a050482a902500fa5814516520989e2292c29e84bf01da473c1e8887f10ae53a4202974b13be0c94904859b120e241488794ed02d6118c2d492050d8a22da89dc7e723190bc607d930f05e143ae2788a4b062243ac39f87af2276167c89e89dea4271ebcaed50eb949e13c452583110cea28b4b6b89df06be1cec63684ad148a471c35f80bd14724d0c2588a4098db03e429f85b9223a21ec43f882b22d20bb415b93828ceb293c2788a4b0a7e31b44ef810b2c3a291425685b9110e211c33a92cd145d31b62788a4b06c2167a278c54d09e243dc2cb8187031a28c44ef899301ee31b452687b909aa464490e8a411472126c267854100e62914431926b2f8a0c2431c92b7149d31b627890f7146209f4936818713be06344c980f718da0c2418d952b145a28bc1ae90eb2426293a936c4f1031a264c0c389df21ee28c43a1873f145a293c90ac35f23260c3c8d84c6d89e243dc518827d030e277c0c689930a9a31b43b887b1149e4854a18883d2d4d31b627890f7146209f40c689930cc228e403984c124da0c44a8f81e918d949b62788661147213040c6899300e643dc518827d030e277c3d88a4f242a50c43ee80d0a40315343dc96d2a3934d148e448b9895e5f3a3ded7c728e913c687b8a3109e24a0452644f1a4ea0e542a6827d098248042cb87bd152e277c52792152f9e2914a1884c7107a214c3ee8869074e0c24278899300e60342278ca4124ea566452485910a720f4c4af84f101be1cb445c47bd8b2e41945268a97149e1ef490ad6e106b628ba3dec27d0d9615340c392710b2e5b545168a97149e1ef441e92148f7b1ef4526911727e62914a1889df030e49b2a18ca3123264d14bd28a2d145e5f2cb66526d817a539c9369430af4b28c48c99345145a28bcbe59703132603dcbe897a4a7e7445c08f86a5095e4fcab70c3552e8a293cb7087bd14620d841af89df220e28b2b70c3552e8a293c87e96e113be0d84be950fd8a9a43f21e1c31707855f6e07b853f120e241439f96f10d7a1b1c5268a45095616e443f916902325f5e07297d722622922becca310e7e43ac525853f2de21af452686c7148a12ac2dc8887108e09f41d357d3831e28c2909d213146229f4517859f1496165c07b96cd231a28e4be8883d074e09f452687b923215f4683a94cf02e21a8c05280ad20862912b66c7e722d2464c4208a2d2fa20e9a909c59f21ee292a2cfc53f22d60394524859b01ee5b6408e806d2fae151cbe092130b3e28c48c68a390cc20a1c0fb459f8a7e03dcb6c811d00da167cbe983a71ca609d4b6652138a7e45ac07b96d9023a01b486f882f0b3e1d74190831b146228b41d183a7056e09d490982e8afaf037c0728a492fab151c84457d381ee14fcb6c91bd0b3e0b341d157d184fa293418d88df0cba5b92be5d2cd02060c444c9530590f641d494d8371145d28ae298810301fe28b44ef929b145e1e04b788a2b260950c651791c514595086040974ea4eb49d4b5b8a4f24ea28e487b8a310b2e5084a1897d10b2e4754be589deafa347f424d8a4d148a5f3e1b0816eaf9703fc7cd912901d649e223dc0ff19b505be352847b015a05ba93ad27514714db605e94e6a4eb264c93a90f70a96165ca10936d1462165c2e3849b148a5f2c516927113be03dc0568171152e11ec52757cb84fa165c18783a7107a445c54b8a4f0d4a1cec3c8536d8b2e4db451897cb0f62293abe6d22f25c15f2e1af8361145a49c44ef57c9a10241b2be3d081288d49d693a8a4ca49b042c3a1924ca2ef15048bb57c587ea335abe1c38f2b01218e05684a907ea03dc431918caf834ff49cd57bf833a066c0f7533d8032007c05f93a0a513185499e406980d24a2254ac42b09c122c605688b12cd22a52bdec7410c8e1dc2983c7410e7a4c1a815c531205602043b99056a60f1c5c9838714a7630a2c9d857bb8c124c6a69fc02f1a7d5ee600d8025021e543abdbc5470ee15ed639f855113721dc298dc73f2d0a4c6c3d350db8e7e436abd9c4eb09ca1604a8b57b1807203cabd7c04707d55eb607c918caf5728b41b28a2eaf5306141e05179830a0de48bc57a7899a4b6a895c3572255217e039885f231928f626b88bc946f0394ba34a339466129451e4a33946e127c51957a5a31a28e2bd1c6070dce1a62b37c66b0dda1a6a6c6c67f2cde3634bbf57a188c647cabcfc60b25095e3e0898c269b1b5e3c6c6821f042622946ea579d822600ac03a520787d6481c8b2966109c2136428d86f90931513e310944eaedb187c31f976d1121513e31f944f20f1416e021905b24895e6e0cb8087009a1f02bccc2132f195e5e43a86acaf2b0c9c15557938a92452231dc84f0c755e3e6c68219043e59bc33f977f1b46076c0ee81c5184637646bf94518c42) (ReplayFast.packedGroup 6 0x1fe616a84a5a1ee24fa23ec7fd119e1fe443286a506ce249c23e42d585aa237446984a50b4e531448c48d3894a235446982d511c25adc8ff897c91c30b5c2a685a72f721cfc8ff88e0894b12944b848d5894a0b544b188d51bd616b48758327248e139c0a48cdb12a61674a6d4cdba1d603fc66d85ad298a491c48a80a512e61dec2aa950f0e6e10ec251878d1192232c4168865253a40b2875c32711e937ae1938dea91ab0d6c1ab911d0e7e491c46c90eb11a937ae46c88f58a9a16b4273859702925b543d894da91a7258c25288f505aa234c92f88f70036008400980250b4e53144738357072a0c9c2f585e523fa5adc24d88ff0d920e4c3528deaa4bf1ee45d544a5a4be23ec93584a512fa535407a90f920ea21ec81083cb239e25a2252c35912c62a9c25584a512ed49ae16a88dca4bf0b5492f924711b9497e2d682d5064e17ac2f7897d11ba1e1ca628919238a23348a3925f0b164c0a92fc963095a16da923c0ff29a912964b184a509364d744a7496589ae4d7226ac73714c111e62a687b909a90b564b182d5064e17ac2f78a7d248e1dec1ad88fb0f0e0524981858b0b2e166c2ce896512e225a44ac9021093e10ec43d938126be047c48c850f071611e4085925ea49b0c6c14496e2a48f0b544be5209863649324b5c97312d64c9448e511d92e62474085911ca34b057ca5a4a4d828e4c9216ac2d514fa23ea16ac73f0222258c009801b1ea60b544b88919149a15440419135129e12b4039917989be2bd289dc3cb079e167423851358e7e1ebc89e42d586ae0c3c7a982d512e20d2c8904f538a9a1ec4b6a42d592d20b5419380250bde1cfc2a38a4d055616ac1e58395079e139c0a4941f0b3616243ad87992dfa24643f7c29506ae3d4a16ac5ab0e7e151ca8780f5149a44d406f854707960e54b6a941f0e5a5bf44b8891905aa14fc3f7513587965322892c5a70b2e053c99d511d8e8641a2875c54d1499436e188965ca10b053c1c950698b4e1534a874dc3aef25dfa636c36f030a502c8884a4f8e8629362d6810b2a1d292e2bf85790a65292633186010d064214a234a458b2a1712520c6912a9d28e6850914c945f15343d88768945b096c1df49df88c65ab24c9cf0b1e2e0ab41618f032b66347a4c7c0f92691259e8e288c9105a241e1b2873b1051241607c883580e615041878831abbe04723fac27d06be4fcc8d847b781ee464c187913a8ceb02f495e459fa952491a278c58908b2491223fc743063648021bbc7430cba0c6c3b84141812211fa05ac58508e102461bb8a2f016a28c40488a2d0282264c18d924d14fa277a1bbc0b5146205044c98091145a0c4433a831b249a5f6c4ef40b5812228b40a08907072a0dd44ef8377145e0dac18b8371149e13c483a811f2d9629342619299148a5b3ca9981b7050e46144c7859b27c253ac05180b504d113c60a08993012228b41ba89df01ee14fc48287e710f6405c81085b92e1a2904524849b12ce28e21bbc091145a241c48284f1149e167c51c83770e960c5c3d997b50f4d167e0488a2d09e2293c3a5837513be051c0a0899301ee14fc9a88a4d2cda21ec83a92f9148a1ecc99144f1812228b41ba89df028e05044c980f70a7e2414876934521921dec1b3858f0b1a1f9c43d87f5148229242dc88350936259c98c934c81231edc2788a4b0122277c0a08993061a167a3dbc09113be05044c984f114965b5c527836306ba28bc1b88a308123024423fc4f1149502460a08993061a0b5c48389050a7e31b451881850f6e024452797ab08fe45e42ce8a4914820394aa24091829231b451881850f6e0d540bd853102fa0b5c3d991350e4e28bc0488dc28f6f31b451881850f6e1cec527837d0f6637ba3dbc14113260c3407c8c6d1462061429f8907120a1edc52684c30b7221ec415882905da28bc149836f234a11fa3dbc14113260c3407c8c6d146206140a4853f0f6e293c41885b910f620ac88b882905da1e3451782930eea0dbc1a247b786fa1edc6f748318282264c18680f9029214fc483890523ae12e42568a39148229142ce96872d021a8c5178791106220a2636c14113260c348348a4f0e760d7c63684c321d62932834d0690282264c1ab8a2f0a7e241c48290eb0e7e29348a8901910fe45a4beb9382a0d305044c990eb149a41a4517834b09864472834c14113260e5418697d894571ed4834482981f20a548924141945628b40a084f11496408486d8a4f10f6445c8e28a2f1052409c4ef502f830640ba86dc8292d62277a515c82913be47a4414838b13bd20a60a084f11496408443d9075105228b48c9929b149e28bc1c393051462597c0568a450d8e274e39f92e09053040c4e98a2b145e20a418a818b2e260dac3a18343039e0c12414c14109e2292c8108887108e21ec5189595149e0d8427f9761014a1a8cbe583a704ea20a2515c9d3020605042788a4b204216340a390ed149e0e343a586c70f5a1dd45158a3106b20d2c9774a2b89e2292c0a0858d21da293c483890521b5274e0a084f11496408443d858d120e2414522966913a628bc8768359149e436c51849d389e2292c52283bb0d460504810887b2cd212b408f90752c0e293c94c8361149a28c41459712828313c45258a4909ca152490489df24d6290425c88b310f641d408f926d145e05045229669015a))))) (q (q (q (ReplayFast.packedGroup 6 0x221c3f280ca817302e44b18189125a0b7439f84ad11f62abc1dd83552bed0b762d78963095a162a05cc5af09ba006c01080bf12c606242f585e5125a0dc4364850d0bba17ac34b84ad19ba337ca6f89770da20a0c661409184f2258c6c8815501720f1c16e84ad12fa25644bb843b0b1e1a94a1484772a1a1dd49bc809085bb36443dd836f05b90f1e49f8279017236444b184ad0b5e0f1c4be88d112b210ec2c785b710f621f488b88590b161b2c28a89190e760d7c88a87910eea1ddc3bc86a7070a1974144844f1e4a09dc65f8090889f48ac2fd85f7089d162e4be87bf0b1625da05ccd9112c612b42d783cb079a0dc439f8995248e454426e8977127e256446e86a304fa14fc05c84770dc6253c31c85510859155e2a884328a2b17bc2ee8a4f0a8e1cd446f42dd8642245213ccd9104f20b7409f88b111f50b76458896305ba143605688fa85bb006c01088b1017e258c6c88b4d298a0b744b6850d123a2d34a6284ad155e32bc1dd83610d4a243c3dd8a868a1b0b7400d8021116202fc4b184ad194e16bc286886109bd143665784ad0f762abc1b4835d12850b7600d8021116202fc5a694c5002617bc01288e70a2a5354286832519460b741538ca08a2b006c01088b1017e2d34a6280250026239c6c880f512da143600d8021017e2d2c4b185a111fe1cec2868cdb11e20fd429e851510da219443d943d0aae2262286c8ff12c617ac2f288f70d921432458d0271b2109e646e8963095a36441e580250a7e09e4458859d12da4c0c3ba88e30a8e45245978a4f2122037c63685b910f6240488b895112224454499490190fe45a48bb80f91231238e13c8d91129e238c08592cc91c7258c1fa8d9104f21684b86896d0b3a14fc01288e3123221fc8b4887b01f24634480830f09c624da480c0f9061e21b439d894291c705540c295169163364413c855119b6293c458853f12c612b42ce896d260606143ba85b910f6445c4718a8712f2445449d48e3923237ac4be48b184f215445278cdb1b220f2c00985eb0bde00942f285dd0b3a25b498180a10d921a64471914921460a9c48389011162370c1b79111048a4f32483c5dd0026428c6ee8d77056a36fa471d6b927a922c62ee85eb0d3216bc3df8de11c163634112833b067e502c6d942798036008405f8963095a16bc00982790106241c05088b109be4b8c47d48b1895a238c05688b11815238e47888e300e630a461887bb0e1623b413b8c1e920f36444b685af03220e5448342799b2209e44a9896d120d254e2f58d9112da336c00d8021017e258c00985dd014223ec056895312021a646558ca5044e428c64e42799b2225b466d801b004202fc2d783950322028413c4e3f8622045213cc3950bd61794364853f12c612b42d787bf0b7232bc7078887015a240442388f7062209e26f5c6a50e761e2a6c8c1891259336e269935c965f1664a6349958e7e1ebc92c49938e0638024b6c7810b560f3c273814f25ed25ae2778d4892a703dc05684ad165e59ea4a5cedf1d82088471349399db23aec1108e20926b0614aa44915830a504246cc82b105102e605c92a125951fe608595f486f73b8c79082191f9d0b56a5a939d1205062616a893f031224d446c837b0ff2004c00d808312c612b446a8914926b0dec3d9873f126923661bd873f0ff20b5449c87b311b224d62a8832125fd249e330843291b31fe41bd82d51272258c0c488d90026006c0418949095201cc48aca5d22f1241e1d588fa91c314dc82848d591ba22c6039894e8b17258c2f585e50d961a9436484dd200514166e98d911b7111f6056877b095e11f21bdc7f912e2009419385ef0552258c16a818912fa0f2c2f58021003624fc3c388dd0a7e0dec2c5855b0b1e1634981895912d202fc46983ab298e0d9c05694c101be4e641568ca486f714fc2568013004a008400d91ef132a21eca77882b06ea241c48c428d86f655020c4c50503160c8c0c487bb2ae90626282818911aa24541918327004a17bc16b82ab051a078c14a8920851b17ac2f285050ff2062446a8915237e1b240c58323064e00942f782d7055615542ee929f11c20a54490828d1161248622b89211c7e5c72458c9630036008405f80130bde177485181cb10c209b426f82332276252c45889931ee61b447b8492188ae0b14b8e49158796473c2f785dd0e6923861b1836511fd2356282818b0646565c282969f00260094010801b29de14141aa944903120f2c8e787f9028e0b5c8ff896a916325b455788f68a0b06243fc82d512c60f2c49c84ad0a0a23b407f97310ef61cec1b291cf126e14dca6c456ba5ae4712282c939095a0d8c55741898aaa1fe416a832712c6139c1e680210036062449c890f0206530ca628a4f2e62248447680bf0ef6522428283ab126906263fc818906e615aa430c0810cc2535a2b5c35512c6004c01280210036245425688d483130c8c3fc896300260094010801b10c2245425681890f76272c814856b123a24444738367116106264b187f910c224542568323002617ac01280210bca006c54388e111ce45640c480ff123a1b2482986a509be37f2430c323020647822b5c189276114162c7843b095a16840a380ad10c257e4282856a91c32abc1dd83670d4624743d9968491ab2abc1bc88e691a7004c0128021003653ba3fec2510f4d) (q (ReplayFast.packedGroup 6 0x54a68bcd8d1b31344601d81e327361daa687cd0f1a223b4c15f8ec69a1f343c68b82b11d99343e16582b31a1d4526be09148a3671d0c8d98304a4f7020433081f6a3db17642ed91ed042149d67018df3080e37ea936c14f068d49ae26193312031499626194072031497ea078bab01e545c62ef85f10e69423e1a0908f068d44968928dc51ad60b1c6765125a24a35a41668ceaa24b0b041618ce49b1745c46c582cf058a35a26c5cdcf058235e2282c5052c9644941958d8aa4b33df472a925905920b1c7d487cd1a8149667be8e55055e3d72923c73f0f4d48fe3fb882d1051172e2cb85caa45316642a39148a43315342e35213a02e03dc90c47ef86161fba8fbc6cf0dae36b28fac2af05663a223f9c14706b21fcc1d151e18a4619cc8b351d786424ab43b544138a82215c8b49265082546fe3669482a33f1b3491f4c0ba33e03140638c0aa33f307c0618c9ea2f3220c3b4516b8b320bfa8b1cc6f18960cbc632512f8efa1dfc89793dca2b3188440a5125ac9636da885cfab22163da288ec19d033e09aa885c32f1dc5223e31085fd111d43d6b27869686270c4c22b50bb8a8e42ec3998768862704ac69841078626041a875c51f176246ca85dc60b0c124522856c5870ae6151c86a87710c5222da828d123122d2ed61ab8faa976717dc331928b0c792ec63048770975f0ac46a64bad8e6645925d4c76f03c622725d3c12b23e92e961328ea897430d641ae8a5e9733184c9ef4b7f906620f25a8c4eb2e512cf638887be91eb109491445f98c3e17e43f848a18c46426a2e6c4e909ca3c2217dc84f1142225c2e6863e85b72ea42c0857f09d213ac47a834706920a9c16b82fb05e62e6416d8ba1174e0e745da8b7f27222ec41128b3d03c62ebc36d86210d4d2cf65da8b7f00822e9c27284eb167a03cc1618b50967b149428b813b02be04f247ac4e909d60aa45d28ba9176a2dfc2728041055a0adc5d38b51064a03ca16dcbb516fe08dc8288b3d176a2dfc5d9939d16a200ac0e281d903ba2e645d38baf00a218848568bad081a23d43e88353036a0b5c16d90bb174942b65da88a516fd2ece8288bb516fe2ecc85681c503b207745cc8ba7175e17e4ace8baf0c422cf40288bad005e10343208891112e0d4c3eb81b521830c3403a50ad976a2dfc85681d9174d42b68288b3d16a200ac5da8b7f09ca044c0e281dd17322ebc02886210bf25c545d6909d080a4f12829c6170edd41465da81db16fd40b63808696a05300f4b384f738bfa3dc6310863e9e4b094424c4e0d8de24f0a5dacbb5059e2ea2096c12d2f6128be2068a2e976b2ecc7068ba70eb62ed2760c5cd0c7938361608ba89c0b00dc27384eb0112591a6f5cdeb1722087c5bf4deb844e086c5d84dbf8a2e55f26c8c6230f96599c3564d778e1613826abc4bf09862bc2682c4e52ac9337e29c919e99bb13fc43d49218976130c57747a38a5a1e8c248489d913a33741758cfd0592352a22bc9212e3a115a490d71f1241337644e82eb05820b146824cdb8c4651b2651d05709c132460d790ad110932363339475215a07fa19cc33b067131b620388e298cf0c6c1524b4d881a32325a5c40d07ad2abe37f957e954f1be49e14a5186c2355a517c02f26c12756302943293770d6455349a58a82475a471c03511c506262a0818886df0dbcbd44995806a5d724bcc5ff2cfd25963008c9091c3163c47043d98c0a0f624b1c21928dd204e119881292a71cfc51749438cd65e8a301c60318cd025e04b867a917f166445f49099212024249bc4af2531217613d885c926714fc9c749318a7e55121f3c59907cd24a629f916a924b587c4dd491d81f6504a48ac53f237924462c99162921f0d8452843d9806a0f62483c1ef025e07c2480c5d70bc61d0432697b70e690c560c58315077923fe13e9153074a142cb6148f784fa59041d3855b108a451c9b441c183820c123a3c7830e8d23d6089807491cf16742cd81aa91c718148fb81a291af010c1f8846d27ca4bc2468c601201d22c62ec88830b11226615f82bb1cf121962f485d90e691fd6a0689d50976270a3cac601288d1e4629285888ef33814371c6e30da21b5470146e39b5a1b346d546a784fe430484d45e59c1e38043678e0a8b431b1cb9c44a587221b1c05e89a52e721e5494844779ff640043669002831312a493d40cf89ce536a048c09111f6129423b818912c6168435385e51262033c9098928819f1ec42d394c511ae1d0c05684af04fa2c743ee80cf00e65d7c49245e58d4e17944be46a788ee16844b186a712ee169ca62896508f223744ac97c5129d1a9e45c89628b43168448c416f895e05ba2f2d6fb08ed16860c4892d08ee5bec23b896312fa168423b897d0e760d7407d8963079617ac2f785e50bba44945d5818d239e1dd43dc873522161b244bb830b11921a9441682ed21ba0ae470645a191ba0c3c2c5886312ee25944a745159b1a36b2048c09112e2061c252851512fa1ec41c896508a2b23d42a68a4f12c6435c28a891911ba162e18787f48a2b165c8328976894b129423b450d8a9a5bda23bc09112e109e6a8981408173163c6a7409184f206244b18091017211dc3518963077623ea23bc4ad11f624b4227897d2dd624fc1b08aae889f1cfc3d791c2878f0a14ab143718b1e10eca1390f50f1621ec28485b285bb) (ReplayFast.packedGroup 6 0xa040a0561fac3e2b441ac8aa495233eacbaf839293eb27d45488b3893eb280c513835b13e92a461b08367152158fe55191c9142558c61b383611525521e1c9824304a2093c12482d71dc63f4466a8ea9290e42e2b12d75f07263eac14089e12aca28c2b0fc36106ce2a2aafcd355031e37829aad5f726aa1a746f082831e422ccc2aec69d17ca2fa404c816302b6431cada86070b123f2436a86df1fa215747e05355abee3f3c99882831e422ccc36e86db1f824d547e4533196664cc458955f783223782af2c6db2bbf17dcbbb55db93ee47144f450c58bb64312ae7c6790f0d27ee4fd89fcab4342c4543559d9b1a376aaccc03725195656b279428aafb3f4c8488f68aaeb176cbb2474d8a922294be0979283831d340e0556b93b61a044e355679cba0abc7b2556595ce1a045674b25aaca0eb659283ad2acd55966e28f8b07663df2929c36924a52c965928faaa6e341749b8455f876e0ed46f044a7894e150439d86a507ea157a97bc1ad25ed555e245826885230a443dd83bea9c30a44a7052f1850a4bc2aa7c66700a2552631181b32cce1aaa985c213042a4c2c6b5412b82565aeaaa2c6a3299d550e33f822aaa6306ec945552b85264efa7f2cfe51fb2170c6f35371a6e20d1aa91c5c315e90dc624f837093bf010c4ef42f186d20bc28bec7af22f9545631186ac8abb15f42ae44479c32111aa87c7852c494a862d592a0a4ff1d0c93f51bf8bee46fa5a5c5fb1695520636994808adf15bcbd95357879a4d5aa86c02d23f543ae29890ea92f300bc4bc46b580865e82357c6b50d5e1aec04885f4a9cf16a4b6e54db81321a72a6cc4052bc9411e8239556a31700c48c5517d9c325cea811c52b22f915762b8902282e715740b954538bfa514aa6bc19f2e65467e30f919e990b321421a54d588ea3642a61d5232a4e1b6c7e446b1914a0b5233ec0df2cc1082e358820b0cf953062d4874d2ce512262448532a6af17742f79356a5eb455c3d6519b879a0f3c97a512fa25e466aa5dc30f11ef0d7447b54b9950647fc55b54af872627847d541578682055c1a3517f86ba2a2281dc8472c79168639f85a08b3313048bf44fb8a9a40ec26883db09f61cc43ab96ff0b31522635d94ba8b33139445f859929074174b7c544989b21c42910c74122ce417491051b985fe1e1482e91672ce5144e88183a30a2614248dc543d89ca593c86354398eba1c52a19c493012150c60ce819f04d150a68508698a3e31a8c8f8542784b63e9a8b9c31d020645ca8e4c36123914a1e5209286a8270dfc18054118e821cf4520540d86be0d844f352f98a5a197497c902aa8170d7c1ad8a5aa6af346c1e793570121501e2c08180a7ef196c2a894b8a7cb598c6da53df8c5e418296bc30f25ad4f763a1810329594f56044826ca79b3cb42e18f32a78b12fc581537782aa0e149bb5047833a066c0f646958e5a425a180c74302060c7482383008d1b1a54346441187ea127420853bd9f560e6c7c55351851e4d429ddc07f03e14ec681882a682ff0e440bf93c9012236620bfc3910b4202f4298817ea7470e44137539988b211942c4538f861626729c0c30b13354dee8ab92b2a6d327dc1ab89e887430c2c1d047fb86ba1fea9b0c77f25594d7e2d591c1224653141c697bb25614d7605689cca6a31a443298716a69b03dc86e534986be24127c7c7110b861c3a692d5311f1d339e6738d250b86347a33ec4450cf94d0e080813ca6771b6c6fc53318d020502993c73f264b50bca1c5319aa861372989c5830b0a0d12146c7b305194c163b5873d0e6922b62c1858526f11b9645686e496ff3e141118e4a87430d5c1a5829516fe0e828d5d3132d65142e9a2887b2d66142c28491aa96ff2dfc19852b1863a1d0c958529fa53e4da2981c0592db52c961dc8dd2919712b439d835f27e64eec352887b11962c94b5952ff8d12596297cc4d301024c7a829c60d20a54bde351955ca5eb126404852f18d261c3a977c73f0f594b9606f9176a5c702f413752e19e420ee46d152d786be14fc1d192d72d31436629f9115061e436407c88c9119a45a48a3811d018e16e296bc55925c94b2e0c58de0a5430e243c081550a5e14b429097cd24714a7e13e963ea36b09f48da529d8306378293fc103063a541a86cd115061e436293ec097067121be9fe927c8abf49fc2af886e9f3f4bd41ec4839833e068441c4f7b8b5a0a9c15196e70e524ef264dccb305a6326a769c2a71a613b360d0819b1a6121ae29f886a9c9302442d4933a927324e4724821b1d9939267698e589a673e7c7ad8e4905923dea5d7cd33055a2eba699cf69058634ca8face1105a633d27cfd1f51ca60af47cf529984363ae2948c51b0a3a18da945cd1b04d53b4e49c82171c653b3676c82151e2d38de71b8ecd043608846c44ecd9aca085c6b14e379ad6363c10a8da29c4b55ac71295cf1e4138969bd82171c7938661e683cf09220242582cb051d9a386410b82251c49386671b821f1c313b3658293a3044e5452759c08d042138ae28d977299bf2e8c3874a43811a5a2251dc59119bd28d651a8e4b1d9e08547834a35946a3acc1108e1a946b086c10b8e2a946728cc5218a3b096228d268dc6bf012252ba68ccecd1a32346a766d5a11a33346416182b11e01346668e82ad1a310f0e1b983c29d8f00ecab84d99a582))) (q (ReplayFast.packedGroup 6 0xc742aa91c1298a18aa46cc6cb064e093c1288243049233547e88ee31d52021c33386230402206c41d80ad0d5918ae1a3862b0ca24172455c2c9055e55f21d6cacb15ba0f4c5614171814e262ca8983ad1e4222acafb88d902e23eacb81837682e33c84053898b04063b8c1d4847304260c9c4728cd504ce09847e88ea90cce526c3118feb102e20ec3e3951528ea1b5c0b848e59e420314060817091b3287c13e8a0091570eb41b6883586420efa3fdc0c71f811fae7718cd504d24e1440b880303aa074c0e38fc918fa543473143ad8502262a1bbd5cd15ca0da453441719f8231f404084e0814f05c41e181712412029a055c2d70d962b2c56a84a31f8213641448f21036e197c7548fc90c421a9c10980a300824eea053c83502e20ddc46c83ad0ff63eac4558cd505123c8436580c501823f0463e8037014e020c26c81b908e61afc7548fd104da364486886631f9d029e1448f211bc2057c6a680c118fa0eb43fd80c51f821b2c20291c7084a10ac7db90d31f920f2401988e50fd6029c3bd8ab6814f5a644898a7f14f2190c07080ab014e4cda3f5ca85165603e4187853b0fd523964cd89a713b21dec9c09100875b37840c283ac91b34a740b848cf8426028a455c1771bc1229e9188c7c90df069c11f483582e244d41bb47eb8fd6047233ec5750ae60e4433e47a7a9e23f2233ed2770f4d0dde0b883770787061c6f04377875205c41bb85a107862b8455a8b3506b63eac1c58ab5166a1dec5708cf7150d0f0e1e18fc1106a587433e4835906a24b233ec5a106ee0f0c7e0867d0ff63eac820825104fa3c8241ac4b3124119f625d8aca878716841bb8be509c202f423d961d078651546f0867d0ff63eac0ba91db156e1cdc41a877b0f1a40ec46748358e6e2a14b1e88d910791feea0587fb157119f64d3899b06ae4e0433e47fb86ae2a1233ec9a7133627648ae91c4878702f423d961d075b2a3c53489b512ce2b921d4c4dd1f820ea458884a3163d0ea626e8fc1097626121bbc1851bc105c61d483ad06ee11fc0b894af138a26e20b8c3770b2e46445d58de10d961e2451586bd01223f442a6968506aa19f43fd83c3267a22ac95b8309074620f483a964321f25ad40b847fb8cfa1af4b4283552dde1df439f8a2b01221fec07b865d051248046338953267a3e3c7b4860f22ae06ec31b883507e62a2cafd8a8c906b0a5453547fb935a26bc4cb9615136119f635e968506aa15345158a0501221af44c6867d11ca23bc99e8275120919f645592b706120e8c4209169141a5eb44f443c386aa09d4127824304920e9466a8ee31d5220f402a80870cce188c83a86ab1152229c3e390ab036a4a6c1004377abee15544e58377295e271450043ad940e0ea41e1828b1bc2062c4c890f72b4a2c941d6865d25e61cb43fd8987106a4d148ff87e710d229d4537899b1476150403980f714fe045c2cd854710de19f23fdd11b0e6e261c41a91ff14c2266a1e1d0f713e6288c14583c30316262450883bf06e61fea508c317075a0d944f343c387860f144f3832312ce2622503ca5d075127161c994731f5526e6503839313c627b47d544f581ca14ec27a4987934e0c3452d483593b20c3454247fb92ce279a2aec24d1d51036e06d85888753157496583a88abb15741d48bab144115762ae83a917562ccc5718ab704fa051c1ac87fb106a3eaa2aec3a91756571c7d583930206262c10994871e42157459a8ab5106e0c6414987432959157613e8ae287530ea42ae89871bc1262e34e93311f9d261e0c78b33162612ec7e0873f264613724c2c4dd161212bc7e0492d89c22bbc2608fc090cf26144c383d3130520d61c68a8287531574afb886707522894afb8597106a0d544fb88fb11f226341ab827d13d23c848979581048e442c2ed874b217656cc50e80e51a9920d6afb898d04fa3c8447c88fb1f56262c7e7838d13d2094407c88351fa24acc50686cd13723f221d4c5970752276c52a8aba87532714508835506b22e84495892d0e965604b5e827d09761b1c1848aab07522c7441e4a119f5628444d5827d097603dcb1e883d2d8e2aacafe8a9b071a20d452f4a11828e09f48a9838d2c85271650889c5154229568d78359061e3eac1c68a86942328444e38aa304fa56ea508c35506b20d7452a827d2b023c84363825326e62a7a433ca052bee2b3c573886706aa26dc549968501ee12ec0a386a30d8e4f0456c49a995da136c7e048678b2e219c49e8ac7136e2a4c49f873f256a153407b949709b61fdc8b4918d0d8e0c2495987710efa4d824c5c73f0a9a4c92433cfab0a9657f42e28091093624f44db8a9315b21cfc07b8147087602b492a886719aa26e41278fc90daa3c822aed5f926aa37842ae8ae7144a231655d8a7d13b515764628fcf2ad6157479048c5aad63c8446289f5131609f4502498bac622af41ac8aea918b55ac7908be517d23eac1c99625152226a4508898b141612d40398fc118fa16fc46249a995ce2ce45f28be9175e26a454c807318fa1534462c743118a5d5a5d7c837268a0a4c41e83a302be2ebab12c39305ae1b447e8826704c6097466a8ea91dc601544b188170f8e06baab5d56b2afe3f3aab5d6252c7e27d47d58243290e3b8c109956b043a398c0af923103b2353463e81131f1558fe13a96472aca1a04b1f8b18ac8f) (q (ReplayFast.packedGroup 6 0x3f247e8840d28c91116731886f1f6e010c3008c7d0f2a201c3e184b909865614222868490df398c63e840910cf113447147f1807633ea3f5c6eb27851f56553824d19aa3aa42e887ff034518ae12f8fd08c4f092c66a45cf842655c227ec40707a911163328ee287d3094c66a43c384261a72171c61125090b8620784091f925e7c7db41fb8d3619c47124173880a07a40e784251f923aa47e086d91ee502ae5d28fd0814f35340af8de0810b02ac2cb80a7029e2f945f482e105120a2c0b98085146207ec1bd8e2521420fa20fdc2891e420a2c51881fb088a3f3a0fdc2231cc60104a754085814e02ac170817305123c841e18597029e0c9c5f28be905c642842228ee30d3e194c308861326a63edc7318e2526fa1ffc84c938503f6335404292ea888b165c0a78be517d242841f48597029e2f945f490a105121a7c329860f26a6025c2c4833f22dd0fa6309869e85c702ac05383c305c205cc1448f210b2e46443658bab064e3f3c1f482e3277a1114731909f03be071c0f08fb718fa3aa47e485ff2f0d1116193828907d208347e78f21044653ac918800d0052010c63e88d11f6e201442789791f8218ac26780be87d33f3c7908ee306f6221440b880307d2398c918804118fa028c060840b811233521f4c795114d0b8e5f28be924fa11cc1f4417385123c8436583270426080c771817304fe20944108803213222140fd81fd1f9e000c2e7823d201e398a0b9c20305123c841e183271bc205ccb2993bd197e0b8c3c18fcf0d224a2c68d81b903aa41149a9945a82e7080c771821305123c84af7859723222eac19383550a9a4ad432e8fc902e63f3c3758fd10c3e199c0fe8817112a1fc42fe85fb1cc6427c7db417385c605ca170c0ab014e0b840c783a9850e4eda170c2e11756165c0a7832717ca2fa41d482130406544c1408ee31e42378420584451f9e08fc4429099104209fc36886dd29863f447e081cb0c52555c830440b8502080c5d58597064e102c7e78445829e2f945f490a11e423b8c10984452b3e431cb9e84051f6e069c7e48e6329e24df404e925b010601743ff8cd50ba23aa2205c2811e423b8c109867f110a08fc84c882104fe1b6c3688fc91fa2078c13393f0875328c434e95651f9d0b866f083a91e42165c17093bd04ee102c2028141064e080c17184fc88170ea479082e104ee4ef45d58597028226a40a7832717ca2fa41098203197e0b8c3c28fcf0fd6567c222973d01763f2404e808329e10b861d48f210b2e0c9c5f28be905c21014afe927d1dc619847e486270d3a3f3c1bd840a8c4f3b8c7908597064e084c20584fd9f9e1116109814f17ca2fa4acf90c71f6e069c3078e631fa626540af84ef1a99102e44286db102e225432142e187523c841e18bab0b2e26a4239854d05c21a747e783e906f605021f4c25b04ba33547e886d107d10b86193820305c20b8c7e7814f17ca2fa486381a70c1e398c7e9815f05a63532171cee3042619fc442823f102e071c0f081df0f8e3aa47e4906d18f90b86101838706aa053c1938be517d205cc7e790a12e7a431c307876a82e73e2c77182131e4219fc11f815f034e427c6a684fd02e61dac3b8873d252d05ce84f8fb7110a205c3ea87c70396078c7548c7d00ae0144bce81131922102c4df886705c20b8c0608173243d0fa612e82551fa23aa43318d908753165c19383a907d226a4baf8be917ca053c22289a91f560a0434e8fcf0cc23f243138fd1048e41841a085e3267d189e366861f150e0d7c5d944458f0241aa1f4d65305021a747e794df029e0fa40db8445259a46cc48090eb221111160db8ea905ae079c0ec81e50c4e3f247318c7d28a208747db953f1dc50fa6140869d1f9e165c2a692b507d207340f381d903ca3aa47e48e6318fa17dc83680512eee202c36688011fa25434123969287d3594c7d582810d3a3f3ca6f814f1f160fa466a84850496094ca738ea91fa21e0c3c282df255a2a1c3668fc887d33e2cb298281029e02941f494e70f061e1495687710a5a1264123933f06810fa623996530b0611142419313068e3f4412086631d5236443668fc903ba4ab473182a111550ea612782510492090c66a8fd11d523b8c33387cb010e5912145c18f06420f120b8c1db03ba1e9a055c3a902e2029c14591a906ea50ec05880ab28760e0416b86cb051206dc7908ea907d221bc202865f1f92188484d881110ee3dcc31f8e630bf623964528fb690df13647e0827714650fa6144965326ae4ddc101955d0f061ae468d8a4110dd0a2e1d48171014e0e14b29935723d224d436582891e4219747e483e914d226d4145938d1a9a0c340728f8b15ba18ac2cd854701624f84051428b9596084c145827f15aa209425188951f82190c328c40509b10fa61c28fab266a2a0c1af8b36875305c405383e928760ea2313c1e503b2079c0e68c7d1cc63f2475485fd0c4251b21f4c0a702e2262c1d4828b829e0e1405e82032062423a0b8c0a7051605c202bc62700ae06ca1d6c3a32ec220f2145c14f17d25ba4afb828b06fe594c18e855523825314bde865122110a2eb7495f705160c9496292c91f164be4a7683e91f6e0eb41858a752c2229ba46cc73b21b918ae7908cd5018231f401b81d329d609a2145c14f17ca2fa499a828b2bee288446c8fab2ca60ddc081927f0e86) (ReplayFast.packedGroup 6 0x5ce07080a7006e05ca070d39101c107fe239865081c3029c0708fc11e4200dc0ff80a3011221ba0ffc0a701c23f047318f21006e084c11a80991dc60a3c7e486df081619ac21e840503fe3edc1e583f10c22239c3158ea90d2e2f945f4805d088a21ba315c5fd0c423dcc448889306a620040d98001201d11160ce863120aa2904b2b8721245d10f6bba8fb7080e07fa205cfc90bfa3c847e08fd10e2a1c3420294671122224c84c880128d2000c807428f846a3b8c10994231f6e02ac7e886e70e1a1014a118fb703ff12e447140aba6fa1ffc1a99099111202aa070ce631e4200dc2d781ff2ade3b8c0708fd10dd61a720ffc5af093619fc10982351dc603847e886eb2786138466a8405084a021c7db937d132a238c3ff858d2652426443e81ff10b219a422a40e181c23f242fe828f080a1094a338fb7112620049be428f81c23f2436a84d92eea11cc7db90332c464df2070c6fd1529029e053823b01c201040ee8613038a3f24b378fd102e63f043698fd11d520104b0680a31dc6022433381fba9aa33520b9c23b0e0a536c05140e19cc605cc7e485fd01c23f0463e80a704762f945f481fb0862010c30888e7248a19b434f41fb881e16bc38682e312421bb47db8fd10c3e18fc449884d097234fa0b9caaf014d038605387052afd029e9c88c7d1e421fec63e8f211cc616bc0538fc901c210140b9950d04263894a66956f29a6023433895a7001e00fc0a78d4d29ea0b1c1698f8b1fa64244307872305ea0be434d91091a3655420b9c5fd100e21dc060946719aa1fac7e840e19cc617f463e8f2109c21bac7e882e31f6e53c4a33889111260d4c40081a3018238940708cd4814f398c79086070dfa029c10981fa814f1ad47db86050b5e1bf42708405093619fca23899511c61ffc2c6932906a6426443e80c110b2335422a87eb087a3f44a349475014e3b8a027c085009e11140ed8e631f9e00dcac28ee3043a16bc3158fc10de23f24147862b1f8200dcac28ee3043a10144338fb70cca07940e7817301023e2c7548891112618841a98801081623443fa8001061a06d2147cfc126820a3c386462b806e5614771821d0c0219943158fc90d5210142128fb70faa068c7e8880710ee229a354c62b1f92138437c8fd10c3e102e01b95851dc6073c1478ea901462054205462b8e122a52222c04f010a11147e78f210b5e18ac7e086dd006e5834771837b0cca1aa420281e31f9217dc34181c91d511aa62d7862b1f821c340f187168c573c8401b8fcf28823edc2ff960d1dc60dec315840508561aa47e48cd50db6258ca27881721323aa444a882128ce09fc0ef8fd104c64ef2315c4e109b2078cb0b44459f9e3c847318223009e021422284050eee3f0436e88671f6e508c38b862b097228fa315cfcf1cc63c8422284051f8208fc315886f818a3352315cf2104463f044338fb728463f2425c919f0c551dde2028223084a10ac7db8fc903461b6c403871d90ee190a222cfcf1e42398c11184451f821bc438b870d8972355a378d4231f6e113425f88e2888b3f3c7908e630b5e138426c84732c2e1b2c11194230de23edc7e881a30cc61ffc43a95150157075c754404f809e02ac63e8fcf03ba3f2411b80412b0a028c77180890cca335422281c51d5251444724445838a456475440ab809e021402080ab042655bc1bd40ab9e4231f42d780ab0ff63c8463e8445080a4f6c354cfcf1f9217dc79086db0082022405182311dc619943418ea904ca3f4438794670c3e137444884732f2d1a0e310863f0abb21dc7f544459e4231f49ed93ff09c102ae7908c7d1f9e1fec7908c7d27b616bc63e86b51f6e17fc7068fd10156198c3689475101621e434140ab83963aa2029d4752cce5452027cc7d1f9e02147318601009e3c841118795100e21dc0298405018233542228fc90db6519c7b980aa888b1fec11180c119aa16bc7068fd10da22922070d475014f095c754405398fa021402785af00a6029caac84e0814f02147318f211f9e088c02985af09c21b2c3788a491fa1014e3fd8f20809f3f3c73180a7043a3b8c1238fd104ea180463e802d0b5e013c20280531f82561401f80431a9a3edc0708fc9114e224c8c5884d009a50241ea40e1ab0a010c7db8405048e3f4438484dd08e6198c122824119aa3aa46c887cb13aa202a029c21d1dc609140618cd4809f3f3c1238fd10cc6180401681930b5e2f8c5f380e11f82561427084d9007e010c365870908e635347db8fc9079221bc206861f1122224c8c585d510ea213402780530d520b4c1eb87390eee0aec29b871c81c3091c0708fb705c3010cac240e185c23f447e786cf093611344bc8af110a21c343ec9585110a00fc6a640a79cc6180463e85af088a3f043ca80a70ffe201c35a804310ea21dc7e495851dc6038420288a71fa22a9c66a85d10ab903867e085af09c2136436586f908e640cc7e840a79f6e0f247e0860118fa00b42d781a30ffe201440387d710ee21bc2708405132a038401f8d4d110a3f244538fd1154e091c66a80a71dc5229e3669464910b07440f38ea91f160144bce40e19f6e3f042d78c7d0c02068c403887710de13842029585110a3b8a053c04d2f3601d407080a6910b265499488870fca068c3ff909904ea2214754824b28de3352442c5d1019921be36587090df2)))) (q (q (ReplayFast.packedGroup 6 0x11b47e08fb7006a13f2042cfd103663f2473185fd0156015c027844b014e3b8c233846d1f823edc01a840707aa212c43a80848367398c0558fd100ae013c22581d11d52119c2368fc11f6e03840b9c605006a0144204935b28bd02ae7e88057009e3f3c055817303663b8c10e95608367076c7e78e630c0209141208cd51d5201540d98fc90d9a5dda0d9ce6304823aa41228cd500aa1804331844b28be202c0d98fb703f6118c3678fc0836721343118193088905ce7e88fcf00ae013c2258c7d036607747e485f70d9a05cc0ee8fc908c607147e08ea90817103cbb641b381563f447e7866300ae013c2258e630c02087477181b31d52102c7e486cd02e607ee231824503f63f02205cfd10c463f3c055821d1dc6198c027840b19aa1f2c40585391f6e118c7e086cf29a914e64268fcf0c02064c331844b088b0f241ec887309da1cbc38c912d1fa5102e122805683673f3c0558e63043a029c771417398fa102c7db40ab9f9e015c0558fc902e606cc173c1db18f906ce0b98fd1009e112c8df889b06a606cc8368ea88367071402b41739fa2013c22591bf113642641a9805702e63b8c85c8cd5049622247544173809e112c8df889f1006398ca868c7d112a226c1a986cd033e029c7548f7311a21f2c0d18405006233547db808d1a9a01641e590ff24c102ae05581dd00ad02ae7e78057015603860f48c7c8157398c3008fd100ae013c0708ee30156112c1258cd52172206c3e1896481c3180405380ab8f7a3aa2053c24100ad000600081b280af03847e081731f9202ac02b80a7009e3c8436f844b08da3edc0e485fb080e3aa4147c6210c7e22444498353109a06cc00083d482e70b9c055c0ab01c23f0402b8f21009e398c0b98fc90dbe0a3c712825904be11b47548cd51f6e101ca29428f9cc605cc7e480e11f82015c027844b051d05ce7318057015605cc17dc213128505ce02780a700ae02ac07081731dc63c840eb8ea90dce3f04225846d006e3edc0d188e30ffe10142e88cd503d6496c2aa8a4504ce0efc9de8cac82e7015c053804f17ca2fa422f846f21a208d419c8172815703847e08057014e013c70c80ab04263b1c1098fd11e42112c5f28be91cc638942368fb7006a181417d8fc9080e0f5420ad68f28cd0bee237845f21a20ce4338819f006e181c0eb827100b222348c18649229902ae0708fc11e423f4436b8057014e013c05582e71f920bec771866708da3edc0e484070bf61a0c75442fb8156015c3f880a6815703847e08057009e112c73180ab1f920a3e2368c6d1f6d02ae73180e11f823c844378f211fa2015c053804f08da0a3c7db80ab1dc50a3e11a825b02e707ac14740e181c2015e20a8fc11f9e0bec7e485f71e421b6c027844b00ae05cc7548621088a0dec12f886e888b031429c41739f9e3c841328cd504b23b8c1bd817280af0bec20a87171f823c847e78fc90db6015c0538fd11c32198c222821306f602340e48ea929aa33540ef8f8b0076066c02c825b004e3eac16f8a872b420a6ca8844459f9e3f44331841505f63f047908fc90db6029c02b804f089646fc44d887503923aa4a8a84a9233d105617d8057014e013c7e78fc90bee3c8436d844b08ca1054222837b04b2097c3128ea88c4f185c68d44458bee3c8436d844b03923aa431084751dc6077c118825d051d10567e78fc90bee3c8436d8fd10e1e072420a821306f6077c7548fc90076066c2228625af123352222cf8b011a3c845f28be900b2096c5168fab277a24ec16f9055004e2a1cad084f105363d6220ac61f0bee1b6c22291be85f7015c173c1e3014d015e7318f2105ce3f2402b8fcf1f821b741118601009e112c17d8ea90c4210540628fd10a73335412f8ee308eb19949b18fea85f7398c79082e700ae3f3c7e080a7044611d412c823f03a6031417d828e88eb3c847e48fc10dba088c300804f08963f44b1a861f088b42f444f42e79f9e3c8402b8fc10dba013c73182230c02112c1738ea9082a3f440628cd504be3b8c33286851136227c84c8803290a000c468441584461804b1a889b113e0d4c401945f00022342173c1d7014d05ce332907d12c5015e7e78f211cc6088c30080a7009e112c2318fb7006a015c7e486db11a2201c3e188771d81015e73180351f9e3c8411186010c72075c75488d111c63e7c3ff88070a720d4c3e1963b1fa2015c0b98ee280af126c0368be317ce097c66a805528c2015c0d78625082a214c43682e704ba3eaa21ed7671a7d029e0538f2118fa1fec070c467009d029e7e780e11e42029c109837b18fa1fec63e804f0896118c7db843d1fa209647548a2f2f1a3f2221ecfb70bfe31f4027844b2f1a3f24205d4f11a7e5a3c45340a798fa3c8405387fa85f7099c66a40a79f9e038463e8f21009e112c2318fb70bfe029cbc68fc90db653c417d8d3e851f3c849de83bf146105ce33285ff100e1f0c34340e198fa013c0708f2108ce1fea070c04f08963c847e78e630c02088c63e802d11a2201c3e1963b1fa2029c9ed8e631e42088c63e802d11a21ffc84c835304be09947718ea903da1994028832103fa06bc51882671769029e050804e810b5204313404f810a013c070823b014e00dc051828f1f920224ac28ee302e6102c376957e88173f0466a8fd10da611d43338d91039e3aa2147c6ff29b5) (q (ReplayFast.packedGroup 6 0x463e3c0888d068d461e2c7858d161d45e6072886aa2d72a0c59b896713ad04de0769365026d45764fb8ab72dae2af209bc13720a945668a293ab054508261fc83fd09b505660ac801d04110bbe07c873b05de4bdc3c5515388c6186a896ce5505763d7214cc53f01ee0a649ec512b8cd61b22457c8af0b69442e1b69540a1c7292c3d64ec1ae323b049624411ae8e52dc20850d98e5a037c5d4813aa1ab12fcb5750d39fbe0cac77950c3895a2b5a4f6c37913d93ce63668f38a17b1d048f242098412423a856c4cd08614276272916aa10b1d6ca7a507d8376096497a455f8abe4b8242ec4a110b941ae1ac963888171b4c205403d807a5e2a831c2150c55214e3268852a0830d7c86c4ed38a463b4a5d9c61f176540eead688f4a0270c9493d4935858224d2500c7af1401229e2fb88a6837b04340de420b8f0a082a50fc73d143d21e639e887885c711b4171500f8be64d5a7cfc5a923713e3e291922089f7169c27d4edf8af242b23a8c751260d3b4e28b91789d8f14a48f04bb38d9a2eca083c373020d3b0619292f89d4f0d2c8954ba78a8e2e9a720d2ad0edd384605e8091258138363c292fc930b19844c24d99882621fa1d2c361074929461b08a509aaf485c8e24d29895a2b2267ac24f04ce1c421d2c3a514a320f45289075222e156c2ac94d0997b348479884ef1e9131ce1c791e898db09dcb8447f9871e1fe260ccd8d1c15217613d80ad0876033442e87dd0ab6463a5f4c6c72ba12f9e0f28770873f0d641cf4be3a3524ec25dac73722052ebe3bd8512941f29f450743ad86220d841d64ba599ea5dec7084b4b80e657aa536c54100e612d48f149e193c229b20c4cad9158e06245024b3580be418a595c31110c52c96a47826e963b1b149f54af186224e3a577c4af21c52b965758a93140a47fc5354ae1883a3062561d6fd136d2a9e5758aa7136d2ae6b978de6956b414c8524aa79526259c5354a6d921e522c5364aa1940a0da453549e389ca5652487c90f13c527b69e48d9888fb11f486449e393da278a54fd76918592a560c68342952317842f18786951f12bcb634961a58202f44b04a8d86be0d844f44a8ba41229c253fc59108a929e683a80a52d8929d660f8da7081a36aa515c00f007e3b4a38dc71b2455258e4b18a2a94df026482a815f27c5127e2eb849e94c326fc8b3911a89634aa40c8449d893a2b2a24fc5e10d3d127624e84b1093e2afa52ecc37182e0aec6324a5b805e2d2a52ac51b0a5a50ba524c4a309722b5251fc2c71f0128ce11a89f294633b5c68984ef1dc128b606c82a294573ee4639840d1f59287e2a387310ed128460a49084940f0f341e794329403096cb42488f80aa223a4f9c08d23391e8e24887a307fa4c5224ecac3093a2b52342d1970d092766292813a93ab004401180f2938b5a1c05f49bf8c1e59524dcc09b21fe4aea442c2552d0902ae055888518ad26d63319548935f334410c8cbc935317dc9c58665247922164428f1689fb13f46d1443d881a10f24d3c40509c1230602d88c093370144aef40b58aea02d24cbc5470aa242723fec73f0ffa4aca3cec6730c5a1e74364499588ba404a4c8c59d05fd262e7678f85043a392a4c4c2c91f7d24862608920930f0c9c9d243af875e370a4c2d24f263d259672f821d1dbd258e4b18faf081e31c24b1c407081231d2489c9131f85250e61b8c77043a312a49dc9351c820ac467e4935855e0b1c69448ab91563eea496ced51caa08747d3489f913e3a8a489ce5b043a3b6a488ccb3043a32f2477c5fd29465432472c4e52de522ae76c821d1cb1227e709821d1d191c262cb8a970082028438487a1220a07849cd89529137056c33987d49113188431e48858186330243cc73121a9189e0cd862690df178c316974290db198426f48679ec2396415d8d4490a724043b5481b82be058c44192970e42029a3fdc5ad2ea51fc69078f9a8fd7483c0c047d582c658dc05340ab815631cc0628c0e89fb13f465247c3a81e1ef60af89108eef56640fb4709808202840ad84f08de30c6c9314297817e018414b46a98a4615fc3d2469b84ee24ea343c523014d1a1631b93148cd33a9c74e84ef1a11192607b8073230d18fe33194d480c3018405f4631818e375a312c1770321174684c88888a73430ca3a44fd8182308a222c2231f850fb623983e9880a136a173cd6b0446376a0fdc61f0c463a820d9c12f1bb505c69eb81a282670bd484840e1880a0fb2055c0c701823332053c16302b61622042c19f20ba3d6202bcf6505763522027c0570156021402781db18fa112c23681dd1f6e3f240e281710bf634fc0998ea8810b02ac0428057009e06cc771824d1d52398c11d825319aa250c7e48621014e4ccc83c40ab810a015c0278fcf01563f240708e6305ce038473182370896093475483e903f63f021f4c44b08c628bc7db41fba716224c4268d3f11c903861268ea90c42091c771821d0cca20541f440ab810a015c05580e11d5106ce02b8247010903867e781dd1cc6091c771821d04a633542e887ff0f2a0382055c085049a015a042c057009e3f44055808503b606cc7e4861f18fa112c233846d1f823edca7886d30bf618ec69f41b380ae0774042c0ab1fa2013c73181b31f920214754846708da029c7e08fb7109e1b4c20388971ee5029e2fe844b08ce) (ReplayFast.packedGroup 6 0x1f8c88b88810f1a16dc4b94ba98aaa2ea27b5c013004a17cc708847a9a670c946998a070bde02442d494c5004a0a9c35f80210026028c05c83cb239e17747b593bf0e6a094443084e1031a24fc6facdf527ca36da6facdf51b8a0ae46e74df5855a0acc6ef4dbb9b7637241598df49ed7024436383cb239e15542d485ef0bba3dac2cb818d019e1cd40ae8ba9826a4b445d44f6b812234cc50386bf10c21382699c5ef012216a4a628025054e1b1c35f80210026028c05c83cb239e1774245826723fa1efc39a83251a6640d44f085ef012216a4a628025054e21841418fdd1f460ae47b545b7a30e16da81ac231068136961c989e11b49401e04884c90d7e38627fbc46714893f6e6c68ddb1b1e4c2c6d1483388824284238433186ae0a541d1883d108a20cc8a383310b691d1e18d87469edb0c2c47b4f5ba6ca40fc93c4b8b8182031c5c542e9832a06641744f4790fe45a47a0c0f926950f9e02090a707ce55b279cca5106c20e8a720c30d12611d1e3a395331c813bf61bf81c1221138a629b858d0b6a221c423827d253e5bb41d34d99862203949dc4317862e46126bad3c91c2205f2691c0fb061646b268bc77b069633da658c3872de2091cacd4b7f861e450a57fd18721d90cc62ad855906612b16256853f2572457a526c0732e1a12fc6cc49378d42118ca5a482f84ea20bc41c493586f6085c1128efc92431074213853291f75a5c47d8e85043e38a247dc21b044e3bf2189c3131b81232625784a91589231e36686cf1ff522b69d68f4d20161b7c80148a5914a3cd479f86cf1e81229645286d90da63d1a452cf391e6d20e67fb86d70dba401a417c6d50dbe3ff224ed0d50939145610f8cb0876f145410b8d1685cf0edc1dc82e7105320a411082271b5920a66b282251ae9157e13d926481df152407742e785ce157a3facb7f1e0d1e4e45291488e1b091c122919a81df03bcb04464985da2a1a27ac64d1a450c7ea1f893505860ab467c429189823cf2146c55924a50a0e3868648820f41dcb6240b98642041c05c818f2a95041e05c8375020e1d0c47d832106e63f6c0db82ef0609041e08380b906e60a0c18a89d705222c042a0807306420a3459b874312e20dac18f8ab686d703dc9a74291820e02e41b98283062a275c190829116660a3459b874312de25c40508b13063e2adc1b3934502de21a4590836b165213d439690928c93248457f84b516210e562cd809d02be59821b5d55f05df0274aec410781720c8417783950f120dac3c9837305221fd480b84b910f621fc83a916906e61d0c29f80f72162041c39190932aaa13840398649221a3efa3facb150a162a8a3c9c0b906421b0caa5436b81721d0c07b811106420dac148954b040622b4a48831f27de17741e5897702be206c80c94c710fe25a48b4909311aa48ca1cac2ef01720c841ca8743051a1e4c55e81472a960eac58c9213014a0dcc4bd897d064206dc182809d1ed91e4e4be80b90e861e4a177c0b906421fd441480a1105e43b417789aa905f163c8c391a7138d20a605c874306420dac141831511ba0c7a3fac0b9051a0c8417789dc8f270c841b5831e8d5b151c0af9088863f3f6c9df829b013a0264ac342ef8316552a0ffc1ff0d59024e0498d04853340d48bb40b9a1ee485c05c8321150627a40508a7705321eec14894e106aa062c4ce901710f641d4a4b910b14bd0a6605c828d150627a40508a7715120c84543850b1166297c43d887f029e442c1b6924b26f2080c9df8e0d20ea047c8b4818b0f0624dc4ce964314f64fbc53b84b9122e24648479283001e036495682ef1502151ca63914f2cc2185414c42ef81ca47e491992110e5a01b4aa983d121c102e690b80b9051a2cdc51083690e760bbc4eb830d063e0db455b923f292d0c7e8ff915d2a562472177c0b9051a2cdc510836901f61cec190818b050602849258b13156e051c14a91c529ee231c4648645105a0bb4162831f20262ca451d8b008173485c3fa80b9051a0c84177829106aa1eec514873b221627dc3bd8829105e20b48a388c9202e1e4c50986a30cba4bc2177ca29144a406443d882b222e576c0a7828306da4de49df877505dd1fd690b80b9051a0c84514898d0316538451284c3233a576c466914726520c7c50e4137826e443a177c293061a0bba14cc74f20e102e605c828d06420a640b496d7235645743dd829506c60c347ad91b30fe90a6605c80fb051a053c050883922160db49bc8203277e38343dd94910afe1e0c84796d7004a036458c92ad061a163c4d2829912622c1c03680e50aa242f49498b3107c24dc205cc0b905060a340b48321235e062c1de831f06aa1fd48ff919322262ac23facabd149a2cc205cc28d06420284925910b03161eec3fa89dd0172271a8d5c53f02d25b5c8ae91ab1671404e33094212026020495293a6942b12b450a521786420a0cb85431f81420c7a8cec18b233946be8d7899ca403178c32687412e1d479636c8f18a3c3115c8a2889c9c5f193471751c7a60a1dc28dfc3cd079610b28dcc07b2ae505660ac905d111a009c1a282a126e1413603b934290f321e43999286886f413429783ff086d413682684990b0a1faa877d0ef22ed46ce43c82a4a2170c8488551af93ba26ac8ff898ca17b154485e519f966e52e4510428d86420a328cec3212495))) (q (ReplayFast.packedGroup 6 0x2944b0897b1196245a252c34b0a7e0c4419889170502042c1c5897b2cb61dec1ad8bb4879b23e453e835911b6348c828438fa36a5aca00fc01f12dd0a063a5819d03420e3c0858306803f007c3d8828087971e04a54428183360684a7a801f2d6e0a040af940e83db066c0d083ca803f07b400f893c8797139ca1f436783da24f2140c5f10bbe1292012c3852ca5007e1e6896f003e23e44bd8367079a09d40128280873f0c441a5839e804b0c440cd81a1074e009406f8d31210a50fa140c3cd12de0d9c00f81ed0336068446d8bab031a448c140892b029e1772140c32706960e4c7ae8e5524b20af43ad8fa881470d2c8e4401f803e45ec48b401f8046061c008809124be17ac350859709ca05242d385ed003e1d6c1e583852b1a0a04278401f80221a8400f941f08c60a0405145eb8046061c0a485972e0e545a2eed10f22e237021b3c96f03da067c0d0835506820d9c4a0892f1d4e0d6448d921b11f90d9e0cf81a112de0d541a081ed0bba247c1b28367121a45ec47545dd833e06841aa834106c20d7c1ad88e922f6242a1e6c3cd12dd0f3ea7a875b1a610f361e6819f0336165c11f83cf02be3b342f885ed0bbe1cd494b875b08da0b8c45e84d70d2d0f3e2cb85f10bbe0f3c2a78543094b1cd42ee43cd833e066c4b7823f094a28d40a085ed0bbe165c0508697079a41922eec9d51d990f360cd81a107990f3e2f685df0b8e0f3c2e444a592de066c0cf823f0342115c273815f02ba1292273c19b03420c7e18f893a894b165c2f680230022177c0b3925f22e21a841e7c467205908fe11f8b0502810f360af943e8797067c0d083410fde24aa0f6c287017205040cf819b03da389218bc34f125507b60cf819b0172050458285df0bda1eec34c410f81320502083ccbf028102462cb8187278d00964209169107a445c83a91cd249246f2010c573279d006e0fa90cb03d9004e00989710042033c0484013820e16bc39b8013003600841e68083004a0c5c2f785f30bba25f44a787af0d5e56fc8cd86252d09041e39b8013003600841e680830122041c264894f11aa386489d84bf2169041e08380250796043c2a388d312b2293ca65891901be3902087c10f004a14fc8c385b510fe45a401083cd079e25146cc8b0e879f041c01083cf201e23ca1e7c0250b5e1cdc009801b00420f34041831707960f3c03983d3184e403c0c843cf8042253c1e6c09107964fda087c10700420c5c80788ec820f009418b893f0a7e0d8486f8b85119a1e3c3518e192336126c0528cdd0b71033e2cb970080430084012c73711b9008639b8091004a006c2528597021e12942cb80910b5200840a4818726da033a010c317127e25dc252870d00421cdc1e580912bda165c2a685a9079e17ac2f784e7079a177413e8107140e38642e3939504be094c050839502be029c34b8787047e4efcb6488d518ae30541688c60820f09f41e580912bda126c42f85c311a62354083836112f9041e04883cf079a307c0838c25014a3c9242fc27d10be23c4039828118c5217e13e80f7115e466c052831110be25441b091a0915f1a8c188827d2eb625f2087c73f152e1ec4834818717d2043a430c40719051c362a687370122004c00d8083099619848df469b81ca38fa252c97700420c5c05084a504fa24fa252c9710d3614ecb5988870fca130c068897109861a6c29d858d0e1a1a8c4578639094a0f2c03680732526253a386c971094a0f2c70c919b09c20294935806d0cc24a4a34dc971004202844ac853f2d6621fc8b484a5062e0f2c49f896929960c4406f89151262234c5278918894b0c5c49f897700420c5c39b84a50322028400980250be651547088a06894b1cdc009801b0aa2020c2a38021094a251c03984c11852028427044a58e6e004c00d85510106129439687590ebe56fc6188dd11292044c3f444a58e6e151cb5c87370026006c2a8808307962e943b284a5062233aa252c4a509de5e3c6e444a5ab72373a010c5eb0bba1a64a6983170e6e004c2ee90a31212050434d80910e1a00840c8815b094a2182386c5eb0bba1a640a0869b29a6370c010c5eb0bba1a64484814100260094010801b29421c344b687bf07833d2c790836f844e38f218bc2870172004c01080a3175202e40a080910b52004c1e785eb0bde139c012802100360dbc3d9831729421e1c05383b7876e567218bc3c1062e0f040a7809127660f040a7836f0796167439b802512e648a4a8b43c18b3a0dbc1e58ba90172050400985dd02be0ee4a6390a3078125ce04885a90eb21d3cbdc43c18b3a053c72485ef0bba2c1419f873508ad0dbe87b8d3306de0db44b983c09a672ea405c81410026009401085dd003652848518b04975302e42f585dd0d3e401c34c497380260094010801b29de04fc4b8493593c237ba39bc0910b5253142f78025054e1cdc05085dd0bde0f2c8e787350bba004c85183128d3709ec34d437b926a0dec762821f1e9521863df88fa8e6f0f2c8e785ef0bba1cd41928737012216a40af85ef298a009415380210026028c05c83cb239e115c11b88611b7637d4a5e47378bde02442d494c5004a0a9c7b58d332336029470c849b0042004c05183cb239e15541e784e710c20c945d4818d02c6056c05384e10eea272c32e876f019e14c439b93bf02760d5403680cb0fba) (q (ReplayFast.packedGroup 6 0x26143b584c520552ec625f89ba8427084c5d84eb384263aca451c21311453c96109957491e3084c4784efd84263d6a1f3c21307cd050681a81408037084c00d42ef85de05021cac39502811e4e109879282b305640a0487990f2050277ad3bf028102e605c8140893f084c24f4edf842649e255ac21315693b36109964c93c7084c4f14a6f94de0502763c213293d27ce10989f29d7b084c9984eb9842643123a6c2130e99021610980848417082c0a046b184261ac275bd2f102810f1e1e381409487290c0a0468d8d1a0502753c21328513a6e9bb81409d074d440a04e49842647b216ac21305a934461098d10812b084c04a4e3f8426453271dc2132b4d28e61098a3892e325c40a044f1842613c271ac213251d388e109905a9c33084c8524e1184265a226f7c2132dc937461098f589b9f084c9cd4dc98426488a6ddd5630281366610995b69a7b084cab74d33842655ea697c2132a2133de9ba814099d7084c9ce4cdd84264cfa65fc213210506c610981b09013084c4044c83a08a050254ac213202908f611e8140834b06940a0495f8426428a118c231028108de11b8140847708ec0a04235846a050204ec09d028108ce1198140845b08b40a04207840e0502102c20502811a2e3458140850b0a140a046938d26050234fc2130d3d08461098210834f069c0a046918d22050234cc2130d31026604c8baa91d30e1449e48d9a1ee2cca458c9db00e62c0a3e2c34f009d1a764989088876338443f843afac060502191c30b232646c20dfc35f279505ae1bf81be826f0c8c57340a18aaa0c74081813b21ca1cfc2d584e50b3653a407785f12e4a1ccc0b588fd2982242484e40998646007c49b8ae7031a04dc2d3855501422a1c18e8743152a43941d78b652e4a24544dc8099011a050434e959c875f040c1a5944b15750286b5b818d0b2e0d7418583af06960d4459c8b2d1576050405093a9162a037c8c9883d10d20e9c4af8275202657821d7c30b01f6236459c4323875e0c8c0c592d10aaa02e455a9124875f062c19187b301721554076801f19060ec41b68373075e1f1482995b5209a148c294891502ca022a1d7c0b923c248941d790c51a050ebe05c8141075e2e4c0ae816511d2420c4584c8383160c8cacb4c61869e2aea49bca2523d20de451289372d621efa4dcc09f1371309e07580e71c2124de512847b012202c405b801f122904dea7491cf01da04dc49b9456982b27543b74be9869a472210ac2db17d2085c10a8b8897d32ee410d8b82976b02444f04a319d3631bc7d08fa528a23e9a4b5d4fd146208644b58fb0976300fc0ae907f24892ebe10f8eb697532ebc5d48f3e975f085c1128ef49753087c75e45d186a617425d2c1652b552e3e7dd8e5904463c5a414c8291bb635ac1118da28e8f09640ea870e8027004c3a34b8d80263bf209bc013026d0bbe00982ee82b3004c0ac4879802621e25c2c0132ab510de00984368167004c05949ed802627b258fc01323112c46009907c94df004c537468580261a12530c01314c11e8e00987a29373004c4dc470980261c22585c0132809021600980848ff7004c3fd47f180261fc23f5c0130fd52b86009937a949f004ca414a4380265042346c0130d1913ee00984fa9483004c7c74a3580263e7a503c01325fd275600991669313004c8eb497d80263b1a4bdc01325851d26009874892ef004c897497580263b7a4b9c0132d791d46009875092e3004c520496d80264c6a4b4c01323cd2586009913092bb004c90749598026535a4a8c0132cad253e009974c9293004c811494780265c5a2cfc0130b3d251600996949283004c823493f8026460a49ec013271924ee009951a9263004c9ac464f8026193a45dc013117524be00992ac923f004c882488d802622320a9c01302a5246e009895c9233004c95d4915802643fa45bc013116d242e00991969213004c8ab48fd8026415247cc01320b923ce009905e8beb004c2fa40278026009a478c5df2c9123b64768e7d04363bd2476c227043e388a475c013231d11164758e5b088a3c62475c8eb0442089c79f48eb9cfa089471a48e98172290a46ec21f1d7123567308e83044a38ea101c2030281234e46989891cb1234e16082c51cf10ebe11f80b9075e0502466c60f14ad232e2aa876e915f148c294907e90bf026c04f87ef8026483c80f40db96a2036a3a5c0b902821cde6f08d7b04363672386c5e929961cd22f9c5f30e1a3d5c15f8f9c8e1b17cc16582b11ef11abea0f80f28be7356c69782b31a7917c62a394cb15c259822f7d51d154517ae5c68b8f0b1117762c48dbf0a462ec444143cd89ce0f3425184ad1621139e25784bb09862c221e6cb1f09722c2a189c1511c210a566c68dfa803f007c1b342818a7e0c4488f41ed8f5e1cfc99c401f8be2066c2ef81a1003e07b4495828111f229f446d80ed0e6a0c4a140c01f125607b406f83cd06960a5448b90510e860a0408588db2cb625ec1888355175d0a561a581a106160a547b48f510f5e25ec4b3832511b507b60cd81a1079e07b200fc01f004a139ca5487752ca623e42f5814106a233dc2ee45eb8142255c2c784b91a9e17761bf891689cf0f2c4bd44a5814205021e6c3cd003e24ac01288f912ea594c1bf8f6d122d0f36009801f004600441e68975094a236c23d96b12a9a) (ReplayFast.packedGroup 6 0x166c2a393e1250a4cbc294960a85ef1d9c29982f714593d462e78f509c731eec71c4fdb850e02e40ad8d629c73465c8ce828701723724336821517023f6c10983c308da3ae4307929692971b7c369894b1c723c728d0cfdb1d4d38e610d8e38a33b0a1c05c82151702465c8ce91a12347386c1de51a18172227422b816504261ca4b8d519d8772466e1438d6301710cd619b833520fd3f6e23783c29ac7358c7ed5199813e46528cbc287047d37766b58ddd1e7e37528cac09b004d46465b98b57044e2d928c7c01f1371462648a8555209946162068d3f005e5e028c1cc9518ea087c6284c6b881e31ac7c84f0f89360f347878282a2fb19c434c4f9788ce0f0a778cd951bae086c6b84ed19ae237ec1138dd69c4337442c44e1f8a4a14842758ed09b9b35a46e682271b8932d67c08f97044e3932496d69d1371244670f892c8a2b32d448882270a2922ae4558ef1043e089c7104ef19de2086c73a4c339866087c61f45158a2a32d279fc0351e7d366e6cd821b1af13be677c8fcb04363a028b8c3c31b854576b29814f11f24572489c93d012123b64768912a2bf19c4309869e9dcb19c45d5401d803a003c4674d63876e3b9411082172722358a772cd8904364e446b24e65a2be389270fce1f043e086c7324e1f9c3e089c772516788de4ea209ac037007e04d25c1cdeb17054586307846d2089457e9c8837aa2bb1e8c9365157872e3c8a422c35f074e20f44229117228e4e5c88a50dfa1be23e28a7c2770a0545366f08e0b044e35ea8a4c73329d140ee2cd8579094a230481d94cb021e24c289dc1a70be944c604b93e7047d44be6978828a23f0c3c8ca4a55842a4e4488247a382ce00fc69e40a181da0282248d4890b061ebc35d917d092229543d151138f624aca87fc58f2e211e368db83a68ad303dc1b083a7234620f44208569222e45a4bac878c8ac703ec2b150778efe41da79fc6d31e7d2e865d093689f43077c7d04395894a0e5260ac01f18291c362ec870c9457010451550df8bce43fa0b5c10d02d51dae192876a9e8314ec7a04d1183be344267bc0b919ed427639490de9c23067484e420b8d16082a5d5ce1101710be617c938896ff0dfcb2988f9068a383414e85f49617068439185f48e13066c384489b82c6226a23ac21908e929be04e8a6e8f471e8c5854a418a5229023a8c74f0ea12bce13b95ca90e30d6c3bd831101ca0d2c289456190e21ee42cb91910a1a2eac506898d00e61504067847f142e27a439d80f9061e04743f391172332158488a487190e21ee42cb9191175611e4067847f133a29ec53897c514ed21c61b087b90b2e46445d5847901f621c429a85070b8a133c57989c72bf62732579c7b715e6335c57b487181f6158c3dc859723222eac0678871137a0fd44e6487181f61cec187973716fd158e43885630ac2494a438c5a30e7621c4986510d850a06dc87f928b12e2069c11f4b058bbe066c2f6869f1609442e4ac87f0a213037c048510585b6441410b821f179144165dc821917bd43fe2f185d7051254c285ad0b518b13036607821f18193b4603580269c37057c44e4c39880e103c626821b1871262e4c590ff1c36089c76850ff8436087c72750df867e573a865cdeb17062e465c88225171137ae6f58221044e2f226f5cbdf04462ee2653cdeb05b62f7c10e8b889817302c6d48ca7018230a2862d0cb1e6d30d686f90ff218a30d287fc223044a30da86fcc5f187e088463b50cb844e38ca862c22718ad430e1108e6ca16b088461c50a7844239aa71dc6070d3d08ce71d8232a14b02e49bf50a38cce021c100509d8112018c0135093911a0d22186ca87061a276a842c5f72f112d06a658f08967f2d0459f8588a1072f145e3858893b3145c4ec507d81ca01d2198c34b06612d8e3a188ca966b120c224455d8c4215722ccc4050222131c2cc975700b22cd25b0cb5916c60abc5b050778b5619cc9595071a0e21b5c36e900ca0e340043689002a0d30c9446547878e521e1a82fc90b2385417648487aca0b73ccc2038f3c98d710342038c6aa0ab155407950518f5e1d224b4d75700be016c47240eb81d62454b9289689e8f1004299806703e130267a391ee9803302436a8c00a08f16a4b0d50458e464a5a81ac75b0ebe4c9a815d1f51af5408e6b88dbd057a37fa80ac6bf25c52b368078acd1959403e25c84bb16652b3680790132d0e130c5665013a00e430a807cb3315965a1c8034125824a0642803c4c3095e2b524f3c4ad164527965999547159912f654389e7097a27920bec245048605f27eed49d138d3e8e53e89d69f4300ec829895e9ef3166c7bc4f9fa142184434f4f9d8a7e0e3a4a7c6bd129d3e3e8e98b229ef3151c45b90889ee319c434f49218c2a4afc44189209ed7175c9004aa98a7e2aa27b4c0dd004d3c9e2fb8f709e2719dc1084ed58c261a625d7ced5175e3c9c10b8ee4975f08945d74ed59f4e3b5410c8f129e8708440aa87ea914b3d2479d86d91e8520e630988a2905f229441786db10713d6e4ea88e49eb319743884f578c6e17d27a8d79108e13cfe2fd84070c3e5a4208dc73b01f2458408d48e991d202424c2c98517632ccc04cc09913b5261659689db0f1216bc8d387bf0a9203b48e7810315ce4704872831d030604ec5129423085204fc5818bb115751dae04086612e32)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xdc4f9825904ae2a1c60682ff0fd62afc50c874f0f5a23641af8ae69433495c95a8a1915993d1e0af831f067e058c0a782751c46531c740c15f06da0efc0c589db031e2ccc0c2889d0e5a1d5c8799539027e286a513c08d197e374405348d984ea08fc13b8ae90316061446c89db144e0eac4f98b17064230d425c81f700e62afc33093209ccf399c11182251cbd37ae4ae897a972337ac5c84e679f9608847404d33ac5234ca445c6c9105d221612d825f2d091ff618d875b10aa1d743a982090ffa0c943af801f007e057c0ae81650ade05fc44584a50ee63d1c81a8fe9110a077c0e3929305062bd46d48dfb1bf246d46c14885863608242d5823f1cce07c412c88849ccf0484460975723b6399a7f4d52f09ba138409097409e8f0c943fe875b10aa057c0ae81650ade007c83b888b021e1d743a9875f0b565bbc35e93b50e2a1c8430793911a0617d4498903b1e8d222e6998d628ffb0a24b2381d90eb621543fe877f1b92057c4458e749c8f112c7234f6f89ba399a784d0711e963d343678f3c9dff016402e82691e2609c2733c3cd1c010c1e45d830694ab295473382b91c85295616782b51edd153e69e8a5509e104d609a82c505663c020c6c19b033e08fa09ed09d0b1103ae19280ea826b3bfc15c8f0681d704d40c6854f01d601dc09e4135831a04d47f480e7003e165c4dc8027021e41941e1808d0a9e358c7848dc281d7063409a8fe9003e165c832854f0b4e1494298810101d626e4087808d156a45c27f4c01f031a165c0b39127020223f2784cab503b64a8a73acdc32c8d37a61c98bb512212e3e6e98de9044e35b255fcb8f218a08941108e749193232456b84c1157d03c617792cc801b166c00680f11d153be65c29569004d3a2e0b393e111f939fe3d79684889b33442268cca888f2e142234e69870e566a713c0411dbd0bd677c8965043e089c713427385e60bd41394e479bee381c6188a2f1b0d30ce0b190a120fe1f524a1c9431866089c10d8c529c2f2b2405689fc95432a845754cb7a70e05741a24c41a1220c7a606c16309e12f9e6678cb9181a51446654ba1844e39ec65b80c318810b8623182e0970f3f3c7e48fb71d52514463e4b559cfe39c470b8c4128a23a125a9ce691f56089c7f44ae186a25a8a54bc4d72da1288e72c870b1cc525964b28ef894330d7c1ae8a19095a288a542d40d150925ce0c88dcc92c30e149f74889897203443f1888111651f0e2c691788f63435472347ab90ee22223d4c3272289120e7e18a2f1f610bde04682430f5240f46e84209a1ee153439f87b1090608245a791550d8e1eaa104c48305ee007c3d8873f0a9a08243e1886f16aa50bc30b89730f6215343e196d509064ad4351849b04ea5bec12882472c8e24445d0896092e70c6c00f897292c32814ade8ad88f8708243d8848305ee444c3be8f091a061cfc3d5cb530f5508262cb87b10a9a007c39f90bb0f862b841048e2e8f870bdc00f896084131ec43e1848305ee07343ae8597152e4ad42a6873f0412057c9764b5592121ff25a9c24311f6591a18fc31f287d2d3e0ec8e8a923f2d5448f8b53059a2e1a48fc2b7056a2d3a384c1e917cd120e2cb801f05ee46fc2418709047e097448f875d238546b61ac91aca39309640f851c38a9a1cfc3d887710e1246fc241823f152e097492397450efa057c63394f48e132a5c24187b10e7e470cae8815f05ee4e943d894f48413082431b44838f6215342e282f7003e1f0c39f861709061dc4384911315c21df43bf87350d62071c34284a504111c2636382f70f62185c8e48a97003e1c242d589770f42226a384d1c90f6215342e285ab0e11120e17b861723922a5c3d8854d0b8a007c3e185ab0c9a198457086b509061c2426d44838906206a8e6c10101fa4f5401351c985ee17343d886a9237e08fc2bf825d248d46fe3e187b10a9a46fa8aac7b10a9a1f0ca0a932697a73c5462b8f19145e3a3a5c4c403136d0a6607b82992d8925b6563895386962a6a201c34b13550bde9738953003e1f0c3d8873f0a9a16ac5c48bd303c2193432b831b12da2b84335892f2df613a48aa82a305ee005c201825d282a4722335c6770cd608fa8e4d327047d46fe7fb932697a74b9c0f38952971319844a94b5597a62e2415d8b548f871ec495a801f128e254c2cb95d308f25bbc35e877d05121c3c3e18d02a1b301640134a5989d6029a322c743063a040c2aa858d0a6e408443e864514b2436427951b783b208dc2918517156946d602895e4a36717dc310847497932f2436d86df17e52f265e086d91791249e49391b189ca4a94bc884a4a35f13941f89104a34f043c01349278a42145c49381dd03b610ca493c5210a2e249c8d3851703c646bc0cd804109d6043cac58026a35f5b0452a51a7833613ac28b84a500823864306958b23293a2e0ee8770833306540cb81991d152e5e5ca8b970b11467644e80d708ad314661e821b18a1465e1548d30a273088489c474b972a08845e743c5864202e41e183c5050e1d2ca2294b323451d2e3a583c5272246723a5c74b265a43423a5d391078a22740af874a955f0b6c10b8bc0878b183c05c83c30d3e19bc336919702be00fc0ae81651b7e1eec8d3960b078a14a45578770a35738440fa51a78a2e148cb6951978c1e02e434f866d07863c9439a88830e1a) (q (ReplayFast.packedGroup 6 0x97478f8cbf08b20e1c59e4f1f86723882699c9f308be434419d939116bb529c5d28b5716ba08845b24969806e02340ae89f30b3a067c1de89690106009c8ea84eb01aa035c5fd8d331e3e43442e790a9294e1e0c3df90bd140d3c7e8ea859d077a20a47a884d30f7d25a602c805f00ba02344f98eff04e2083c4b4845f08ce1ba42498ecd0d9216ac73a8d998ade2e924b4c8291b3227cc5af8b7312d2380c8ef4b7396e62d724b4c9f3006e167402c805d04e2077c1cc807b02ba0ef46018969257a1ec46fd8da9044a375a4b4c3bd0f7e1cfc4b491de9807023427886f517fb39d43df4bcd98062ff45e286cd17993bee03b918e9dcb3a3c66090851e352fee9898cbe968f2d1c1128b4297db2fec1128bda97ab2fb41128bd49d871c1c26f4db19d76087c78b4d0d844a087c6864bab9b622eaa629c21718a5345668a82171a413a0674086dd23c93a067dc86db1e2d1b5678d8fc30daa3f2a701c6a108c60b525d5d6a517563d226d8d6a5044a085c77d4bab843e3b0a21ec1b908792a5615c8db0877b0a1c05c919b152a3a044148041011a0c841de8bab0bb2257a54ad19b050e023454a8321077936167018df3185a28bc6c24a9581723b945d58a9510512dce5b9822516c93a068689167078938e69c882e6887b52340fa433d8df61ba4ae48a06862b1b6436f8f1a85cf0b9c18a816302be0cf48b083c4867b0c540af82e7050e01a405c828721960c540b1815b172638e4513833f1c46063c17389f3050e02e43ab87bb0eb210f218ac28701720b9c71c8829050e52cc88842e79c720c5405c82e7012a0f142ce80d702ce0ee444e431581720b9c04a833d078a167418a95170772386a19ec2e7078a0cf49144575a1a20cfc83f433d88da0f1218ac2e7067a0f1414380b91c7252cc868833f062a41fc0c594a6862b0a1c18a96e6867b02e47ed80958b0e15ec2c08575067a025246ad07302ce035ca8b437391aa56ba173c0b905ce0dca73ac7811ba1036e65f80db1d65391616882d31cb9235646a822704463c7a1b9c287047e0dcc19991a286e70a1c11f808d0172432c5c98cbf1d6637442f482a506e6029c1de4ded8e625f52542cf29150a1b6c3688fe2950b2a147f049ad958203944d64dc78076173a6dcd06d0c425dba677cdb91bda0acc6e34b5186364252244c5a909111abe67782d31bd904f65a8813c808b5e4406b8ceb008a1aba717c53f22d9353e33286829a7314842748f56949329245654d2d9166271a234c4691f3d32c68099007166532b613e89da98134e6426c4ba3961e12e41464b918a7e0cc25c1c31d16c52a1636a8fe6851b353c2ad828c816702cc3f84a4f829e16745274a41802a005c8ba82109433242c3d6494181fe599248dcf931a720afc7aa48d985e6518a31ac24725dd17762ee8d2d059a39122eec2b7056a34022bec58d0a6e30244db44bd856e24721dfc35115cd01a63919073094a16748b0978321962e4c11f8167144e0cfc71194c700d2175c52b40698e4641cc252859d22c25e0c5c990cb0eb6059c11f8a270eae0cfc9cc806917461c42034c72320e612942ce978322c21d5c222875b21962e4c11f8167144e0cfc9cc83bf041215f403443bf8b3a1c8c8399161094a5e0c0b387570eb60efc11f8b9300d2111425e87b3213a15f486593988afb20bc5e482ff20c112f6bc1823f0e4641cc3a787570eb61efc25e8eb317465bc21dfc4a5050e167404f8dcf0eb60c7c391907302ce1d643ab809b003e0efc2be846309be5afcac58191004e16b490484eb27320a943c087be8afb1294143872320e61d643a787570eb6027c6e7809b0b3a007c3df85ab097a17d430a8471004215f4a8581f31182009c06c963319620a9225ec5ab0efe110468288648963053c18f809f0136227446c84eb094a0a1c2ee89010962169c2a692b51fee18d49cc44b190aa0a240a7831f01b259dc275889d0e4616740b3801f0962176430786570c2a1b2447d8245048640c45a981912d7e137ca1b8cad14322a1409f84bc8963290452785190b5a1c2425848d9803e009c848874302d5193e0a7801f0c9e0c7c44e8723003a4244966837f2a6643ac7068e2f0be9193e0af8165029e0a243d183c31ce9177604d859d029e0a2400f85dd02be46242b78d8b05fe1e146e4914c8bbb16740a7843f113a0c7c2d491610bba18d619f88fa877f057c44e8723050e1d5c1df9087054a005c00e80d925ba5b7cb19975701d61efa1dfc15f113a1d643a78757003e058c0ad91d3077e026c04f891b2dce424406c87bf146a18548e843bf82be2274391801f02b600747638cdd06fe50eca1a92dd1c1a0644bab80370c9e3b7c31a406991b2057c18f889d047e2e4c5c18a27067e029c034843f077e1d5ca9c443da9fe4a4c1418abe877f057c79091391c7901a65c988d91706057c18f823f144e0cfc0538333011a056c8989399157e01a495a83bf16663c841a8901280d323645c98b8302be0c7c11f8a27067e029c046913108ba540c225889d0eae1114034843d186901a60af8163063e289c19f80a7011a44c422e94c702b6027c740889d0eb21d3c3ab831f003e230401380d92cee07bc3a7875900d202041868ae706a23c1a46cc15f063e2274391801f02c6056c13a8b91047e2e4c0468a271e8e0ccc19f820f12aa250449781ef0cb2) (ReplayFast.packedGroup 6 0x1a7c233845f08de26bc37d846d08f202347598ceb02ba057c4a283bd0eb61d443ac833d127e149ca529479085a1ec219ec5e3067a24c468149afa7ea057c0468ceb010a2d7219ec1c3067926b69f88f2093471bac4d184d892ab029c71b4867972a086c5f245dd8bba219a4a7ce7b1f82086c77949078f7e38921dcc9af19810afebc197991f8e0afc0ec8f831bb2057c1658d46857f5e6415f8fb91e325e0c7e383b902be37621dccd4705963e0c0ef80c718e90afebcc93911f863c6410c8edb011a010469797831f8e2f6c5ee88cf0b3a053c2788781213a3d8c6ec815f057e351a1a2c609010a2c2c1a243338f761ebc57287b90f5e467c3dd87af13c20ccc5148abd1a462a22199c33313ee345c4f443338f761ebc48383b90665241e29b858d21da4fe452f43b9872627841dc8f3906220c2c4ce8a5f01da20dc1588d4087730e4c4f0834b14be0c2cb6b891d17120adca7480ed0eb634da199ca8123fe2ac2179c3b90779036e06d82890cba1c5c3dd80db051208fc32e87110d7e1c5c3dc87af05e6057c698909d047e097404682590cd6097c8658b93031a226c04f8f43120e0642179c2891051084657184bf158d036e144865d047e2e4c86585a30c36036ca0f854d0aa21554108870f0eca22748ce936e8423023478986b9029e1afc0428c0881b733bc11f808d0b46507c32e861b17260dcc0c6849b1a6222741848333003a27cc1088c3512aa414484e80db0b265dc43dd832503e20c6c12b82f31052064491c80f5129e26dc5718073135a38ba4a7c3511936253c1af95531339253e1a889dd018201cca7e8afc85e708fc8658b9326d60bca199cd31047e432c5c9818d0992253c84e82f389c620a2155ce87044e4032108c2f306660aac2f482109a1f289c41440db811a08442f48d3101b6465c232801c99df057c4144cb78a924f844a441798a3e1d9c0bc8261049e07c2640c54701e531fe14493b4976b09946c347ab8bee199431087ab1fd52b0601b808921b126ce4d9900b20121b447a247918b5a05243c84a9788b22cd23c8c791030128f6020808d1a5d22de68d89d527d617d2317c5270c5e22da4d9d4171e961b3436d8f4c92d70a2438948319aba357c3668d588e8f177c2f68697031903c600f80f08d6320c497483a68a3b147496f464f9f7a089c73b44b18962193a33dcd431a12351ca288d488b47118c0218d3c89c702340ad80a7273219ea1fac6570c35046e57589b7158e2b6456f8a6b0b4601cc2a083f509c6046a009c7430025164e14481a8899f1d0caf841a98f72133c0d483f1147a0b8a0d4c479099e3c940d487b90a9a1ac43a38d030b265074a0747478e8e25ac0af928092d71ee42a68d31113a0a9cbb8919705e61bf49f7921c8e8f11e400e46b188f2133c79287b90a9a19c434f860f285e1d0c51584791a79133e0d4823f0f7211e432e8cdf0e8e10464f981f083531ee46889791152e1ac423c86cb0a9a43dc32e88d506120c940ec81c72f06386430981a90e2e133cb6092811dbe061c0af8411150a25ac13b8ee51e3125ae4d98ad31582218c4ff4411975625ac168835115b22b3c2088ac6950b0d4456f48d58cba471c30b92f28313043c4988e8a82fb05f42a6859725023e5c2e3417d831205f46e141898a9a43dc104817d0d624e4470c90530e8614b429185310c2e176cbcc97910b4e03ac2cb804111aa171c54281db038a482c0c495b509e205745088d0f0be62ed410f8a30831315342cb85c701d6169c0a7834122b6059c278824f04a2037c2c1849903120d44ace4189831226da542c17d27220eda0becc7f02fa19c465b881282fb31fc0be854d041243dc2d380eb0b2e15bc940804112be175c2ec90530cae14c43a18c810732407cb608eb32c4e053c8308aa1150a2b9a65bc4790f7226fc34f4c818a9a082487b85a701d6165c2b78a110b8e1e8c9cc808d0676374263fc54d0b2e4a042e38f9702fa20a25bbc60f22f905f60be824321fa09042a682090b4e03ac2cb856f0b8e2ddc4b481f308ae195c326909d01b6165c2d3814f273245725bbc75712d207ca0bed0f70412090c2a686b103ba03ac2cb817d0082257c6e785db20b223546778b7715422ff68bf8a2896ef2a345504b738a9a471a5b7c1dd2ed52d7e0a883b096af16ac2c446af8d5e35b2582d0011ff61b6c79e486190c232047ea840d1fb121864308c7f081e3f5a430c40910c1292e0cf8b0492e726dc5028a6b15c65b5c5754969806e02344f9859d12d2059c0a78973048643448974973806e02344f9859d02ce053c0cf89191dfe076c0f2912492d327cc22583bd02ba25a412381db03d2090c4b98703292611b42338a4b16ee2dbc5b48b571e7e2daa525d0d108ce16741de8575260248643df4973811a00dc0cf83bd02ba25a412187ef03d207940ed824713e616745258973171e0a245fe91912956112c9cc8e231da22b341cb8ddd1bb12cf665f8e20949702340ae89f30b4e47545258cbf1ba23414b174a4b806e27cc8ea808300be016c4b4815d048607a40f281db039e091c2ce819f041e2cf45af92190a9a118c52589d50e9e186a5afd1d50b4e4e64350962e967b083c0cf85170a4615fc2e395071a7232dc8a9496992d234cc5af882903c625a4699803702ba27cc59e91d51c06477c0414b3d93e60ef45b9859d011a))) (q (ReplayFast.packedGroup 6 0x526c19386670262126c13e954f00a61e2423983932a4202240bb80610c4a0c640af84a520ae13620b8c03d035a1a8c018823104d504c66ed828f0172015c63b8031030a3f3c1798f85026205c404482d91c4e01a47d8844b13b61c1c2648fc3017e012c8c24171817200f413d8f1a826300f478d805702e231da02bc03d1e3600c401d81310172078c7e1827319a2072402b8ea2851f062c1de42738d4600c409881b3817200ec0cd80891c4e06ccb43944d06f206143f741b3a4b6062c77d4131806200ec01e86a303663b7413983391d46188c0f18fc30daa0a3c92d89df1f6217ec09885d1216d04c6018819b007a06cc1398ac100760a3c92d80fd0d460ce4044805917be2f8471388fd01d6039c23289b909e23f3c8948131289a122413584c90f3e1efa147c03d0d4600c40f186d51f860ce4751827303663b743338405084a3ec42fd828f0d06112c7134339839200c2139c03d036600c4b3a81c91d4506ce0188231006200ec01e8f1b03c63f0c30f81df03923e14751805719a206cc7e685f911220d4ca389426836700c401d8dce80af00c4a2c881110ee17e46e78fcc807b00c40ed81dd038a31dc7e18ea303f600f4a3a881110ee015c7d885fb0671015ebc88030807b08dc018cbe117be00c402b81b3047e02246ed827318ee0634560848500b2096c7d3840b1d46188c78d8e5d094a00f47d8860503461ffc403835310ee51c47c2812f15ca101421594671f85121601b815f13e6056c5138c0d067e0544a82944d098a2b92139c40b1d46376c01881b3047e015c72e8bdf17c209cc0af8d4905763d943e58485017a138c5134485847e2f7c5f0945b090a216e053833f144d1f2e05d8a4109c70cfc271440b806206cc1ecc257047d09ce02b8e5d28ea4204139424f8936549a0d9ce5d036631dc02b80310326092c122824f1d463b7431194750cce0224405880104e60b647d883c90c0a21cc38c801f07b253747c281f32ace0b1c3048d49007e40443e69073117607045bf43d99cba06cc63b803104963a8ca3a880b1002015c13982d9102221dc3118fb103ce3f0c2fe8339881a190216cc4630457010c76f41b380620794115405780ae31dc16c81e500ae31dc16c8b5d00623eec02b8c7705b21a8c78d86d7047e07ac72e8fc30bfa06345608037011201645ef8be10366496c202862b119e23f422596870b3a2cf412d828f289a3ec449e8151067e388a16cc03100ae31dc115cf851cba559c163801f1a92035c560405783ae3c6c7dd803100ae091472e803104963a8c0168edd039a01a40f38f84839b51d440787d70cce014403a84a90982014a02bc1d71e3639747dd8fc30bfa102c75181cd1f0a0b1c02b41d7818e3eea0b8c0c119a100c6668822b1e3600c40608c7680d3044c02bcd4902be376a018c22b1cba1a8c0eb803100960174751945f1016200402b806903463ec46ed8463084a515c5ed4069806e08fc0468bdf17c2233c232845904e23f3c78f815b12d1015e72e822b00620174751804b28be202c40081d700ae1b2c01b823f011a01e44ef8fb10c0a068c467846508f240e47e78ec32eee3f0a018c1d700ae00dc115823f19a23c6c72e86a315fa3f0c387861f00d200c404140698bfa1014269842528ce27cc0b88fb08063063401b88fd1cba08fc0468027122a3524a82803105b247ec06d8069119d0b663ff835328c23a8c16381d31f09075e668822b03ae3c6a02bc22b1e36334402b81d7818a3eea02bc03704563c6c72e86a30936015c0eb805d03a63f0c36a8f850bfa0b64252803d1f62068c403887728ce10143e542d9847e02340c68bdf17c2233c47e859d04aa06dc9cc8b3d1f4e2a1c19f82d91ec9015e01b822b047e02346688e5d0d462f7c5f08ea300aa517c405880110b6233c2d1859d08b23ec413886051e3e0ce41ec815d029654dc02b485b8936068c7d88463084a1f2ea9384e085531d0c299422b99a208ac63b82a9045a3b7485c88170f8e073c5ee42a98d4608ac63b8cd11cba0aa40e781e91ca210e6751888f1f850aa61158c7719a239740c981e903ca3f0c0e78f850bfa187c75187cb101642ac1ec89f3003a3b1c76e803d0cce428c7d88327079221cc38c82a92acd0f666688ea30f96202c4268f85006e39745ef8be10896026c23184591f6200d41ea83d9080a13b4a6e82c72ace007c6a480d70e460aa4848815f174a58bc0138337211a4132115c06d19a2397463b80c31f7608ac1168edd2172205c4018273aa1a3f0c35a81a31f6108ae6ed815f1a92397411581e7087108ae72e8cd118ee030c6ed822b02be352413981cd08730b1c7c242739cba3b7466886a31d4607cc3e5880b057639148558f651f9a428c13989868457057c6a4816302b63eec13a8bdf17c207e41708a2704563ec440f824110b63a8c3e582bb058e202c7b28f85109a0cfc0f385891f86120c21c8a7f14b52f763e58ea297b73f347228b9582be35225c4c60916152d760e98ea295fb1c1c7e74ae580b25d5a4d7cb81042a084a19ec33d19d626bc1e18dc91702085422f866d174913a62748215033e19c42fa433d867a33ac4d78e24867b33ac4d78b81042a2bf419e8ae495fb19b43378ba495cb33ac4d782151702183c34f845f174a1c842f3c01f0be90cf638085e7093e1d4404d833c935f067c338860f16ee) (q (ReplayFast.packedGroup 6 0x4d61de83b305e60a1c05c834f0d860f14018868f026a0104404895f036e392471382688887013c1ba8687078a02e4361844321a2358a221c34f0d86434432184ad098612fc22f8aab1536110c630468781721a1c020801f0172257c6e785d90bb626221bac01f06ea1b1436a8185008227b236ac0b913ee0d3c018804f050e0bcc020813512be373c2ed8e49175656cc2fc82cb09091b161ba868f81721a1e143837d847e432c5c98d0e86eb044400f83c50b3a1a3c4fb85ad030a0dd40a4885f06fa1a1c9c8856f22b241fcac68dc08d1f02e41a7804f01720a1c1798e392722120a343c3c50b3a16b40c281490ade4282321d39108ce3bc2242c4850062344c10c8d1c8bf33b3c10c8f0689c71ecc4ee448f89864f12246c48d18a6317a246c21f044a3122242cd0d1a290dbe4249016856708941b741358082257c2ec8dcf1d662eac09a82191d9e0acc7644483863e0cf422b44438dda5e9a1d9c3b3077910e67dc8eef043639ca0a6c44302991056233823e87fb0ff458e4411ab663702205c57b176e2e5a1cdc86705b50de69e4819d1c22054a1b4c369225a35021b4c36919fe0adc7214369859a34aa19cc4010a66019c31b4319863239341618e5886330b3451f42df86560b7c64840018c42200c3e3800123f50a3e7128671051e38ea139ce25051e0c6437e8411051e38943388273036e1a7c2ed8cdc86330a3c712808d0ce209cc18c93f50672096438a81d51712227219cce25051e3dc44f98b98863300fc467428f8d263894868845f296211bc3478689033e119c1474095812a15d2147d3f5051d0c563a58be4851f053c49f4273a2de0cf4a7a41ed83da09cc2048c55042e318a139cf33042e3bb20f6cf3d042e3bca0ebc6cb00621af4144823f2dde07b4500878904e21e640eb41ed851208fc12a81ec849f194c49d8a1883af3f4466a8ea900aa26d20dac5ab0d0e1eb2034c9152a09015e35e896a807b1bd49e14031849e01a401e8f1b03ae33440608c7700623f2c02b81e31f8606d47e786f504f607247519459102221dc13990af09c109ce02b803d1e36075c66880c118ee01a40e48ea304f6078c7e184631f6217ecbc44057807a3c6c0eb8cd1018231dc01b8ddb036a3f3c034805700623f2c5ef8be1047e023412788cf0b3a056c601424f80623f2c0348ddb036a3f3c37a805717be12940ad81632e4e1efa0ebc0311f9606d40348fcf0dea4f0c24580a500ae00f478d8bdf17c2129413d827716662b5c1dd8a03126e05244ed9399158a1e5c57441b5849e01a602b803d1e3606340188fcb17be2f847dd80c5018e334463b8ddb011200dc1338fa700d203ac0ad8163030e496c339944d0a96097c362848d091e1afc363823f03c63f0c21683150c3224fc4fa4069807a3c6c7dd805700d209ec13e84c309761294565406980623f2c01e8f1b1f76031466880c718ee099c03481df0263097c11f40699f0a00f478d8fbb1bb63f3c0628cd100ae00c47e58bdf17c23e9c1cd80690dde3f0c35f87b104ca101475182df0c42426c38e881080d332c424680a70f2e1efa02bc03d1e3600c47e580b904f6015c12f823f0082389c044859d1bb606140348fbb018e31dca26848d1ea101a60188fcb0916022414781851f9e513437a82f318ee276c0348f8480af00f478d80b904f60a3c0188fcb17be2f8466880c1018a31dc6ed8fbb006e063c0c2815b181a3f3c37a87970766276c5998fa7144a2ce41b486c3150e27ccabc403d80ae3a8c0188fcb048e3b746ed803d18ee01440eb8f85063209cc0ee80411f8606d43108edf19a2057c83c8d49101e00ac08987d700ea1014206813084e7376c0eb82731f090c667c2823704e739741638b9483af376c0ec81d70eba2f6a0ebc03d18ee076472e8ddb00ae3a8c7e18171036a00740af8d4905a63f3415d977d1ec906d601e8c7700ae3a8c0188fcb0896094c66884830186118c7dd4171af92543201ec0311f9600f47e781711f7600c47e580571d4609440f2825303b607a47d38f8519a239747e182df00aa17f431081b5102221dc21c84c10c8106ce0a5802682e301b46ed80571d4609d40188fcb0936094c2e180d119a207a43f187e503b63f0c44088b51cba1b84a29942d1665015e018824d1f9500f637b8fce806300c402b81c50079015e7518171007b3c6c02b803d1f7600c435180c5018e09dc0208cd118ee376c0448e2700b2078c0d98711159a47f40c389c524b505c60b88c77007a3eec01880c319a2376c0af82451a92076476e802b1f0a073608981cc82e3076c0184131a13e3ec202bc031046e3c6c1188edd0cce00f47dd86d700ae31dc0988fc30c3e072475185d11fd6224441d90330952190a098c1e30061015e01882371e36075c01ec031007a3c6c02b8c77018233440988ea3038e072c1308f851f863e9c1cd8171046251fc76e88251042199c44a90990bf207f47e683271d9606dc9d24171806204c475181cb1f86015c63b803d1e3603046688e2705b2112c7d88d3f0bf6103420a413180ae31dc01e8f1b0182334401881311c4e0b642259799090504c601e8f1b00ae31dc0d68031008203046688ddb0262126c0cd86a3046205c413985390d961b540f095270c4a47340af84a5194509ce02b8c77007a3c6c0608cd11bb605c40bb9475101642ac01882311dba) (ReplayFast.packedGroup 6 0x2e400f865d05121c3c38a83250126003c28d93eb0a2e14642a3854d010625c43488121029e080c19c88f305420494a8b412181720a2432e870f0e2a0c6c1928093001e154402b854d0ebe020c75b84d9046a4e44090826f04da28441c981d302f2057c0a889ad02c30b3c1668d6082a33a2473182d11a0d048605c80bd032245646e0408388ce0a2404140938512007c39e87411486281c041ce6522be09ca007c3250636197414487150e1e015c00f8769285e020c2d6814902423adc3458ed306724e94ac68093067a003c2c4810f06f202f424c852f07fe3e6c0b08151004e0694a7a437985121c5475b870f0d16003c08781490b5a007c04e8c33174a2d7a007c1490b5a15c4b918571029216b400f810f09021fec299800f02ea545a19ec65d0ed20a24387942f010604843458057003e0ce4ac68ed3046a05242d6828904d6405404e8c3306f10ce61c2820321be3a6a090c65d05121c54387846705121974387869f0ce23992041c289064a0ce4041865d0e1e1da419e942f06361c5402b8ed30242053c2338f250d3e340c38686710b361e4c5c08468824302e44f0839315c23eaa041c09d01720a2432e870f0ed20c9419c80931a06178ca178a571da61a2c75b831b0e2a015c00f96710106071c0dc81210406095410289e1004e0ea42d38597019e4eba1d4c0b92d55048605c8289212627841c9836904de4e7c244945a810702e418d828900ae007c0418cfb04d628444798392810702e4192831b0cba0a240f883a90ada165c460949919d20484299841f01050ea614483a9076623021d4c68b05120ecc1d493f72ead0ea6b9083a8876733dc85490d104d50ea69d794be81270a2432e870f0d163adca17801f0b36287c2fa88b707fa10040dd852f0a4e0fe49d7809303e248dc64585f08127166c00f93fd19f623f4013809304d90ce6144865d0e1e50bc3b4801f0ae615fc2bc87210cda340c2fa88b7067206ec1fc975703e21e4c11e40578172082439f87af00ae19744e587690ee244f4b7787fd0ae6161c0c8816686eb053c47942118172292425c8d2880af015c10883a904121ebc2aa873f227a0dd2108c3b3042215442aa854704120ed43518b131602275c5948a3716410ed610880570aa215542a387af0412113cb168b131602275c59483d301ca3edcbd78d4c876702e410880570aaa146c3d7820929121aec2c187811cfe1264312962d1bc1084689a80570aa215542a387af04125bbc3c0821106ea0ea61a884a486eb02e4afb421181720844afb436d93a228748a08ab084230d2c55880b912da0d2c0c28aa280af1ebc42a805683af02e45714057817208242a385550aa2015cb5187af03ae2b8c56f82110afa3f046f08a6b0dd65f0c0c8431581722b1a0ebc0b90aa21ebc0eb89971a2219743d38ac680af1ebc1b683150d26015a18ac0b9003e0db424885510412127418a436d803e251c2a8851b0f5e1cfc104836d0d221a4cae086eb0d161d2448486850b0609844d1436d8f5e31fa18ac0b90aa2151c96987af1f823fbc4b6830d07a62b3a186c0b915bd0bce1b08a51074d0b9e0878187017a02743f842878226368c0af8d1c81c7038c68e428396ee50948be418f8b561aa43d290a11215061647082d1258d04d613982fe8173061405c82e7077a0bcc14140b9831e04d40c280b8826b43dc1d48134831f43dc14340b9831e04d40a780b9076a389418a94b102be0bfc1e2857529e90bfe1e082b38566120c73142b3856656a2158c2b31e950a2e1cd840b0b110a1e143818505ce0a0c1de4287826a0a1c995428382be0c7a0c5c0311f921b347e84185830a0db409a83b3050e0a2a0c2c185050e20d20c2c3bd030a063c09a418581725e0c9c883bd05e60a1c0af828306825b048588d190be608940c28f671a960ac47c4418581720ef40c5818521ee0bcc14387bb02be0f9cbc193912f2234642f98225057e1b6c599830d027e246c69a84ef14350a0e3dd80b9077a057c1f397832722062c0c2814f1c32176c2ec85d72f325e4487b87b300820bcc143819b05060dd400996e7054e337400b8535156a14a417f833f004212145d584e30d92323c2458269035a153c09f85f90c85138e9c897831756057c2428ab50a5a5e64bc880410d0e323c9558083014a07d40d684e30a9d1a1ea2d826e8c87483409f898c85ff058c17f8c0d111514d62a8808303ea06b429a8021105e096493645358aa214d428c96e702be116442d84851756153c2dc813f0bf3221c3f28a0d131a09ec281454f85962a0c59b82f11441138e09f855f13190dd659989db0a7e16e443f916900263374543813f1e82286a141d0f7077a058c0c2814f050e02e424d82832dce337401082ff0d9220bc1ba8b3285070bcc14d874320b242fc8ca828286eb126c0a796e719ba008409f82ff14290c864528ff90db63ffa141c7bb0aa20a0a09ac0b9026a0d3c143832106ea398c7128f2121a2120e1118030864302e409a834f050e4e4470c9783064200c42ec83bd1d66057c221c48517560b2c2fc434f869e2ada1bac2f3050e02e4173848306f904d61de813506ea02e40c587c513550dd61de818b030a26344d584e30f76142c4ed413581720dd42218287077a04d436187bb0f660f145518abb0bde0df425b827b0082056c70c81632d82538c5e595b50a9d)))) (q (q (ReplayFast.packedGroup 6 0x43c8984469a23e48321d0c31502720d5c1d0834b253d0e8618a86cb2bc204e42ad85590741113e506828182fa0a0420fc20916010a0618a8f6d027304e4538417d81462c1a09cc0a3160e08240be83151602482450680f70986406443d9075023e43e409c417da9e626f209cca9b0f025774b0c86a32d162bda058d1192419028e09c83150146158405840a3862a04e422780a3062a04e407589bd2bc20a04506921514e20c6c0be80f0850304e44a688e882730c5454d835b0ef604e407589bd0922254c53e85132212283209cc0b912da02e409c87890f7e028c6f04139851202e418a8953003e028c3c48139083e11a41408afb0b36151c0068dd3072628440b380e90762043c0468d6288d30c541af835b14a5107e18d8139062a254c0518dc5062226f2140c3150ac22c044a9858d062a0a044de4139803e028c09c90e5063a1d0c08180e70cba2d8c84394ac8273155418a80a30f120c9405c839912820e4c09c8c271f35100618a827d1531028e0518315080211a4240841f0d96138c24281831342345c9048998890b1004506441f862a12140c1841e890b32b418a4481890a100423483150902113a242c315080211a4580895325ae2a2c506446981460c542b08187083f09f45054401862a107c0b4840108d22c02200c4010a320c5220fc0a3062a09f418a841f0912138c4de83150616028c1ce8309153620dc14993dd14e1107e05c83150802122458084e312da3ce2200c0a304fa0c52051c0a3083e26f418a848506c214d4051837f09225d6c1d386a3107a41d4b6280a50802320a242c48501460c5427786cb089d14d6051841f0a6a26f220fc31501d6107a29ac31509de1b2c051844f090a485453844ef862a13bc28cc561160513be05184811605138e18a841f13b6120618a80b1960202c4240449186220c52051c3150146061c5808183092226f496b8a8a8923254c18a40a3862a028c0758b01141a254c1d240a38922028c4f78983062a21c450485470729028e0518a9a893b0394188878c8147028c18a449195360c545f48a0c8913158404c4485830e2832241c31121e1107e5808483204221ec88b9075204e107c53880b1089d120e241974b15f5120e0a78b0115f653b4887813f1419113e580844f14e2120c9048a0c8907113c538816908d25c0c4de444f8906113c50644838616409c4de853f2bc22112240ca71089e283481389bd25ae0d4482087751d35113e185816923263ce4227887b06a2408425294ed15f502c6b818b01137a02c4234c3110a7e28341b080f705e70bccb6c8b8b023902c658080b115f643cc39688de816346a408585ad0e86007c472806508d202c44984469a352042c2d6874311ca01940a797d52cee0224a658027013e515a227ca0d2dae26f220fd01d1419102e144837f073110061a8831b1ef90f9e79d82cf1c650f3e04e91a6878b1494865824515390f06045808d124e329a1decc630b86307a1dac7b9001d0ece78b8c5708123c521d4cd310eb60c7a1bcc7290e4234c2139c7011f2d09a6759823e84c70f3c18f41a98172003c0d4875b003e0a24101823f14861ba434886fb021e02743dc8325067206446e0826312e20a84013948d2b11098e0dd93eb07fa09b40f8805f017d06a61448203047e1a2c00f8a43001e1a4437d809d029e06a4a3e81608353232c8ce889d190230520b0cb0b11e504f609e8d4c82b305840a8413d85a63f4a090c5fd101a22444499099100251a400191fa8237043c04940839eee0adc6ac400f8172046c32e801f001e1ae402b808306360c9437592b5024225c450f8693027a40a40ef81d30d223b4c35f86b305120564087815f032211242d683391036226c3c38d3082b3007c11a8037021e05641338d752899056605c8a1f003e09a43f88a11072623cc1508723025a40aa09ec0b902421a4435c8289003e04f4ac481f104c6099404e810f11fa05643f58191126904f611e8121a7220a24139411b81060c6c00786bf0cba0a2400f8717023608fc12c825f011a09740f88a97006e049417f80b900ae1b2c252820313c2048426c9499080a36046b6862b1bcd048602b85a70b2e4a040af815b027a0da208dc2890cba007c00786b30d7e046c2d384790a9a4a040d481a71a36275476987690e421f5208dc2890cba1c5c00f800f0d661afc1bc811b034e27540908768823702e432e83791c56020c0e381df001e0c9418d86bf00ae5e44a0f8b870aae0d4408d4379af06003c31387310e421acc35c86171616020c2e6875f03be0a2432e87170d7e007c04e810f094a1364952958b274e10cc47e80930a4e0594b91412582921faa049c8fd1ed1020e00786b90cba0a2400f92f30106024c43c833d0c2e2dcc092433d83de05e612c823e824b003c35c801f25e61974041809310f20a2438b86bf11aa04862a884a509b1024e979865d05125e0c66f823e8107007c00786b30cba0a24530809305124e443bb400f8cba0a24387800f0106024e42989bf0cba007c2aa8ec12592471c39e91cf140e510a041d2f30cba007c9c881f703de00dc02e928d11fa446c53085290e7a19b43378d051a05003e05c865d05121c543878057003e0c6c049800f0a3615342a8875f27d6020c75b8971024215c42b9872b272202740b2816309b2126405e8b85054227841c986ae8243) (q (ReplayFast.packedGroup 6 0x254438586f50e02000c00285c300621b2c0b88c4318ea30dc63c86210cc6000431588a903fd05c601881711d423f1472d947521021e520b8c1711d4a384c0fd88ee82e3266c0184005905235ac6bf8c2302e23762001c951000611e42e184d70146427c1ad400392a2000c002846309a6028c1adcc231bb210346ea400592a21c2c001870100621bd436596c109b2101441d8d7f13363762001c9510e16000c23184d301460014030cc5712123c62002c9510dea000c23184d301462334264845908ca01043858701031a1b2c002835b16862d146258231011a057c42d815b1e3e09c4189819100c24aa21adc03100de002411895df057d002676d840d1dad00164a8846309a6028c46686f511aa07ec225870100621c2c36581f908ea258c4cd85ff1f5d000e4a8870100621bd438586cb2d821364202883b00063a3c7528ea11d1a198c0fd88a70bee065c10c815f1122225c43b8d09213221d43eb8827290a526c355827f001200143bd835b0baa5e7439c91028007000c78c8f1d0bee5db2001c0c10ba2199400145d193363b6a001c05104321a0c7e28ccf28ea26d464685d10a72202c00187d1215601d4a4d811106b618947d2468384321a0a41dcc57188631d462585f70432353a26cc0a3213e136446688d508e6198c0fd805318ae312ca8a883b04323faa341c5f70d05254614488b70156010c04489532722066c30c871112d2427c9528545086a321429783fb029603a406e89510e46346a4b4c8b7272200c4365844b01b608c44b189691e323a3c78b89a91d6925a60638e9f1f7246cc76c496398ae310c63a91b31895254e14481f08c7f310c63c8af50c7e303a4a6c0571579251e6118c21057230ba4a0d2ef0c4d24fe6c7815f1a2524ee3108d66926b030c664492d9cea189a491cf81123739641638d44922b057c04b890f90b60ea2367c90f0dba1b3c78e490f9e2e1b447de490d986a11142068e568d43475435095e69213103478a49079bae37542038dd891e73c5c78c84071e2923761128a9e91b31b443668f1891ab31e47d9840d1f8923366218e9d081a3a82465cf1511ba3cc2464c6271fbd22de2188963014522d620680a2912b43ec051407b80f6028a447c0df2c02028a445c627009d21e63ad97d48313166c2a3818890cf581c12c8e6890bf0fdc05145498b361522424c2d31f7d1526076854925b23a2a41ac0db0d252096ba080a29043152c051481bac56028a176c0f910f621fc415916905da0adc4c7480d861e2e42404cc6b1f290cc61858330817302e448348078172300a401c0b911b11ffe05c8aa08afb02e42be43bf81720efa3fec0b915c11fbe05c89728f9702e46f447c5817223223dfc0b91c2d1eee05c89e48f6702e46d247b18172243a3d3c0b913c11e9605c8ac28f3f02e44fa437781720dda3c9c0b92c3d1dde05c96308c4b02e43124771817227ea3a5c0b92ac91d2605c94948e7b02e4a49472b817251ea0c8c0b903211c7605c8a6a8def02e448646ef81722b42375c0b915911b8605c89fc8daf02e453146d581722b2a362c0b915a51b0e05c8ada8d7702e44d846b981722992357c0b915a91aa605c8a668d1f02e456e468781722b62342c0b915cd191e05c8ace8c8702e44db462781721efa2fcc0b915d517ce05c89fe8bc702e450245cd817226021c9c0b90725165605c8a928ab302e453440db88da0a24bc880db029e0df227cd791047d0fbe2a883ee851f1bec14740dbaf2213e4236846301b6185414480db0e42063411f808d010a346c323871089f311b422e8463008611ac6df84f90a4213ac27291b1194e067c04680db004e4b3c03d93ec89f311b422e846b0b125e441448b92867f5e44277833f0ab213e498e433faf221734bc885f309de370428c815d0b2a0cfc2f145f396b22d9c1678b788bc713bcbc8851902ba388a2cad5b30bd216522e6c4e507e2464219fc33f1b8611b47cf45959d660a246b144f989de5e4427c855982ce33a40a5814f210d13e630a84ef2f22007c3b9804709f2003c3ad892d11061cd452b91df0e422d8447e8e228a9f166c0c445358b3605949c88ce9119a146628c8ddf1ad60b4c67645198a3235e41688ce48a330b3c1668cf289df02e42ce859b0b2e15c427785190a6a19fc1e186ed0e0a1c0c24a8de106a22a145718acf27262b6229ac0b909de166c2cb853510ca5e0c6e182471d660a2412189d30f7e453229ac1652d0613bc0ec82890172370c12385970ae645343df824325dd14662ce8e270a3213bc1228dc28a3302e4277859d0b360f0c7929391048a1c0c6818de102ca0fc45428d9b059e4a52277c59d09de144e6b196c1105113be6b1859d0b363c949c88d03011a19c434f86071e4a233c51995ff1455138e05c8aa689230a241e144898862028a227ce071c02101c6fb441f8e9e1d544ea86192339100604080a2874347540514315a07e028a0abc7812c420e1c1018156850310fc0bed2db014504e62ca92188147028c09c8b028147028c02b8b06827305f409c827902fa107c1d0844f13421b2c200828113de0c5409c80a320921216087809d24ca0294092444f85020e844f796b102f90c561d0817d0796248a09cc139089e05f41d091e907122a6a09cc31502720c2c4de831502fa082458083511f3a0c521d0c17d089e0e847a98b008903) (ReplayFast.packedGroup 6 0x92c0f38d6b1c96057c0994273864e56ca115cf811efe3e1c0b98e98835f212c42883530fb243040d7422380c2000c38286ff116d06d66ea8dd9145e35fa030c0610006010c111828908d611742319791050e06d4051822b003e0acc04d815f02b636fc13982410486091470f8791014e064429592a68567007c2d382b3011a09041228e1f014d08ae0da80a3050e5e4400182230512118c22e8061006215fc2bc822b0566091c120824510b65a840af80eb0bba028c260892500e618fa159c943115601cc2608098845706d405197910446118c001828900c2013c15d88ab098212fc59941b580060a24027822b036a0acc15dc08d12590ace0da822b00060a24027979100c200c444586610f121e5c4768bb305e906d60da82878006088c2318287048a308c14fcdd701863292143c0612b3906d6030822308ba5e44115846b00060a24027815b04e6091c12181b50c4d09ce6538b57111508aebc8822308c61174235804300c2169c939822b0782029c2758ca7078a067c013422b8446118c939804f0b820f74bc8804300c20824330973f20f646e4297801f0136061c0af88f9190a021404987cb053e319c96e4223af22010c467808f1dbe34f400180610062250c28a80c32b3a22ac0b1815f23e6481c47684050bee0a2411185c3263209346dc889e8447010c69e806111f507360188e51048e22ac36c88ec83271d5c3ad81f2826733f470e81cd1c25038e2bf85790b0e3a9a055c28900050186236803d8922000e001806107e21394171846d00860f0c52580ab007a197c46b403d80060184236803c81571844473852707f623f47cf40758866028a030c061116e000c3038075000604cc0718bbb177202ac6d1413380062d0c5a280ab1845038e063863117b22f5c055c15b234101d600186fb1e423f040638c7c80c3000c233803d1f2e000a029c4670dfa0f0a01ec7010079000e02980ab0082088c0c98133039608ac13980610146000c27e80752d82058c513815b09a6134412a83d8800708ac0558133039609cc0308f1500623c642fb8c571c4e09942258f1d000634fc30f863a80eb08ac75a83b9010e315c02684fd032e09cc05581330396057c071822b18ae01341398f15005e02ac09981cb00c201d40e3828681c7315c78a802f07923c643e887d30f8221340718a5a84e75e44055422b815604cc0e5805304e60b6423185a3077203041ad419381562ee48d88192844702ac5dd97992f2209ca099c1330156088c11597911e323a3c01884c928a23c52115d7990155088e01884c90156014c06083b905b2064ebcc8272826702ac02985a32d82112cbcc827317a502ae0298031186a08fc2d180ab04f6088c0608273105232cc12f8e670cc6095c70980512a921e2415987070b86189a055c23f015608ac68e8193026508ae0af825709f9064e71682d3076504ce018823f0156096478e866300a6168c78a83c91c5a180461a802d0326023403084450c3e229c44888930baa213452d83d50e5e112c1b9801d119e00fc68e82bb058e3c0409987f48157014c11f85a30156028c030808d1726432c0c6822b02be00fc0ae816509fa1e8c2788b3d04be543c3c1892e845738b468e82c705a61fd43ae8372815730d47478051006238b43008053047e168c78a808d080a02ac467803f26ca34748c5822b0d023dcc78c82e50c060ece1b98e2d058e1d743fa42e59c5a00b442887d905a601d41b9875d050d08ae01683d5161e21443ec907c8157014c11f808d1726432c269845909a21364790405381561744315815f05ca00c40b1815b1dfa0ecc8658b93186a08fc1be80c704be347471686cf1e3a095c3318e8f00a6128c0b98f1505a608ac1ee8e2306e61e0c39a462b9846031c6d145778aee3d42172c0a305ca174655f83b3af221742172c0310766086431580ab018e12a45a18b45186a0d6c6258c2304be31e412b825b0cc6310c63786232a2a22a43e388a128e20b946348c6503c2216c22e88b6876718ac0558f170766315c25f822b00e6036c5d8462b84f6130478b45d1af3222da26cc92d014e20a2264cc570432312a143c2871e0d11d6ac8962884e709ec13b82730d090f66027880713a6189a1adc031186a0864b608c4a84e709dc45b827306b631c423c80cf09ae143476380a328b613f460787bd0f7e1dc41e980ad0d890d6e45b827316862d1463e80010e0206740188c35043201046258d3d011a116412b825509fa04940af815b10b60644a8292d5004d09ce45b80c1009e0004380803104460864139835b1c4e0f621adc4d304ae002405142739996333c1dc8cb3081a5b040ffc4d3014500f67908c7d026a03047138cd4800b001411b8001236e0104139803d048e1d24ace85c302b630340b8c7970c4d00f6002823704e600c415f97910d9a31e475294511f65001624d8001000a07c4118823d0062000c01e8f191d1e3ad43108665102a33042529525278500f6000800503e208f401880030db631d40608dd9199e170c252803c800b07c413d8005008209ec76f82d908962f4a002c4fd0b860014bc8952e800b112c2318bd28007236478e86db1f8900064a887010e16000c11f800502be000425284591726432c487400192a21c2c0018701000a08fc01880011726111461a90cb0b46245485680a3121a10341118f148003))) (q (ReplayFast.packedGroup 6 0x51ac47e80a70a6a42820d8c1fb0bb208fc1e180bb0bd217842f68b1f05ae19b4337866b0362080400b84eb014e16b42d4945a8403056c0b18dbf013a0f3c2238e1100ca080457683cd29f6169ca1e420182b6058c33f8af50bd608042d38627180d08060ad81631b7e029ca1e8b9f17ea0fc466d860517d506c60fd823f0786027405d85ed0cda19bc335927103620f3c223806504022db45b58dd71ae22e941668cf084032bb41e6854b0d4106c600b84eb0296516c2d481b083f708fc336866f0bc2176434581d189d22e044aa40bb847e02ec34587011c4902ee11f84670cd6256c0e881b704da07ec05d84dd09b6152c3a1913683f7256c2f68f970cda19bc053809d11fa06c20e8c5ed047e3e5c33584eb079e523418d9308836b029c0d8c5350b1106be6fd8dfd0da236a20cbc5c3105106562068409088a1c1c55f4133aa06089409941738c4e0bfa099d503044239ba089cc4f043e2d347f640ab992a10247f8408f881e101c643821f189902263278ffc80df218424440618aae028a02ac255162100f66098cd9081a3382017c34b15750026796840d1e6900162a390b31261000e0018061001207740ec81130c2e438401e80090156044c30b800300c2077445b800500aa00c401781c50082066c05184e109be2354466806f089611cc331808f0112364406b8b85181d00f6004800300c2077445b81130c2e0b5401e844b09a2028c037808f011203acac8403d80c2002416a80ab0082007401e80f381d603ca037c061000600240ee81c500aa00c415f8005119a01bcaef41139c320022002c055005e000c004806103ba22dc0e280050315023e02a8031005e000c004806103ba07146388c7918ea31ec60b85ff03f61b343e7968f0c79022602a8031005e000c004806103ba07146388c79188631d463d8c65079217fc0fd86630d9a065438d403d8006018400481dd116e00bc0208edf119e023c98c80eb0b2e066c76388fd00aa00c40e281d902ce170c63e803d0cf6044c0c589da80ab000c030800903ba0222017c061000600240ee88b70df200bc30984671c6900be0018061001207741288253048e07140188be7005e31c46258c4318ea0f242ff81970cca021c02a862128b2202c855884d10e6080438c832722c606c4ad98c7b182e1f3c34095de805f00240178e1880a7023c54b403d82663e0a017c003048e002403081dd038a094c0188be72b3a01341288a3103b2176c30b82bf00a604cc017803c82673dfca288e9880a73b5ca288e8c805f021c017403d8012000c03081dd057e071440587d320da2334bce815f1a1100be0188665057e42ac4268201064e0cbc0178fb51ebe56cc165867a805f514452d8e972b6619a2004c0030012093401780030012091c379803d1286094c28a80c31156567402985c311f5014e44586c710d900f630388a2805f000c0048061116e1be47cb8061000600241238031128623b444f94511cae087476b40098006002401e8245005d00f60018241001100be030802f116e002401e80531f2e000c0298243011a013c099892d0c6a189a099c0530006018445b8243146200c4027819f0b76170c07589130b7a04cc4ed80730146134421987a30a5a161c0a787ad0f3d04ce03086810369014e030822300022e1a01ec02f0006310c63a8c0f28b2204443b8289186e018463c8003005e22dc63a8b451686002401e906f14ba31ec391907300a608bc01886630d9a229c1f68d9080a7119422c885b02cd00f60af8c22805f0024046819f0006079c0178c3718d20b1c16482af182e31ec632803f0c124e1c3e6815d11762e32017c0030012018414481e7005e392c6b5815f19fa057c01e82ea805f079c0e88245005e014c099808d1b9a2d9c5b291251b160abc01f8db7119e13bc3e68459247504ce0f3815f113a00f618f87230c12057c0b19296805f0a7c0af802f006219c430396790896248c0618cb3007a334a017c67f005e246c0618cb319a6113401ecccb02e632e2017c935196900260308003005e0024111803d18f23ecc0998605005a0f0c0f381d10896119c7c38ea51f7a014420481af07a904ce03080090113088c099403d8012088c0178061007a04cc5a28b430446000c1e181e708de31a471f866d04260b1c60b403d8012088c0178061000600f445b808903ce07441e1844b058e08aa044c00900c200f445b8607005e088c001824903a2092c0448061116e088c00183c3089605cc0278e3f0e7a2e745238d7e81132f645eb8ccd1a8a022401f88cf08de0574753424b814a030c14f815f1a8909266a1815f1ba900f60048467007900260178061000600c44a18965043a3b5c771824b0a2a01341248edb0012229c8c5893e849300c410e8248849700c410e824b113e5144476824983ce262c16487571dc100be72f80611cae00bc1248003186e0a1c45581d1113e0144a2f880b101e1f5c42681e713160acc2028e632efe000c0308e5702be33f42e18d7708961f3c3ab8e6085675e7467e815f2b390a1e01889790186212c6598353049651d444f424980c2395c01780310bfe387461b8003116e23b424d840d0c3e1b34bb68e13114e224484c88751446199c0db824b04922a1c355851512220d94851402f80c2395c61b8003044600bc099cf97116d00be01780531cb100be01780c31966) (q (ReplayFast.packedGroup 6 0x3dc18880f1014646343f3916920ea2104b628af3014a0456a679193074e1a8c54382751b7503c659c82f301d6104c4ed83a301e21f9c83a96c5014a02b45919545208503c607589db06a20c4408c8b2309960fdc07589db263e03c40368a87097a045208cc0eb13b60d4458a831101ee02b466b96c50a0e143c3fb8119105a0adc078864887470bcc07589db1672104c218831109960fdc1d683a30d4620f453c849688630bcc07589db16722c541888b2319ae143c9a6441386c22ce2179c6271666289459c82f313b6104c276858d0a6e51dc9fc8abb28262a1a209c2f313b62ccc4c28a87051a279c3b5848e85e71a141b08b3301ee0c4429f82f2881f03dc2d2848306c2164458b43ed9bc237140ef81c703c200021a4c20306910f6616c8c92879b1484ae243cb8cc2028a182c4d7014504de26880a2814304dc31380a1027f0c2c5438103061258ca050c9370c4e02841e6801f16660f2c09f84a513720efc03b80028143448c3138b33126e0c141ac834b22420284596430582060c7439f8abb0706219c18243cd926e2a1c07d91ad15750f2e58a8b330b1e22cc1e28887108e54b413c8aba878b0d2c3f943c19d0200c21dccd9f152a368a18cc319077234041608d4487730c6469d4219975200c478c82191db50ece13d91ba85b7078c290892705b6381424980a3076609dc10b87c517ad0ece2c0857f177e2f042039082872b2f545df436597da2f120f6c1ed0005002621880a306ca0e540048c5a872b101c2078c5886cb10c41b280a2865f10c40518003072a0cbc1d9840918ba088461e43b3a1863cba1cac4310146000c1ca83b3081e429c00443b3a16a000a1cac407081a2bd21b2cf3518ba1024797435b844235ba1a9cd73044236aa197ce7304423cd218bcd71044236a2175c9392836101c47992991c610b96230967085c736147f28c251b0251446f1421b800610e42188af501461034627821b1cd50b667fd840d1fdd044e089800285ab5e0c47d42bf88c606aa159d009193210347f9429f9dde3fd410f8fb8850f077445542518a4a501a125c003049609442048e6d04363ba2128cc510005092e61c8002811f07740ed8003011e460c0558409043e3ba2124c34d000508be11783510f7612ac25086d4845f0d443dd86eb096e1aba115cca70b52126c24985150b06030cb0580371285088e21888b4843b36c4a71420b8996028a095ca551f52395415e8f5c8077081c016401d801e1ee402b8289003a00ec0c88da31b8a09dc18884a513ae26ac4ee8fdd131900ee00787b9003a06446e2840b15e1007600787b90cba0a24bdf855504260ccc0a7801d1ed6087401d84a5040606940d381ab06ea5b240a8876f182a5afc52186b30416512201dc0032f22072413b803b1b463c1c6e7812b061653f4540421d8cba0a240d481f704ee368c7838e2d02520b1c68e401d8aaa53a42cd80ed239e4b54040874d01b60074620408181da443c1ca810f079e020403480d90275084e32e828902062e0c3a1924d0cb252b46f7803b01025b2425295088403150487784f283a345a42099267022906d64b3855882a3035c0c7876f20b24e2209ec15102b204f20c7c54720a904861e5831681e7154c05140bb8c86075c8ee871c817336cc70086df1c0d00b62f6866b005a084c11f866d03a252341e784eb0cde02e405d85e10bd225c434681b50b5a169c2d5895b0e5651ac7878393119100b60e885ed0bc217a411f868d12e21764016815d02ca03cc09084eb044616b48634121824200b40af81650bda17842f4823f03a21a340ae809d021e25c4336866f0cd63be41e684dd262d048611f866f0cda00b40af85a701d63662079c5e9017602e4016941902be17b42f0823f03a21a340ae809d12e219b4337866b04de33dc5d28d0509d603cc98c8c0a805b00b411f806582c614d2016c23f017602e4336866f040200b42d380a72d36247a016c20103a217b42f085e9047e1a344b880bb017219b4337866b0bb200b413793191e1e01940c885ad2746029c3138bf680cb056c2f58dbf013a08fc0c18949072604ec2d5818f014e1d8c16d8bf5178204845f8402d847e19bc336820102b636fc0e8809d021e17b42f085e90d1a25c405d80b90cd6176410e8183129204ec11183cf1df238440258065079a137413585eb15ea0e4c016904b031e2e7c3b1893b17e1088e00b84eb28b616a4863421d82b618940c885ad12ba29644bd420183a2027408785ed0bc217a411f868d12e219bc33581670b0215ec0a581491df208741e6820109ba189c39f8c0b1b5237f46ca8d71052e04843b08df8843b074404e80bb017219ac1118e11043a09aa111c0bb017219ac137821d84120e4a0e8c23f0cda19bc2f085d903a1084e01b81fba91a23f205dc0bb047e14d40fd4201813a3be47b741fb8bc217b42f480bb0bb20dd405c9011275102ee0a780bb1cd208fc2f485ed0bc219fc0b181b112e207ec2d385a90c4e0f3460341fb8bc217b411f866f0cda17641ba80b92dce029a0d8c23f0cda19bc2f085d909d22e042c440bb847e19b42f085d90b3a12942368415135e059c2748b81148d02e611f85e90bc217642f68b1f0cda19bc05d81fb0362167425284e9170202e40539218836319ac0d881b704d906c62f681fb047e0f0c04e866d0cde19ac0d8948d1c0a) (ReplayFast.packedGroup 6 0x2aac213826e89575c3444387e5229e1292251c06d05d91286182881a89270c442b44455826e206a21fc821026e171a078c43f01e10156485805480fb26ac03e80eb156d114623c800c868710040fa407d88aa26acaa689ab00fa0d0a20bc4a5154501f618e801f0aaa01b42ca8077080201f4b8684bf11fa221c3f2841708a20204252831d0206165458789f12e0a084c3c98e290019114603695e8882f1654b8688870fca21fc42b84bf082e57a418e801f0aaa020455844178a7a23841e9872d082e18e45c14343935611541a1815f08a111562d784550b29040607e8101079d124600684130285123e0c1847b1372129402c82ec890b0c6c1cc445580ae297a228c5552c090fce42f849707af1afc00643c9881a01d21d3c69300190bb63fe800281430fcc8f1885e80af015c3fe80a105ae2adc1d3974b05da27da1d3c3a7094a028455b818301fe015c5588aa3030a0efe200974e874f015cb9682d7156e0bb618588f7001a0ccc00740a1956e26ac05081191299015e17683a72e9626ac55b80a100ae2adc96b8abc8777129407043a785ae2adc1d3819107760d746e9830b072623dc1c043bb956e0e9c0c88de112fe028496b87af13f10e9e176859b156e0d5c4fb438180ae00321abc35d06ae015c006929f0ab623fa1abc2d707263eac6e98ba706163df2176c30b156e0bb4558853726ce27da176cab1156e14dc890838f06be003489a8abc85d30a2400641458d620e9c28488c28287109409fc85f085502a6142800c80e30adc215400b86ba09f418783a7107a41d4b6280a9014a20ac174884122d220fc42c8a8f2c8205140a185670ab6241490a813f06ae46f43c6853b00e2030c00584a505d9002e22a84510bfe0f240054357894a0bb425d845508a217fc1e480330f82212c7a083d685db0824552426f95562af436381d590be125a09fd5d715562af4551820b2469028629f830f001a130c13e94bb20320e3c422846910fa221c1aa835710b21f9455e80a1024227dc0a485a1155604fc551809f013644fc3f5413f8b1e584a050c00d061e14fc13e8845098611a41ab9019157a221c3f283550b5e044405081912c8e12946d08da9019a137405286c704e209bc6d781d5046a1b8a050c00d098609f42349019110e1f941aa8485019a0294b23943081331394002402f8532217c051400d801a0efc09f8a87014200bc55d91a90702007c05b8ef505360f3a006c099001a222a017c685005e276c1888099027e2a1c006862706960c6c7c5402f827e2a1c00680990c4e1a1405081832d5200bc6f0413f81321a140068b3301422ce468b8abb0232409c4ed411986be1cec185853f25ae41041769396813302841c880992412028204cc09915761a1405091e913b62a1c006880d166502660068b33014247a44ed81490d0a3b9c1018e0d041a274c81b825f150e113407c830f134a01fc1df8002801b003404c4025804a23a2006c0a1001a007c10488e9165a1a1459c88711575003600f80a1030e150c048868512260d5406f8115021e03a400683b0822b0c4413b8351000601b43c640a181421a12078c85f092502860788a2507762aec0508a8701f604644ed813f2359028608a8a2516660eec55d835915662c8c07886c72c3202842c189db1552126c25f817c877703c43c08115166628942478a872c0e1a8c1dd96191645123e078873f022a2ccc512835d15663e3a050c11501e202849af41cd839a0f021b6c80909110b7e1b6830c843f087c16f448d848618d2241c52727bd11ae0ad8c3288c30c948c4444d833e3d0a1a9c3531bb10c5e18b8dd6888f3044244441f8db61a0a034c14b00d1008e011841e85570aac7e84095812a08d2222cbfd0bf10bde12382f68873166c74544358ada15da071c57301c510ce2468002829b16740a64431955e2f5a217d65311d510b64f9822c857f010c15f400d80220032202c40509bd0fae20283ea814710d4051442b885a028a214c42f01450f8e1f180a2884f13140514425899a028a211c4230145108621280a287b70f6c05143df87be028a20ec41d0145106e20d80a28833106405144138cb6028a03fc07f01450f861f080a287bb0f7405143e587ca028a207c64b01450fee32a80a287f310a405143f78856028a1d6c42101450e8e21380a280f301e405143038a8a028a179c3fb01450ade1fc80a2853315440514055833a015208cca7d1449045610480f1944a0bcc07589db01e214ec08a8b3909da046403688b109a2198498f851d0a5e0fcc2b18a87212e06dc18d92dd2d920c0a08cc2f301d6276c078868516720d8408c8b23015a5b143fb91690d35046608a82f301d603c43428b3913b6046414c968682330d8407589db01462cac5918119014a5a8414cc6a32ec21f9c34d411981d6028c4ed80e50531045608a8a8705e603ac4ed80f11e8228949218b38822b0bcc07589db022a01cc051868501e2289434a840e822b1a1417980eb13b60c4434282f301d6276c07881191672289413b853b01ee0d8408e87e722d241d442091412d8a029408a8aba82332ce434282f301d6276c2b48a2481e31a145128b2d01e20bcc07588c481e30bcc2a184e501d6276c07b8597029e104c59c80f1003e0c4445f84fb0146218c8c68b230fce28d4263843f299e14bcaf140f185e62ce4075841313b6))))) (q (q (q (ReplayFast.packedGroup 6 0x128c03280190189019600f8065018e0f3c0ef80350eb604c20a1c51f0a5e10aa098c51901ae3702063c4a5013a128c03280c5021e302c0638413091204c428d885f0a9e02fc1f88cf51ae904c624480c311ae071c098826e818f12942518065006a04b4006900f098612bc36a8b0904fa217c3b184891b56235c36c8dac818b04b400b82f300f6302c03180c30826003426184af201e2e1458440c3814612240f88303254901961e5806481730a642154065813a019400b807b2356302a032c0652f7e129405c92a50606153a05cc065047a128c252812d0912100405c800d201e130c78686d50622270a05cc0652f7e0f3c275809d11fa08f41378231034e128c08784a5006a04b414c81430856153c10884490a5e149c15b83990f3602e44328b0b02c2024cac68ba481735a0c06b8df480cb5efc25184a5025a07dc03d83cf00ca35ac6b98d651ad21b7c1ce800d0422467405c8299028502e625283a30a9e560a032c09d2f7e07dc03d88fd079e019411a833d04dd019611f80650172059c6e280d7055e36da05cc06502ce0b0415a80d71b6900d609685cb018636cc14a80c7018a30c46578037094a00d470380b9065e003411a823d1d061c546ce8d7b04fe418c5da40359b66031c61881e303d6508c6bd966b1bee068c3028035100a213c12783d50826403a127c4b5097e1b52061c2e9025a093c2f28e0b0db2381c0f48c310186094c657424f8476172c5be8b7b1bc204b417c800d201e1304261834f029e0c5c2ce832b147211b4703824f0da6091c707432b8bca091c60c431787863af470542f985120a5618b8db284ff0384227424f9bee12240ed8d7b0e6e238a096ce01025a35c46eb82cf058237fc3ad8dca84734864313422386aa0cacacd800a827304e431341fd88da08fa0d7c029025a06bc0fe421f85e6230405141fd825a35c46eb82cf059a37fc3b98cf0835f3bc4252412d805204b40fe829503b607740d7846d132608e20fec237025906be6fc8c29044637c2096cda9062e08f46d48317005236546fd812d0392078c6c18df906b61eaa096c0291b2a19940968da9062e375c6058c2904ce09946f28d83065607f40288817043e1f1c6e5906d03c237e2096cda9062e375c6fe823d035e09bc0f081e30396372c8668d83073a14e2014c4091b520c5c11a8dfb046235c4127802911a22004411812d04be06bc13f424f881236a418b8235046204b40cf803b0406097c12b825b12b237f40d7826f1b063794311800d09561a9c12782d70f4d04b6204808d033e2dac6eb8b6d1b52302c18b8037046235c416782b5059a0b046ff8dbd19e2372c06b82f9004e04b427b88c08813091c6fe822d16d62db41db867105120f0c76a8b77012a408a1dbcdfb1da207746fc86cd05d109fe18b8203095609fa1adc6dd26750d4e296842a86670c6c199432f81721c5c006431786a60d6c1db8e37105219c4236808d062e097c2048417065e01ec03f847e8813217cb464317876e20a471b90d1011a067c18b94a706b60d4c605807b00fe009c44680c509d615d464e8ca5056a32821dbc35b06a60edc6b188130826036c6e38488876f066c1ad8353076e0104046840904be0974605807b0802009c13d800d0b3a246406d847101d256445fd4409835e01c4137435b8a260d4c9c88e371052023433883c30d3e104c308832f006e233a1a9c353098a102471b88290ce20f0c34f865306b510261a9851306a61314a228613008203842048217099510266c984070812365c0f18c1c898b375c18b8225042e37eca228d9486a70d4c6eb8317044a4e446fd435386a61314bc884c9044a132e48381e30005132693a8df303c6102461644c5a7220d4e71b88290ce211b420b835286b718441a9c353120e101c1ad44ab80160d2c6eb44a38b2e20842e3441f8cca107a196c32d001506be0d791f71b5e1b74704447f92b202fa20bc28f1c7d0dbe07e83ce84df20bc388800c83a314141a0800a837b24c46f6407d8e8642cc0de40718826003202bc40f00e1002e02b800b082d015e0058aa300ae132432e831b00fa0a646f7905880fb132402b847f00fa2adc255859480af132403e800d04f6015c55b9019110e1f940e8826f0c4e1bc428183ca84df01f40068057156e157c0058aa30b2a13242558789014a1fe413741d180fa003402b8ab72032221c3f2827b0a060a6202bc5950016015c55187fd03a2003403e854d04f658f441e93f315561664b1384c710be061c90291f113ed074649583550eee244c4fb400b8016297c0e8807d098a2adc251836f04ee1652251c4a303a113160e8844b08fe17bc1e187fd006107460e884c5156e12e4264831b05320f2c82c872d156e01f40889209036e591c0c881f52f7e01ec2a791f9156113260058a5e898b002c52f807d0b2a11fc006827d097612f20e8c4b500fa01cc2a08595098a00340e8856100ad13162ca84c504fa12d403e8595001612f452f44c58b2a12d403e80730a82074655b953b10fe13141e98ab10b36151c18881d0898b01f42ca8311149912f618d96470622547a02bc2091579002e2ca800b00fa015c18785970ac208243dc850d019e12844fc88631559002e00589f70b2a015c104800d00fa061c13e8abd2406162c9a4820b1555002e00580570b29002e006807d00161652137c9f7015a) (q (ReplayFast.packedGroup 6 0x3848d8808f11ce4a94006831704a6082c20c94410b4e08dc11e83030336170c2a7807d0ef2170c10485a7001a043c11b8231047a066c59a81b903ea1d6c3aa956d000a0574b9a90610c3a09fc6c48c9f1b5a5cac6be427f928e030465486db1955094e2d3810f046e08f4181819b04de480c2e2815f02b654f4339875b0c5e3d6c78682ef04a609fc13e87a486433f2436d8f20862f0124252925c85f312ec2618b1281870bcc03d81b9018504ae2d6812a811f1864024819b094a4a9407080ed0802023a162c32107820b1478642f7884a003217ac96100150b861c4800a85b319cc31685f485ab0e0c00542b58e1600320b2c375001504ae2d3819081ab3aec78b8f0306ea0cb201fc2b501aa14ac292819f0342057401f8165011a2e9459e88bb004e19e4144823100ce09c435e958d0f4e04aa15ac2b5012e4c4c65f84a4856b03540cf82b5262632fc14486bf04e2019c1e742b58a5e4f420e8c699094a1a5a0d0c2b502be24f40d081d0856b067c49e42958e9e0a52156c413084a00ba153c3cb00e90a7e2608428839f073c00542958eaa115a145c01f09ca1cfc0024287895e08ba141c4cf054d09fe18f82371a3109e6092819084a7007c06c88bb2121092e9578074845701b424442298d9e00c2113c203047d086e1c3800a83f309e400541f3870e10ba0ecc6c3238a1ae20e7c3851de9064e101800a82b3171c09684c11041044e4d384dd0532217c3fd408fa5aa0dbc95440078326056c0af8007003e044c047870307863ae4313809f08da2cbc39f8e691a060bb40f481e520d21dbc0c8851f05320e44bb1801712f5023e0038159011e19741e5828709820032047c159000e073c0ed9791011e12220e7c1590226064c00382e90d9607343138e690ff905660898193000e1c2c3a4800d0c4e39a417687fd03b607a401888ed194e1b3417a879700a6029a089c19302c6056c0af80070b8617043dc800d0b4e044c3ab978302b222ac47681cd098212bc369822f05ea217c12980f10455056675c89e31a05044e3dc800d02b2169c00f97d51ed6044c0f481dd0796195c17684c106ea2dfc45596e72341044e3dc800d02b21dbc296889d03b60104bc885cf0146023e0478113053d05660f281e703b21d6c00181592faa0fc445584c1095e028c0d1c85f045d064e003818b256a064c1448f9705a9064e0c5859316de062c95a80071f2e23ea00ac0372ec60054467408f83ba076c04784888317058c0ad815f000e007c0c5827f11f6127c09e94f50c1e2c2c336866f0515062e00381930316001c3268741034623ec2338ecd08da056437681cf25221c220d1c09f1b9e2dba0c9c2290cae23ec233846d137e07940ac418b82c6056c0af8007031615fc2bc8e1911f63a9c1bc8a068317027c0b1815b02be001c0c581910b5a38641cd907f11f5062e2aa818b03b61c2445788fa8317252495441598436092c2444131856e028a037c0430b3d001e098800702be09040ac81931a62062c037813100060c6c1048243033e244c184829306a2178c2fc891d0e3905660988003000e057c0ac806f0262000c0c581e7000e0a24120827516ee4ad417081a3044e2d520c5c13100de001c046815f048609040f982ed02b6083c0c5819f10a6153432b89d5068a1db20c5c193113904c613a81f9048e0a2400681e9026201b40b1806f085a115426080d10fbe20740c581e5000e057c25887fc8317550c0c54131848e0914037842d2d4207940f48007051200340af85c30b820c6426084af02620734117c3510d0d04c62368353050501be046815f04860914144819f00de10b401b81e902b604940c88123080201dc049802709d604c431382bb091904c6144800d0982091c17b909d132210145fc9003118e0254800406f800e02340af8243048a0a24123806f119e010c11781910b5a57d41288a270a3e14bc4e98627052a04c442d8262852b003403a84c1134e0f62117c007048208bc19281f2845f01bc001815f02c644a414483c3000e091412381e7255e2764098813b09320aec26e8ba1045e4002098c1e7051201bc1e18003000e090c1228247197e025c4e984970c4e04c45a982270e960e5c729406f811a057c12182450482067c03781e7013e04940c892af2a02009c07e90ce80df090400381f3011a090c122819f013e04941928190800f02340af8243048a09041448247033e46dc0ed81dd03b20104467812502b6001c2bc858310b601bc0c892af2a0a54048cc406f848607640468041236e091c144824502be076c0ee800702c6233c03785c304ff3864114c61716dd01be2c18f50800f0234020815b033e04944678003001a264409d845908ba32fc244806f0982001c1b6844700e60e5c11480eb0d7602b42e6422993a6189c16c413b82c6056c6df80a70a56169c09d819083470b84123813100060a2412082450486057c0f981a3045230fc1668c1a845308a473782cd1aa508a600681f904fe08a473e881f145e451c74290ff0b86189c4e9834e84ff003416782cd1ab61d6c41841a3988e3ab470a8eab1d6232ec685861f0bfa1034026918b0c8104c600186b50261058619382ec8263079c0988e4f29ba0ad4166815f02c618248228d268263079c16094dd055a0b0c0af81630c12411467c40c78806190a062c9b30e1e0032032c09d094a) (ReplayFast.packedGroup 6 0x1f543cc958c821b00b4252807d00de019484581910eb622f2061c15f02b604ac84587212e4501ae0358261005a0014021804704aa07f407081d5018613940ce803b036e06ec0dc85f5021e239c47e89310902422c3908b0b19ee1622035c02d008e01f4035806f82be0192035c02d008e1294002806b0076422c0dd8b0b06d101ae0ce802d008e001401d835500d606ec2fa819d021e05240d084a50086422c3f58723062501ae0dd8355033a00b40238005007617d403581b703721e9c101834111f20a84037406b92164172023c6110c1609ba016c047084600fc182800d005a01ac2e1810d2c8e1de2086d647000a00b40868047084610840f8410d849a05e2069c7ff151a1112035c06b005a011c01f8305001a082c09b85a708460eb400285970b92591c01d89b3047e1f540ad820304122a44830406b808e00fc2758525005a0c140068423083210840029647031a26cc11f83cf04be0964035402d808e00fc09b85970c220c142d383ad000a0fc411a823b01a6503c016902c81b313941f840d387e2056ca1e40c1821a0aa204cc1012ea1023e0eb830d0afa1c7202ac7fb022500fe0608005008e1084211808f01320014060808f040a081c0cf80470846106421083ad2bfe56240f8825904aa00fc02a861507ca009c09280d321c6040406c939f1a61034e0478047084200140608423040e07c401f80550c220964062875503ed01560cf8054807f023c02384210846001406081f104b200fc06982bf0c22189c06240d38086023c00280c1008e108421181f104aa09640fb803f040608140cf82e5024a0ccc06240c1845a023a01fc08f045a011c2108423000a07c402383db007e13742d48005075a1084211808f040e0f841f180d309ca067c20c825704aa126421b85710b0603040c889412b1d00fe02383db07c60f840478423083210841d68005084a034c144803f0133095c0f8403f807e0a2411a80c5040a081c0cf80990bea04c44ea86368263166c04b84e5040a067c12a81c3024a153c4988191174e04ea04cc289033e56240de403f8512026401f825503e102662bc8205040e067c12b813106f21c9404c41318bea1d0431b403f8af20a242728203040a081c0cf812504e200fc2fa81c30c66153c089c101032100fe2bc83790e4a1ca401f88e481a7091c8e440c387e208fa047d647011d0306a748cb70c6614cc38f85f4815f37b42fa408f800a08fc308803b08c640b400781d0810f40c47bd4047800a023c0578053008e01f43488226808f02bc02384630ca2023c00280870086043c03e85db0bbe1a4411f80c10d5a442a060c0430d7e0304a74859b032210440b340c18b0a052c77c40af8512023e02384a5134d011e023861100f9011e02380878c2a01f602183ba808f011c029c4a500860faa023c4a5003e150c844804701c2176c029828507d247cc07484e50b4e00140af83cf07fe3704141815080a7165c2d3800508c608fc02180e107d6176430a84e50a8642240af815d281e014c06787b52e4642746e0405388c6010c1f5854301c21854844815f281e057427286b50b2e003403e800508c6010c1f5854301c21854844815f02ba1ad42d3800d0bb608fc10195cf1a0a014c3bc4067881e04c2025cc150e62179a024c131161500ae456800c800b023c02486192362066c47384a5254a0384181823d046208dc08780050d96104c01584a10e2e0314a208419009606440ad897d0ff5012e062958f04ca012c6ce8e0b1c0e107c6c3404b9e963d147628e951e4e19942ae402b8c32012425280e1000a043c11b8231254a0c0c473808f2362066c02587b90056106437a80672b46153a033c19b00cd012e30c8049094a03840028413021e08dc025850d060a033c06180be8097186402484a501c20014209810f046e08f4952830311ce023c8d8819b0056510420c804b00cf06440af87fb0e9e54f2025c6cb0a9e018c0fa875500c6012c8598b3b00ce2f1c5e5899b1735019e5ba8b5b2bca2dc2015c413021e08dc11e8303033600ac2a782f300f6028a015c41304de066c095819102be056c4ae953d0ce618bc7ad4005821e08dc11e84a5254a186402480e10606239c04791b103360c5c002802b0c4e16ac39f8067051642cca9e843911fa06443fd81130c5e09ba033c0050056189c39f85ab062e043c11b823d094a4a9430c804901c20c0c04791b10336019c137821f0f3609e42a74067800a00ac313873f0b560c5c006810f046e08f425292a50c320124070830311ce023c8d8819b2882106408985330322153c03381f50eb655b40ae807dae4e1de2015c005062e003411b823d094a26cc02893c30055014617c8b048057001418b800d047a1294015805100fa0be4a20900080a31b6c36e8ffb19c25104026c0c1192d00ae002800d046e08c411e84a5011e3d2c7628cc705f2021c79e94852882137440c8c6308e61f6ca00804d015e05a40c84005862e003411b8231047a186402484a501c24a94473808f2362066c2d3820904a6510420c820b000a43f44d98a1f02be056c44d82d92a7a19cc7bc89752b1a06ec833861d23d60c9c0a0819904ce09fc1958e9318be3afc6628d211e0a20549c280870056034c2e980510f910cae6638e952e563b1213fc07d0db63abc77b972b19c101f667180c11931001630c8049094a))) (q (ReplayFast.packedGroup 6 0x1b2c75c42ed8d961d2a172c00b078e0032171c6cb28790b66b81800a857f4a8400542b18cea0032154c85500150a96847800a85471b2c71f42a18d96431a14ec6cb10250a6e3a8800c852b44d4006428b8d9628e2144c97100190a1686b800a85075bc4005427f8d965cf213cd2cd001509c64e5800c84cf00344a2800a84cb002c46f800c84c7002cb07800c84b7490400642579b76002a12ad5190019094e3659592849b1b2c22d42418d9655da11dc6cb2afd08b619395b4844f1b2c8304107820e002a10cc3270e4d083e81c800c841b46a40054207a2a2002a102c32721a1080e19387cc83ff23e400541fd8f06002a0fbc2a1001507d6107800a83e31e0400541d58d1200320e3c7af00190716383800c83731c04006419f8dea00320cec6e900190666373800c832f1af400641958d6600320c7c65d001905e636586c882e71c4c006416b8dfe00320aec6fb001905561a3800a829f053c0054145853a002a09dc337001504de19382a282670c9c15240fd8536002a049c6cb0c4d01de1bf800a80370e140054019864e0e4a00bc5ab29c9004600c80112ec5004e00b8467002601dc1be815f0036027c3fe8dcf147a077c221803080ef005c04f809b0026119c03b8d2f06f901de23380170ffa567200dc2ed002f027c0098467029e006c00b81e300ee169c23c8137098e03acbb181c903be024c0b580fd070e1e0498096e7273103f6006802501d6169c09980fc8127016423280130a46024c3ce948d067609c207ec27b2ec605ac07e807c8267003413d85bd0b7e36ca07ed105179a09740698bbc80ef053c03b809308b211946df801b1f42005a049c523012501de00d809f0136004c233818d0f0204cc0ae837b03fe1bd4a4691992ec603f481380e700ed04ce3c085790afe006c00b81e3029e027c04d801308ce0634232909d067604cc0ff8427001a189c13d80c51e56097c12c879d02260c1c06941338026119c04d809f0036005c3c0909d031a04ec19d8781213a078c0e481df05fa04cc13886f5001d04ee560805900d25d8a099c00d0c4e101413d80c509163cac08980d2802f006c0a7809f0026119c0c6845908ca10545c990cb273248ec3c0813b05fe0ea414a815f02aa005c0c788c08037053c23384630026000c00d8c351726432c09993990f0204ec0a28479001a09ec0cb82b0828b0bfc0ca81728277004c0ff813702e5006e0a7809f0136004c233818d08b2006c2d68113070a06846f58d7506265e64275885b02f1006e0a7809f0026119c0c6845908ca118c00d815f2f3205e4107895f0bae051409d909d03320644a8292d52331066623c84c70b861b24062413b88b2119c2328463002636fc0cc845902be4e6409d8325025505160a78781028a36fc0ccc521072a06741e4836482f3000c2338463002610cc10c8e690332232c0bc840d026e057200dd79903aa004c233818d08ca006c0e3819e8037053c0b38003013e257c00d85db036e06e480889b92c5207120eac463002611e409b81d5001907161a887ee833f119404d801308ce063423181c5001a075409b819e83ab09ec53a41c58006119c2318013089607fc53a82251b09067e0a7816719d6391c313922908c211d2009c289033e46dc0e281db03ba118c00382ed029e004c72387490c4e1e049cc40138b4e0a24003846708ca118c0cf81dd03b607148db819b001a126c225814f004a4e640b387810f0a33ac6c28d8d0026091c12180d31571067e233819f037b001c6e1419f837a090c1238289033e082415d8940833f075423381bd0e92090c0cf82890c4e04dc2e189130b7a07c4144862701d6027c2b7807d05d907c63a187a7171d075623381bd033e083c23181d513aa1d3c1fa41d5841e06f4144824704861d2423389d3033e189c07585c30b7a07543c1892f213a15fc231809f122604dc10682410936112c03e830701a60b8a0eac14f0ade4e620e1c3270ff906f623381bb800e45320cecb47167d0666231827b042e08940068eeb02f307fc206837b0e0e08620aec62706f505564dc9762828b16ac3c080a6812714a49cc4077831a01dc0498027066e0a6c0698bae82833ccc631840d1e8904c67d18a208247002c06180c706962aa40eb4113870a0554a1887ea821b1d9c3b18a44819f416c7a240c3864e5cb42f140af8532015a03ec8c12ec501be3bd814480d7283c4e04047ac8e011a024d0d3009d00ae38a802a808f00b4035804904d6011c11a826e808f001401d802d008e012488e84a524d201f4016840f00de02ba04bc00504c50126035802d008e001401d80490b5a0e441c2810f012e1394ba5859b094a010c03e8303019e4e8413687f103aa030cae787d4819f05dc05b810c8093012404bc02d008e010c25281aa809301ac0168047000a00ec087859b0092025c252807d28460c0c13790f5046a09b4a4680bf019e0644086c01f0a9d025e024806b005a011c002803b094a01f4a11841d04de08d4032826d0246007ca358f5a8093166c272806b005a011c002803b094a01f4181806f21160124032815b021a09bc0c6823f0836040404c825b092e540404b8a6f2096200a086c59b005a007c04c90f5174e50e2024c4a5005a011c03e806f21160c0c2728005007604340328191025622f4089823f0d2e1bec024831e82271294101825b03aa) (q (ReplayFast.packedGroup 6 0x36ac6d3840700f1009e01080db08a2018c0098033004e01a4004808b030611ec00f80591371022e019802108a2009c034801301b6018c004806d1e2e04b406887e31102022c1a6834f241a190a045c177013e026c005406984ee0d9c0eb839100360e2c1f185f90e3a190c05891c4806700842288013025a064401982770bc6075c13883aa806700842288013025a064406d806300123c5c094812f0053347c1618f0a804f004c01080db0136167403185ad029247a40d0809f004e00245e08f351e5a347c419803300521134092819b127100a62fd844b00b25d8cbb383d4804f036c009809f23d2026c228806304ee0d9c32181d7056204949068687014a221c3f297550456032a010c063002609ec034818d04de00842608abf043a0104046825f06da09740058f23004e034c45d8278804f09ec01084c1002601a455f8041043a0234031826f06da097c014815f1a3e0ecc66182591d225164405884d029e2f0c5e0844b1cea373c4ca88a50f9e3cb2010c01300d200840139791157d009e009806300d209bc013825f01e20a1c1e0402780d213e4010c01300c601a41e0827b0042087425781a301690086034801304f6018c0048037004209bc0c683c1011a097c1b6825d01e20e4c045802703ee035c11784af157e2d040ef82c48117004c044c0630012017c05a406984f6018c009846d001201a402f80b9002609ec031846d01120e8c14e84c107ce23ca034c01304f6018c2368009006e0224046829d0676009c275808b09825d8ca52809500d1022e2368063002602e423680630026050c2758089040a053c338846f0626149c42f8095066e03740bc815f047200aa044c01304f6018c2368009006e11bc19d8313011238941758b81042a24e4a0d894b016a0bcc42f81230f2e022c0d9907e816b018c00980b88113004c13d806308da002401b845f08de0cec1bf8383086a0b6c0fd883280c71294044806303c2079c3b182fe8113018c044816b03c202d2044c4a50112018c0fa80d50126079c0f08e2481ab018c009810c8113018c3b180890c0e03541a084a481ab022430392b30efe0742044c60700c606641d3816b02ba075405a81df0006048409c838680c7129403181e902c20222031c06302ca0224252859d002609ec06a829108a9035613d80131e423cf4261834e80c705940ca84a5067607d4031809b01aa085404f81e30396387a06ac1650362065430384a501c6035415184410b3a004c053815881ab06540b2859d03621294145814b03ea181c071831305f20cec1a0827b0112004c04983ed029a03541c69794829b05cc0b2406382ca06c40ca84a503ea0cec0a680628363169c2d58092829b004c28b8521235e10c4702829e80c706540b28607094a038c0fa833b068219fc2ce80890c72004c145814d02960524031920507fe4662031c0bf00b2018c135824906aa178c34384af2d8e1b920cac4a502ca0224009809b032a0db40e18228832b059413d8013043a05ce26083ca82cb0224009859d05d204e40ae84a501b611c4220979904d104e61748013027205cc0ca84a506d20dea09cc2e900260f9405a83a7013608cc0f181ed00e10226044818e816b0a3c1d34089894a022426084af002609ec09c81f5011a05940d8800304523c1c0f183f90c52097433b8e2d016a0d1416483728363004c0d8825f03bb03c411741b180260a041174165827213042578013048e07a4140822f000504e609c81652f3208fa0b2c1dd037904e626084af0986004c23782fb050204e4003843f164104e6303833b062607fc151845f08de11b42608013029e027c0b28375036236fc21a833503c6148421440898026129413d808917862f0409c8939043a066c30682f906260eea09cc4a5027207d6303839a8273129400980892f322afa044c01303ba022409c894e8113004c0ee81f5048e0a8c0448007076d04e60ee80131156181c00382fb01c604e410d92ee880b2084215401380261292201c3cb064f0bcc03a41238d9644aa089c3270245002e089800a82e31b2c0b843f58d964f0a0e8c6cb03a1031e19380c686af0c9c1ab43e98d96269a1dac6cb07d10b6e36582da801b0ed400642ad855a00321f8c6cb09b90fb6365894084731b2c11c41398d9604e20f9c1f300150d261a4800a87cb20d400643e3864e123a1edc3ed0019084e109800c803b007400643c790ce002a1a7c327069d038e36580e285771b2c15d43c3a05e002a012c02500150eee527800a8003000400642df864e0b7a134c32704d1036e06d800c826b04d400643af8016102c006433f867e00321d6c32709c506a600581a90019003e007800c866b0cd400541578016055c006433980160ce40064345868a002a147c28f00190e8e3658b76873b45cc005439b8d9645f21ccc6cb0e8d0e5e1938a26872b1b2c2414393a152002a1c4c3270f0d0e1e82f800a84670c9c1194385a21a00321c1c6cb10710dfe3658ed486fb2f8c00543799d36002a1bad26d00150dbe7ac800c86db0c9c7894369864e3aca1b2ca4300190d6e36583c286a70ebc0054347a6da002a1a0c6cb11450cf63658b2486771b2c4784337ac52002a199c3270f650cbe5c6800a865b474c005432b864e478218fcef500150c5e706800a86271b2c7664307864e1ec2182d10700150bf61938a2c85f3) (ReplayFast.packedGroup 6 0x45378163021e02a40408789029216b404f80af016a0a24059836f213a226a05ac0130bd21ca4b9140b3815200740a485ad05120dbc11f86732275027e009829901021e2400e81490b5a001420e91310a6616241b2909d047d019e009801f001a063c0348095003a026404b8065079e13ac0008a6f02c6043c054829901021e240a485ad055a02240338489000a44c42c4909d0e520a2411f40898026022424d800102be063c0348095003a026404b802d299616dc43d9117003e0204904808b238a2672032c29900f60bcc201803f01450006032818f00d2025400e8f9b029205ec04c8097003e003c0458261018e0002032c18f00d2025400e8f9b014a026404b80a9011201b4032849b05ba027a04cc183077d025e04486430026026403682771112271a04ac01f003a041408480ff079e026401b8ac10a5e14c400f801d021204141e7809705322574046809502ea0cfc6b18737056a050a04cc0330c85025e14c97911f4201d204ac01f12ba02340848105079e042c29881490342054c152800705fa05847328fa1075101a600e801f00d2060c23d80ff064a5d3c04a912680d3004c00f8099011212fc00e800d0c86025c2cd93e1016a1ccc07094cb02be03a4174812d00d2194408780b2816b0034bea941f02be0cfc01f81ae813315542a38643012f004c044853d097e461c2d9887d10b2020400e89d1138e4b1c1e988e1030a482480d82cb133a1594880409581ce2b02040c081003a0a544ee408b8672069c0d44089810200344eb4081864a007400f855508f6309c874402f80262c6200ec08b010200bc05a8325003900be0098555070200bc05a801f01860d440a78a13145222cc43d9117013606a44f48005222a473c3ba8a1d031e0c940d281a70692061452b81510802092a017c0b5005e0d2c1a88089017e473a044c0b5005e0e0404480d31566025c009835101322cc458c8b27030a025204cc013268e2e8a04bc01307022a045448a7715f2061453d8401055902261a8834b003e026a017c013070202d4017808916622c6429b96f515120354322872d07a6223c3f44089816a3ce4184801d016900be00991cf2292166c2aa802f27c203841e88381016a007c0448b19116621ec43e907510b2025c80d8a890ace409204bd149029e040c18e832e8113007c79c83a5061209dc2008098805f02d41ac8ab3019e473c2cd80ed06ae00bc528883720d60a4c04b402f80260e045938b19151200bc044858f0a7a31b2067c013016a0e048c38aff078a0c2418582131511020604580810e5a033c06ac18f1705033e05a80cd001a0e0459b8a830e764c3c07d830b037e0ae486e40cd801a2882040c08b01020c7410940818702003405a8a21166e0e0400683771506155400f91ff064603340a7827701da0c9496a8080819b004c006830b23260c8c5898b2905e221a413a818f064a28ec0d68342816b003405a81d6817f00140d440b9800a0c62017c55505ee00ba05ac5e3016a0e042fc40b5815a43b405884b9051a0b6438e40b18026191a056c0130b1e191a045c08b0c85026e03b819306a607f41c2408b801a022c4eb40958112009a045c00d0116027c44387e510f6026c1c08191131a025413b935d0199027e0098d2c812b0ba483a8095139e02b4b34965f06aa12144cf4095aec21a8c04a409b801a0644045812d07020bdca16887b05d20f5c034809b131901a613b8db3002a07140dc806910521864bc2409b93ba02564dd828d09fe0294172899c8117004c25c89c681130f5c0234085a38a0d1a017c10310be16a40388027005e1d0c18e905911ca248203cc077063d010e009804307d6038430a9164802b004c00a40698006237453a4045836e063c18d8659008a33ac5a84063a58e0394321403386a2000a013c299092100860cb81570e8a0a0a009c4a500420ba4013800700260be419d803300f601fc0ed81e52332246407480d71a06115a009c0210066076c01382e900c6004c00383a100d222ac1238477057612340494069804e008400383a1002600cc0ed82e900c6073403d807f095e130c1a7806911f607cc04940698042009c009824503b900ce013802105d2018c009848907ba00cc03480790486091c1cd808d000e02141d083ed08ee0aac46386d3201101e601980270026018c244802108da06f2034c0270026018c24483df07ba0fbc03340338026009c03197910911009e010801305d21304003812c804300842288027006609dc0eb84ad097e01e434340338042036c0318013004e1144034803301162c8425481d713ae0024036809b013e02240528059019202fc3f09169012a0c5434d8b28812b057c4ac8d628113027c01080db00c6004c013845100d200cc0458b210952050c0eb800900da022404a815f06a2368a04ac45112de23f40eb89d70b3a059c18a8191165206041aa849c8113009c010845100d200cc0458b210952004c06d80888117004c01080db00c600242ce820f013e01e40679763033a4c0a03cc013004201e2034c0130042009c25f806900f30f5c1404069804e12fc25680330026008406d8063001201b434389cd062254b43e18841163645a48e583148067004c01080db00c60024200802101b6009c0098063003e00cc0ad859d08a223cc25f84a9069e099c5904033803e004c03180091372)))) (q (q (ReplayFast.packedGroup 6 0xc6c6924021802629da007c01314250036009800d14ee4824509400d80260004005812d022209f40b4819104122c6453b831b06c20e7c18880771f19002e0008013093612ec25784c10986002c13d800f00422c4c5868b1901d6128c410885f138e061c50983cb0019003e0008013098612ec1048b128017000400984bb0986002c0758b1280170004009800f0016009c104800e804f139c2d08190801f000400984c30976003c58940218026000425d8646801f004c00084bb0c8e000400984bb1632000400980eb0976003c4e3401d80261d0c18d801d20b1003e00080130016061c25d800f142500763b9801d05de17c2007c001002609f424d84c1104212bc25d83cb001e00843a1831b0ede1dcc202885f16190086009921514ed003e00f800109820f2c24d882104fa4854075800b030e169c25784bb013a056c013800f0bc2008400980010982126c21581ab1ef2011a013c0130796208490a836101d6061c5d68b0f0042028c036849c8043004c297885f05e629bc539806b012d003e009800d0a5e148442f82b705e629bc3ea87290be90036051806d0925002e00084c10936128c00084bb0986000e0098b128003000400580030e5a003c010800d21e60c32010c013001e191a006c59b0002044400680210322002c007858f004e0e041b385e30bf243b40a7816705d2011404d40278042003c0008111001a0e043f7402180260004005853f00061cb40078111001a02b42da887d10b2482487986470f4a0c3438e84b90176166c720806d00e6037c15694c7209e1a1a00ec0132511002e007800d03ad000e007800d03ae004c010800b003a000c0008073001a003c1278af5007e507a010c013004e002c00e802100060004039800d001e093c29f80ad0b6a21fc8b4885700660c2444e80df022e144405490e68067004c0008073001a003c12785b1149a03e436b83d30d51009e009801d0042000c002800100e614fc00780ad0b6a21fc8b48111004d002e009801d0042000c00080730a7e003c05685b510fe45a4088800b000a009e91686d700c6507c354400b8026002c0108001003a01cc006800f049e14fc05685b510fe45a491688d30f8621ac52686a901be0f44280400b8026003400e865107ae0074000811100060274bb180270066078c0054033802600740008033000601cc006800f049e14fc05685b510fe45a442b804b0c7207ac28892e51139012e000853f001e02b42da88870fca032c05280a9018a08d413640278026003400e86510b52000c01f8001022202a40198011033e07140dc80372ec6017c02c942b001607bc30d89d50eca009a005c01d000602a40ef82310879000e0008111002a0ba4009800100e60034007824f0a7e02b42da88870fca012c00186b718c6316c052800b0ca1000e009800d001e093c00080730096000c1128221042e30ec0658651014a002c09a8c99288a3152005c001022204ac0068191033e06e41e68433186a02341cb80410015012e001812d1862307c0dc8225185900ce000811100ba07240e9976300722272010d2090042004c000801d00e60034007824f0a7e02b42da88870fca489c12a401d803a1cfc0e3829900e21da200ec0010a7e003c05685b510f600cc0258013001e003410884b9003a1bbc36b80bd23261b82025c033009600040078111001a023a025c033000214fc00780ad0b6a21fc8b483032112037c4c7871c80674824010c00f0bf2000429f80ad0b6a21ec83a85e32192099200ec2f707e5003e0328069000204440068311001e064400e80c3010100760068065001e288400e801f0002008404d8a29023227a2007c069003a0004188801f001e0d2c045400f803e003c045401d80020c44174811106a200cca96827700da210c78387e303be07ac0e98e2d1e323a3c00a94530191003e0008111010204ac00681910b36482400780050039003e007818f0a8e007c174810f00760224a3e832b0e66012a044c18f0a8e0ba4272875b0eaa1a74460958881030f6c6f08dc50eb60c6cbea87a91b8101960008a7d000204440068169032201a42cd814f02ce007c06f80e901120e040c78081166e2a0c06987b7022a01941e7408980260004088800d02d2064403483110b36053c0b380df01ee24cc494836107022c62034c01300020444044853f230e16d443d9075070201a404a809916620b7c50e84ff2ec20294351826281330264009809507020004044853f230e16d443d9075013e4504514409f90e2000204cc0010222003404a819100d20c6c1d7409781fa0f3a04ad20900d3004c1c08001011214fc8c385b5110e211c43f885710f6445c034891715022a2404a831121b654b40454095802629dc25c8a8900020444006819101a627a409692512a6a29ec2878a6d05ed02260068069150602060008111001a0c6c904819102620eba034c0010222003416b830f00d225bc594853b07022cdc1af916b01ca450c08a808b019901a600980010a7e461c2da887f22d20e049c181192b61019e2908b4917de0f245ff402780260034bb1865100fa01641e640238b3600760af94c68003022400f800d031e01a404a801d0132025c03283cf09d600040af80a9053216b4033802710be0014299825b0536008c09e40678026019c00f800d031e01a404a801d0132025c03283cf09d6) (q (ReplayFast.packedGroup 6 0xc02a802b003a150402f81870612003c18d81df0bc61c7448e8899228500762a680550056165c0c385a70f12007408583cb00fe01ec026803300ae10ac09f852d2c8e04a447e80dd0c1e509418d85e30d0e034c06540338186042c0198123008d015e29080d908550076015806b003a000c02f8097000e54a200ec00300aa01ec1b3807f11fa00ac02f80670b8601ac5f983cb0a9a165c2d387892c8e00741378057027e02ba035c3cb005601541b380670b8615342cb85a70f1203b403f807b2c8e23f4137801d00ae10ac09f8521015d00760158055030e178cb2383670a9a165c2d38005003a08fc38e91ff0325019e01581870bc6000c02a92b5041601b402f8687012627ac3ee92fa80ab000c015805500e6017ca91854d0056015403985970b8a01ac016806680d7042c0768c9880cf000c64483d300460c32032c0751c56003c927404d841600ac2e18821009a061c3c486870196034c1e586f080ab01541e5889480ab000c1b38789005601340c38687019603fc07e835501a6053c03c8317028a4294497831b23b1013601581870bc500d63a0864d07f900ae0158035004a00ac3c4927102220eb201ac0030f1200fc015805f03ae14fca01804d10f600d438e9117010a04e2026d271005700ac00187890bc60d9c34380fd01fe032c02680d28057178c3c480f70056015401f803509360a64032806d07ee000c01f811103ae1fbc2c785b10e8644ca032c03f006a019402dc3cb00c100ae015805a80cb042c0768e0a80b7000c02cc069029604b2015c00301ee16a42cb921900e6016402d80df22ee1f9c3f6934523261f8c0a78b4b04ea025c094810f005a01942728543281e00ac49880e70e9e1d5c4608c2b011230b2032c097009a1aa202dc0730b2e15040b3836b029d016600180730b2e03dc08884ed0b220f4ca6c820101f2037c5b48df702ce16f40a7803709aa01f202ac20b0945000e00180b0809b0bbc13c4045806e01f2015d3fb1206052c18140139fbe0ca47ba400f8ebe1d6c3a9800f169e004c08581ba8027591c007c00f02161d6c3ae860f013600ac0168013007b183c040866f0cda220c5d2870c802704545e8400f8eba1d6c02c82ff001e00b4009400f8eba1d6c0078013a56a004a007c75f0eb61d743a98059047e0314335800f011a00f4022805d041204e2022c09d003e1d4c3af875b0eba011411f808d018a16a424390471182049cbb1820b00aa382c6d980891c0d01165e78bff0112301201ec01f0bae21bc44194cb02be24c487e805b208e04e2007c0c504be011403380c52b1e056c0b1803d00ea003c42f8209023100f60a082b3007a02240264059af0600143ad875d03be0164022806b0ebe5324b64806502a6007c03881410112020a038c75d0ebe01d429782f314dd01ae87e978300c101963ad875d03be016400f875f1e964024032900100d6532415996c900ea010429782f32f06046a035d791005901660ef875b0eba02646758059008b0024022848900ca01ac055405980b201860a5800e80b3057c87e404b80960014a5a81a703be078c5b9404b8082042c09e808d06f501161ec84888067184405f809b02f900be39f832c804f3c2c8ab8f16801f04e4016885f00c1003642f81388007000c0068033005e009c022880d061e04c429f81f1021a003c1a88378804f000c006804b00e25d2c013800e8097000c29b8033005e000c006830b0662036c1e1800e8067000c006809500160a341af800f08d20114ba58032804f0c2c06d4003800608240178027001a345c012800e804f03ac104800d012a009c104800d012a4854017402786ba0c8c0254021827204b2006c00d00420114075810300b20c74013814f01aa00fc8e092b10c120cba06ac31d0e860b541e395c280670424038402781d6000c1a58027001e31cc0c1803f1bc1009e0a3835901a9003600680270042000c29f800b0b72221c423887f22d21d0c02c814b0272217c2d483112a5a00b4019807105de2392019c2990d3601b41534027804200cc013400183620002091c123000101460b880008027004c028800082af004c1fa800082a70c8400041519e1200020a6c2c50001038600980e08297004c1f480008287000400983b4827b004c46741398002004c1f841358026139c0004131a9760002097c0132e4504a60008013073104865e4800082330e540004117802644c208acc01000104361c780008217004c1ad8000821338a40004105867a000207fc47d000103f642e800081f72bbc00040f9802623d2078c013113503b6000801305d903a6253800081cf000400982e281cb004c15f40e38a16000206ec00100260a8206dc8f70001035647f8000819f162c00040cd91720002065c16f00010326009827f0001031e0099726818700040098252817f093400040b58026090400040b3802608ec00040af844e0002056c013275d02a68a58000813f1de4000409b8002004ca2e409980261dca04bc27b0001025613e800081271a94000408b8d020002044c6db000102060098c45000101c60098b0e80d71b74000406989660002032c6df0001018e25b800080bf12ec000405d82f2000202cc01312ad012e00989c8808b004c4e3403f81260002019c001002609f48bd839f1425009e009820900ee00bc1888027060a284a013c00b06c2) (ReplayFast.packedGroup 6 0x42025d215002101269a480108083033c008403d819a004201bc905002100ce8a08010805f0f4c001402b812a0042014c08b0005006e034800280330d44008401786220042009c3610021003600883cb000e0254105849b003600ac009800d007e0184036801901a21f7483a80110532001c04a885f093607e43638359028e5754052816d079a03d400b400d802202546d9800d0321004e003802b021e027400d81290796082c4ae80bd0b425874009847b2bea0d5401480030022025444489d715062cdc187806e8057000c008801b000e0254105810b011600ac7a5401b80060044003820b0166591c045801b005700c401f834d005d00a603680608037000c045818b1c1500660088003012a2224510400980523c5a003c00300be04b40af80030036006402f812d0012001c11b40098022000c02f80951e2e3cdc68f808b000a0b0c78581e103be002200dd3910033000c02f812d003239640af8d4505a60c640078fbe8033000c02f812d0006017c0af831900320b3c166800f1aa90066001805f06323404168800f1cf100561a58010801b00340a5802a80270de405e8583041a064c00d81cf05ea021a008c011002a591a008c0150026010400180110bc608240eb8063025200cc01b812d00321c7401e831b2c66043c03f88ba8083000c00980110412075c0318129006616849388391279205fc09c8137034201042ee40138006004410481d700c6005400980490b420e4409c81a10096532c43c80b88097000c00880492d6208240eb80632412023a024c0110412075c01985e300321c74a798190802b00cc08580ed038600c2009c04b02b6000c0258011041216ac02f801325661b1c360813917ee058c09740138006017c025801102521cfc10480330afe1df40098e6500920e441c681910266040400a94f88093000c02f8011041200ccb4286c702720122009c0030afe15cc02f804b002204a439f82090b5600cc1cb808d110a027402689772d0a049485d86c7032204e41808fc10432004a026c57f002216ac0198397040a04a439f820907221e840c8815102020052025c011009a15cc2c3804a809b000c02f820925661b1c09c8e008097000c02f80110096059c0268355009e004409482090066070c089810f08c10136001805f002204a4104803312ee5a142ed86c704e604e40098fc08097052433e83910342059a01ec14b00b500ce01980110412075a019c033021607e40084033806600bc0084033800600cc2d780630041004600885f8806700cc00882a90bf100ce00185af007e22cc43e885900c600cc1e8845301da07e2019c15f02c616bc01f94c700660c340fc80ed012e001c65e40338006058c0af94c70b5e00fc39f814f0e5a003c3ab87590066238418640338b5e00cc0c882e101ca081c21580c702ae0942019c003049601b44448097006500de00185af00b100d63d080f0801b052c006403383e2064c10d8154805703cc200801c8033000c1b19311116500460088033030603ac005804b006600640758789007e0f2c8e0401980660064081831d0056166c8e780ef22920382015c003002200cc01b83d301d6052c0058789007a014c00c80eb02963eb418e8f9102be0b0c6a840198f1200cc07580110016052c0c1802b00320c1c01f8fde802300443218035003e152201ac03701d6075c001805f0056038c01a932910f6445c2f187890056052423d926f017a076201bc0eb00561a3c07180350be65d2436240358006163c21d80a8805700ac01982850bc600cc075814f0f1200fc01a8003006603ac0eb8063006d00ce00886428057004401580eb0c8500ae0a78789001600fc0158033006a012e0eb85e3006f0a3438e4035820601dc18e839d2562470418b81c1171100ce0c8802b8022060c32140158296209409c40118022044401581912412000c0088015029601cc2a08111005604ac0c8805f006e1dec026804b0066163ca018d5710fe215c8c080bd006a1a8c1e68497092a146c29680a10ae201f464586a8806b000c00881110056064400a8541006e1dec026804b0066163c6ab80bd00be500c43f885710f6445c37b814b029204ac3c7878b06aa143c0d093e914da00d47bc86a8806700cc01b404d80060044049837101d21562025c00300221abc35c858f1aad00de3c48011007e000c3c4801100be00540a5803d00e6044401581911926006c08381cf03fa0df401b80b72ec500f608580ed007e4002019c01103690076051802d00e9005614c83cb002a000c00881110056064402f8789007e075c378858f0e3a15ac00d401580060044088802b0322068400f83cb053200540a4805f0f1200fc0eb86f100ca163c38e856b062e023c1f090891bda17d40078900802b01b4001801103ae163c3c4803f0222017c14c83cb0de21e9405d40118006153400881110056015400e85c3002a00b40af94c9030e178c07b830d214a16441e9804b1f6e39c416682008023007402a8111002a000c02a81110056007400885a70a9a165c2e2803d009a00cc02f9647006e01f43a7814c809b000c02f8bf117e6048407690a4807b1d8c3ab81e31c35004602a8111003a004408580b5007a07a449781e3007500f6019810b0a9a169c852804d0cb24164002803c809b00ac0c385e301ee044400e871d23261f9c3d2918c8067))) (q (ReplayFast.packedGroup 5 0xc2cb9219005a002c00484e50a86503c9fd96470006165c90c802b01d6169c00083bd0e9e0112005c0030b2e4864016802b000200bcb238da6801300ac0018001003608245988049009a2a02002c02b000603ac2cb800122f6061c04881a106aa48640a182e711b600dc48b40038002052c0034001800a000401580190006061c0488025001e043c01c81290762442c06b93d28007000410480031452000c000800d142e004402089e90056002c00c804c80070044000802b00160064006800900062c9c025804d14f5000e00880f7000a01b4015803d01f600543ee811f0006141c00b811c800b0064b238004802b00ac00c800d0fce1fb483a87e3006603ec0fc8b2680230004075800d131a273401e820913b9003e00c9646800b0064002803b00022084007801d019208fc0108192801f0064002810f00760004015800b1042169c006852d0a420adc008805d001e45ec14b9525002a095a007c019000a00ec00682b700220174023800f05e61484296852f021e04a4000802b1042165c2d383cf015a007c0c9802503fe08fc14b83fb0c1e0414244813b0b860ee200fc00d0002169c2cb8019007604a41e780ad013a043c015822d07120204537823f22160cca008c019000200ac005801f03f1003e00280011042165c2e4802b00163c8471e815f19ce0b3c1638f4f001e3c42002c00110420064002801107960192008c011003200140cd80011042165c0068209004e1d8c244801d064e170c290809d047a23f408c809e804f003400c800100220824002819b1042165c2d381a509ea0f2c2018489003a23f42e18521047a02bc04f4021801600ac00fc0152a49004600c823680130824000c019001208dc008800d027204d4000875b0632007c00a82031cb23e041578f60803f004401f801903f10006000800d027204d446980290022003409c8009026a3e043b181e5116d000600f8011007e1cfc14c8001001a04e409a80190042234c013803100522f5c7df8f81057a1d8c7b0821f01ae0f3a014c011007e00640144031801a04d409c8011007e006472c8029802a07e2013c0271cb239e41688d00804f009c4248d44804f0b3c1668d5480431d6c04c83188023003409c81350032002411b8e7b1f820b3c1609005001e3e62004c009001a04d401040098012003409a8019005604e479e803f17823c5c5e1823508d63aec3cc82231e4500260068135003200ac09c8bc31e7a2f0401f810f0012045c05380510f3209bc3b180108013057c5e08f17178608c475d82231e4600d4137876300110066014810b003200c2008c0270021013e1918010800757cc001404d897a) (q (ReplayFast.packedGroup 2 0x169c002800911b626342a6820913ba00f400989cd0002001c4e884e503120ffc02780c11339001e00580018012000c0758007005a00ac00085c3001a274401796471e6500360018007005a4692004c00300020034004815f00850026b23800f001a00ac00180010036002401793cc801f008c006c00100e6) (ReplayFast.packedGroup 0 0x64015800301d6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39727 : (runProg 6 (evenMask 217) (s39727,get4 s39727 0) p39727).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1.H1 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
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
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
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
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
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
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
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
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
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
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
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
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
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
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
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
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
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
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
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
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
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
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1524 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1543 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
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
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1626 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1636 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1676 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1678 := (m.sepC 32 (by decide))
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
  have Z1852 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1874 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1878 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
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
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1984 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1986 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1987 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1989 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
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
  have Z2078 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2083 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2086 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2087 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2089 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2092 := (m.upC 39 1 [35, 47, 55] (by decide))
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
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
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
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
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
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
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
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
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
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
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
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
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
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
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
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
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
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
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
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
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
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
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
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3238 := (m.upC 62 1 [63, 60, 58] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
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
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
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
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3966 := (m.poolC true [61] [16, 32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4493 := (m.poolC true [26, 47] [16] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4668 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5968 := (m.poolC false [3, 15] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [40] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 53] [40] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [40] 1 0 (by decide))
  have Z6105 := (m.poolC false [6, 15] [40] 0 0 (by decide))
  have Z6108 := (m.poolC false [6, 15] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 24] [40] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6240 := (m.poolC false [15, 18] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [15, 23] [40] 1 0 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6252 := (m.poolC false [15, 24] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [15, 27] [46] 0 1 (by decide))
  have Z6258 := (m.poolC false [15, 29] [40] 1 0 (by decide))
  have Z6260 := (m.poolC false [15, 29] [46] 0 1 (by decide))
  have Z6266 := (m.poolC false [15, 33] [40] 1 0 (by decide))
  have Z6270 := (m.poolC false [15, 39] [40] 1 0 (by decide))
  have Z6272 := (m.poolC false [15, 39] [46] 0 1 (by decide))
  have Z6274 := (m.poolC false [15, 51] [40] 1 0 (by decide))
  have Z6276 := (m.poolC false [15, 51] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [15, 53] [40] 1 0 (by decide))
  have Z6280 := (m.poolC false [15, 53] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [15, 54] [40] 1 0 (by decide))
  have Z6288 := (m.poolC false [15, 57] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [15, 63] [40] 1 0 (by decide))
  have Z6292 := (m.poolC false [15, 63] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6326 := (m.poolC false [17, 39] [40] 1 0 (by decide))
  have Z6328 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6378 := (m.poolC false [18, 39] [40] 1 0 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6448 := (m.poolC false [20, 63] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 30] [40] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [40] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 51] [40] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 54] [40] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6498 := (m.poolC false [24, 29] [40] 1 0 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6580 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6584 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6597 := (m.poolC false [29, 63] [40] 0 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6599 := (m.poolC false [29, 63] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6630 := (m.poolC false [33, 39] [40] 1 0 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6650 := (m.poolC false [33, 63] [40] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 51] [40] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 53] [40] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 54] [40] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [40] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6678 := (m.poolC false [51, 54] [40] 1 0 (by decide))
  have Z6686 := (m.poolC false [51, 63] [40] 1 0 (by decide))
  have Z6688 := (m.poolC false [51, 63] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [53, 54] [40] 1 0 (by decide))
  have Z6698 := (m.poolC false [53, 63] [40] 1 0 (by decide))
  have Z6700 := (m.poolC false [53, 63] [46] 0 1 (by decide))
  have Z6708 := (m.poolC false [54, 63] [46] 0 1 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 15, 24] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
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
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 15, 24] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 30] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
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
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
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
  have Z7346 := (m.poolC false [15, 24, 33] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [15, 24, 39] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [15, 24, 54] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [15, 24, 57] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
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
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [15, 54, 57] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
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
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [17, 24, 30] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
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
  have Z7469 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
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
  have Z7487 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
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
  have Z7586 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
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
  have Z7661 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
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
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 27, 30] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 30, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 30, 57] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [24, 39, 54] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 39, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 51, 63] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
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
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [29, 30, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [30, 39, 57] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [30, 51, 53] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [30, 53, 54] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [30, 53, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [30, 54, 63] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h8 h16 h26 h62 h64 h70 h78 h84 h87 h90 h94 h124 h126
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := (R u70 Z247 70)
  have u72 := (R u8 Z353 8)
  have u14 := (R u78 Z671 78)
  have u20 := (R u84 Z989 84)
  have u23 := (R u87 Z1148 87)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s39727 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3489,(R Z7839 u64 64),(R u1 Z3 1)⟩,⟨(R Z1068 u23 23),Z5272,(R Z1068 u23 23),(R Z1068 u23 23)⟩,⟨(R u107 Z1830 107),(R Z6688 u64 64),(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨(R u49 Z2529 49),(R (R Z7387 u16 16) u64 64),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R u84 Z187 84),Z3761,(R u84 Z187 84),(R u84 Z187 84)⟩,⟨(R u87 (R u84 Z1228 84) 87),(R (R Z5696 u62 62) u126 126),(R u87 (R u84 Z1228 84) 87),(R u87 (R u84 Z1228 84) 87)⟩,⟨Z2023,Z6857,Z2023,Z2023⟩,⟨Z2750,Z7483,Z2750,Z2750⟩⟩,⟨⟨(R u107 Z547 107),Z4344,(R u107 Z547 107),(R u107 Z547 107)⟩,⟨Z1409,(R (R Z5809 u62 62) u126 126),Z1409,Z1409⟩,⟨Z2205,Z7196,Z2205,Z2205⟩,⟨Z2880,(R Z7634 u94 94),Z2880,Z2880⟩⟩,⟨⟨Z776,Z4927,Z776,Z776⟩,⟨Z1610,Z6300,Z1610,Z1610⟩,⟨(R u109 Z2324 109),(R Z7312 u16 16),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R u109 Z3147 109),(R Z7735 u94 94),(R u109 Z3147 109),(R u109 Z3147 109)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3545,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1106,(R (R Z5305 u62 62) u126 126),Z1106,Z1106⟩,⟨Z1874,(R Z6768 u16 16),Z1874,Z1874⟩,⟨(R u49 Z2579 49),Z7417,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R u78 (R u70 Z293 70) 78),Z3816,(R u78 (R u70 Z293 70) 78),(R u78 (R u70 Z293 70) 78)⟩,⟨Z1299,Z5728,Z1299,Z1299⟩,⟨Z2052,(R Z7057 u16 16),Z2052,Z2052⟩,⟨(R Z2786 u126 126),(R Z7534 u94 94),(R Z2786 u126 126),(R Z2786 u126 126)⟩⟩,⟨⟨Z593,Z4516,Z593,Z593⟩,⟨(R u124 (R u84 Z1457 84) 124),(R (R Z5845 u62 62) u126 126),(R u124 (R u84 Z1457 84) 124),(R u124 (R u84 Z1457 84) 124)⟩,⟨(R u107 Z2232 107),Z7234,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R u113 Z2924 113),(R (R Z7659 u64 64) u94 94),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z5003,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R Z1647 u64 64),Z6402,(R Z1647 u64 64),(R Z1647 u64 64)⟩,⟨(R u45 (R u43 Z2393 43) 45),(R Z7333 u16 16),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨Z3252,(R Z7769 u94 94),Z3252,Z3252⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3616,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨(R u87 Z1175 87),(R (R Z5486 u62 62) u126 126),(R u87 Z1175 87),(R u87 Z1175 87)⟩,⟨(R u109 Z1924 109),(R Z6792 u64 64),(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨(R (R Z2652 u20 20) u60 60),(R Z7435 u94 94),(R (R Z2652 u20 20) u60 60),(R (R Z2652 u20 20) u60 60)⟩⟩,⟨⟨(R u8 Z359 8),Z3875,(R u8 Z359 8),(R u8 Z359 8)⟩,⟨(R u26 Z1318 26),Z5755,(R u26 Z1318 26),(R u26 Z1318 26)⟩,⟨(R u8 Z2068 8),(R Z7109 u94 94),(R u8 Z2068 8),(R u8 Z2068 8)⟩,⟨(R u87 Z2828 87),Z7575,(R u87 Z2828 87),(R u87 Z2828 87)⟩⟩,⟨⟨Z618,Z4586,Z618,Z618⟩,⟨(R Z1513 u94 94),Z5984,(R Z1513 u94 94),(R Z1513 u94 94)⟩,⟨(R u43 Z2251 43),(R Z7257 u94 94),(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨(R u124 (R u107 Z3033 107) 124),Z7679,(R u124 (R u107 Z3033 107) 124),(R u124 (R u107 Z3033 107) 124)⟩⟩,⟨⟨(R u87 Z980 87),Z5029,(R u87 Z980 87),(R u87 Z980 87)⟩,⟨(R Z1675 u94 94),Z6470,(R Z1675 u94 94),(R Z1675 u94 94)⟩,⟨Z2480,(R Z7351 u16 16),Z2480,Z2480⟩,⟨Z3317,(R (R Z7786 u64 64) u94 94),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3682,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u87 Z1191 87),Z5662,(R u87 Z1191 87),(R u87 Z1191 87)⟩,⟨Z1981,Z6827,Z1981,Z1981⟩,⟨(R u124 (R u84 Z2674 84) 124),(R Z7459 u94 94),(R u124 (R u84 Z2674 84) 124),(R u124 (R u84 Z2674 84) 124)⟩⟩,⟨⟨Z463,Z4120,Z463,Z463⟩,⟨Z1368,Z5779,Z1368,Z1368⟩,⟨(R Z2101 u72 72),(R Z7166 u64 64),(R Z2101 u72 72),(R Z2101 u72 72)⟩,⟨(R Z2864 u64 64),(R Z7603 u94 94),(R Z2864 u64 64),(R Z2864 u64 64)⟩⟩,⟨⟨(R u78 Z710 78),(R (R Z4666 u62 62) u126 126),(R u78 Z710 78),(R u78 Z710 78)⟩,⟨Z1582,(R Z6252 u16 16),Z1582,Z1582⟩,⟨(R u45 Z2307 45),(R Z7292 u64 64),(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨(R u124 Z3095 124),(R Z7699 u94 94),(R u124 Z3095 124),(R u124 Z3095 124)⟩⟩,⟨⟨(R u84 Z1030 84),Z5247,(R u84 Z1030 84),(R u84 Z1030 84)⟩,⟨Z1771,(R Z6588 u94 94),Z1771,Z1771⟩,⟨(R u113 Z2511 113),(R (R (R Z7369 u16 16) u64 64) u94 94),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3394,Z7808,Z3394,Z3394⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3498,(R Z7845 u64 64),(R u1 Z14 1)⟩,⟨Z1076,Z5279,Z1076,Z1076⟩,⟨Z1850,(R Z6708 u64 64),Z1850,Z1850⟩,⟨(R u113 Z2550 113),(R Z7392 u16 16),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R u70 (R u65 Z221 65) 70),Z3765,(R u70 (R u65 Z221 65) 70),(R u70 (R u65 Z221 65) 70)⟩,⟨(R u87 (R u84 Z1234 84) 87),(R (R Z5707 u62 62) u126 126),(R u87 (R u84 Z1234 84) 87),(R u87 (R u84 Z1234 84) 87)⟩,⟨Z2029,(R Z6868 u64 64),Z2029,Z2029⟩,⟨Z2763,(R Z7488 u64 64),Z2763,Z2763⟩⟩,⟨⟨(R u107 Z556 107),Z4368,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1413,Z5818,Z1413,Z1413⟩,⟨(R u43 Z2213 43),(R Z7206 u94 94),(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨Z2885,Z7644,Z2885,Z2885⟩⟩,⟨⟨Z809,Z4932,Z809,Z809⟩,⟨Z1614,(R Z6314 u94 94),Z1614,Z1614⟩,⟨(R u109 Z2328 109),(R Z7320 u16 16),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3211,(R Z7739 u94 94),Z3211,Z3211⟩⟩⟩,⟨⟨⟨Z35,Z3569,Z35,Z35⟩,⟨(R Z1118 u6 6),(R (R Z5312 u62 62) u126 126),(R Z1118 u6 6),(R Z1118 u6 6)⟩,⟨Z1879,(R Z6773 u16 16),Z1879,Z1879⟩,⟨(R u113 Z2602 113),(R Z7422 u64 64),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u8 Z305 8),Z3821,(R u8 Z305 8),(R u8 Z305 8)⟩,⟨(R Z1305 u90 90),Z5734,(R Z1305 u90 90),(R Z1305 u90 90)⟩,⟨(R u8 Z2056 8),(R Z7063 u16 16),(R u8 Z2056 8),(R u8 Z2056 8)⟩,⟨Z2808,(R (R Z7538 u64 64) u94 94),Z2808,Z2808⟩⟩,⟨⟨Z602,Z4540,Z602,Z602⟩,⟨Z1467,(R (R Z5855 u62 62) u126 126),Z1467,Z1467⟩,⟨(R u107 Z2236 107),(R Z7239 u94 94),(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨(R u113 Z2937 113),Z7664,(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R u84 Z925 84),Z5008,(R u84 Z925 84),(R u84 Z925 84)⟩,⟨(R (R Z1651 u16 16) u64 64),(R Z6414 u94 94),(R (R Z1651 u16 16) u64 64),(R (R Z1651 u16 16) u64 64)⟩,⟨(R u109 (R u107 Z2419 107) 109),(R Z7337 u16 16),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,⟨Z3261,(R Z7774 u94 94),Z3261,Z3261⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3620,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u87 Z1179 87),(R (R Z5497 u62 62) u126 126),(R u87 Z1179 87),(R u87 Z1179 87)⟩,⟨Z1939,Z6806,Z1939,Z1939⟩,⟨(R u84 Z2661 84),(R Z7443 u64 64),(R u84 Z2661 84),(R u84 Z2661 84)⟩⟩,⟨⟨(R (R u8 (R Z374 u6 6) 8) u16 16),Z3883,(R (R u8 (R Z374 u6 6) 8) u16 16),(R (R u8 (R Z374 u6 6) 8) u16 16)⟩,⟨(R u26 Z1322 26),Z5761,(R u26 Z1322 26),(R u26 Z1322 26)⟩,⟨Z2078,(R Z7128 u94 94),Z2078,Z2078⟩,⟨Z2834,(R Z7579 u94 94),Z2834,Z2834⟩⟩,⟨⟨(R u109 (R u78 Z648 78) 109),Z4604,(R u109 (R u78 Z648 78) 109),(R u109 (R u78 Z648 78) 109)⟩,⟨(R Z1517 u94 94),(R Z6026 u64 64),(R Z1517 u94 94),(R Z1517 u94 94)⟩,⟨(R u107 Z2272 107),(R Z7261 u94 94),(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨(R u107 Z3042 107),Z7683,(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨(R u84 Z1018 84),Z5035,(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨(R u49 (R u1 Z1688 1) 49),Z6478,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨Z2484,(R Z7355 u16 16),Z2484,Z2484⟩,⟨Z3325,(R (R Z7790 u64 64) u94 94),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3707,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u87 Z1195 87),Z5667,(R u87 Z1195 87),(R u87 Z1195 87)⟩,⟨Z1986,(R Z6839 u94 94),Z1986,Z1986⟩,⟨(R u49 Z2700 49),(R Z7467 u64 64),(R u49 Z2700 49),(R u49 Z2700 49)⟩⟩,⟨⟨(R u78 Z492 78),Z4210,(R u78 Z492 78),(R u78 Z492 78)⟩,⟨Z1381,Z5785,Z1381,Z1381⟩,⟨(R u109 (R u107 Z2140 107) 109),(R Z7177 u16 16),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨Z2868,Z7613,Z2868,Z2868⟩⟩,⟨⟨Z724,(R (R Z4688 u62 62) u126 126),Z724,Z724⟩,⟨Z1591,(R Z6266 u16 16),Z1591,Z1591⟩,⟨(R u45 Z2311 45),(R Z7297 u16 16),(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨(R u124 Z3099 124),(R (R Z7704 u64 64) u94 94),(R u124 Z3099 124),(R u124 Z3099 124)⟩⟩,⟨⟨(R u84 Z1034 84),(R (R Z5256 u62 62) u126 126),(R u84 Z1034 84),(R u84 Z1034 84)⟩,⟨Z1778,(R (R Z6600 u64 64) u94 94),Z1778,Z1778⟩,⟨(R u113 Z2515 113),(R Z7373 u16 16),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3433,(R Z7814 u64 64),Z3433,Z3433⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3506,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1093,Z5288,Z1093,Z1093⟩,⟨Z1858,Z6742,Z1858,Z1858⟩,⟨(R u113 Z2554 113),(R (R Z7397 u16 16) u64 64),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3793,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1242,Z5713,Z1242,Z1242⟩,⟨Z2043,Z6872,Z2043,Z2043⟩,⟨Z2773,Z7506,Z2773,Z2773⟩⟩,⟨⟨Z565,Z4480,Z565,Z565⟩,⟨(R u26 Z1425 26),Z5828,(R u26 Z1425 26),(R u26 Z1425 26)⟩,⟨(R u43 Z2223 43),Z7217,(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨Z2889,(R Z7651 u64 64),Z2889,Z2889⟩⟩,⟨⟨(R Z828 u72 72),Z4961,(R Z828 u72 72),(R Z828 u72 72)⟩,⟨(R u87 Z1618 87),Z6334,(R u87 Z1618 87),(R u87 Z1618 87)⟩,⟨(R u45 Z2334 45),(R Z7324 u16 16),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨(R Z3236 u64 64),Z7748,(R Z3236 u64 64),(R Z3236 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3579,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u70 Z1127 70),(R (R Z5471 u62 62) u126 126),(R u70 Z1127 70),(R u70 Z1127 70)⟩,⟨Z1886,(R (R Z6778 u16 16) u64 64),Z1886,Z1886⟩,⟨(R u113 Z2614 113),Z7427,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u87 Z340 87),Z3830,(R u87 Z340 87),(R u87 Z340 87)⟩,⟨(R u26 Z1310 26),(R (R Z5741 u62 62) u126 126),(R u26 Z1310 26),(R u26 Z1310 26)⟩,⟨Z2060,Z7069,Z2060,Z2060⟩,⟨Z2816,Z7561,Z2816,Z2816⟩⟩,⟨⟨Z609,Z4552,Z609,Z609⟩,⟨Z1489,(R (R Z5862 u62 62) u126 126),Z1489,Z1489⟩,⟨(R u107 Z2240 107),Z7246,(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R u124 Z2975 124),Z7669,(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩,⟨⟨(R (R Z958 u20 20) u23 23),Z5014,(R (R Z958 u20 20) u23 23),(R (R Z958 u20 20) u23 23)⟩,⟨Z1660,Z6434,Z1660,Z1660⟩,⟨(R Z2456 u64 64),(R Z7341 u16 16),(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨(R u124 Z3296 124),(R Z7778 u94 94),(R u124 Z3296 124),(R u124 Z3296 124)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3641,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u87 Z1183 87),Z5653,(R u87 Z1183 87),(R u87 Z1183 87)⟩,⟨(R Z1965 u6 6),Z6813,(R Z1965 u6 6),(R Z1965 u6 6)⟩,⟨(R u124 Z2665 124),Z7451,(R u124 Z2665 124),(R u124 Z2665 124)⟩⟩,⟨⟨(R (R u8 (R Z379 u6 6) 8) u16 16),(R (R Z3966 u62 62) u126 126),(R (R u8 (R Z379 u6 6) 8) u16 16),(R (R u8 (R Z379 u6 6) 8) u16 16)⟩,⟨(R u26 Z1326 26),Z5767,(R u26 Z1326 26),(R u26 Z1326 26)⟩,⟨Z2086,(R Z7141 u94 94),Z2086,Z2086⟩,⟨Z2844,Z7593,Z2844,Z2844⟩⟩,⟨⟨(R u109 Z657 109),Z4620,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨(R u26 Z1530 26),Z6182,(R u26 Z1530 26),(R u26 Z1530 26)⟩,⟨(R u124 (R u107 Z2276 107) 124),Z7272,(R u124 (R u107 Z2276 107) 124),(R u124 (R u107 Z2276 107) 124)⟩,⟨(R u124 Z3080 124),(R Z7688 u94 94),(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩,⟨⟨(R u84 Z1022 84),(R (R Z5045 u62 62) u126 126),(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨Z1731,(R Z6492 u64 64),Z1731,Z1731⟩,⟨(R u49 Z2495 49),(R (R Z7361 u16 16) u64 64),(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3351,(R (R Z7795 u64 64) u94 94),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u8 Z152 8),Z3719,(R u8 Z152 8),(R u8 Z152 8)⟩,⟨(R u87 Z1199 87),(R (R Z5678 u62 62) u126 126),(R u87 Z1199 87),(R u87 Z1199 87)⟩,⟨Z1990,(R Z6849 u94 94),Z1990,Z1990⟩,⟨(R u113 Z2714 113),(R Z7473 u64 64),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u78 Z503 78),Z4220,(R u78 Z503 78),(R u78 Z503 78)⟩,⟨Z1385,Z5792,Z1385,Z1385⟩,⟨Z2176,(R Z7182 u16 16),Z2176,Z2176⟩,⟨Z2872,Z7619,Z2872,Z2872⟩⟩,⟨⟨(R Z749 u16 16),(R (R Z4704 u62 62) u126 126),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1602,(R Z6276 u16 16),Z1602,Z1602⟩,⟨(R u109 Z2315 109),(R Z7301 u16 16),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R u124 Z3103 124),Z7719,(R u124 Z3103 124),(R u124 Z3103 124)⟩⟩,⟨⟨(R u84 Z1038 84),Z5260,(R u84 Z1038 84),(R u84 Z1038 84)⟩,⟨Z1782,Z6654,Z1782,Z1782⟩,⟨(R u113 Z2519 113),(R Z7377 u16 16),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3439,Z7823,Z3439,Z3439⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3524,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1099,Z5297,Z1099,Z1099⟩,⟨Z1864,Z6758,Z1864,Z1864⟩,⟨(R u113 Z2558 113),Z7411,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R u78 (R u70 Z281 70) 78),Z3800,(R u78 (R u70 Z281 70) 78),(R u78 (R u70 Z281 70) 78)⟩,⟨(R u26 Z1261 26),Z5721,(R u26 Z1261 26),(R u26 Z1261 26)⟩,⟨Z2048,(R Z6880 u64 64),Z2048,Z2048⟩,⟨(R Z2782 u126 126),(R Z7522 u94 94),(R Z2782 u126 126),(R Z2782 u126 126)⟩⟩,⟨⟨(R Z588 u16 16),(R (R Z4508 u62 62) u126 126),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R u84 Z1447 84),(R (R Z5837 u62 62) u126 126),(R u84 Z1447 84),(R u84 Z1447 84)⟩,⟨(R u107 Z2227 107),Z7227,(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨Z2893,(R Z7655 u94 94),Z2893,Z2893⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4993,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1627,Z6350,Z1627,Z1627⟩,⟨(R u109 Z2360 109),(R Z7328 u16 16),(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3241,(R Z7758 u64 64),Z3241,Z3241⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3599,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1134,(R (R Z5479 u62 62) u126 126),Z1134,Z1134⟩,⟨Z1890,Z6786,Z1890,Z1890⟩,⟨Z2628,Z7431,Z2628,Z2628⟩⟩,⟨⟨Z344,Z3854,Z344,Z344⟩,⟨(R u26 Z1314 26),Z5746,(R u26 Z1314 26),(R u26 Z1314 26)⟩,⟨(R u8 Z2064 8),(R Z7086 u94 94),(R u8 Z2064 8),(R u8 Z2064 8)⟩,⟨(R u87 Z2820 87),Z7571,(R u87 Z2820 87),(R u87 Z2820 87)⟩⟩,⟨⟨Z614,Z4572,Z614,Z614⟩,⟨Z1506,(R (R Z5871 u62 62) u126 126),Z1506,Z1506⟩,⟨(R u43 Z2244 43),Z7250,(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨(R u43 Z3011 43),Z7675,(R u43 Z3011 43),(R u43 Z3011 43)⟩⟩,⟨⟨(R u87 (R u84 Z968 84) 87),Z5022,(R u87 (R u84 Z968 84) 87),(R u87 (R u84 Z968 84) 87)⟩,⟨Z1670,(R Z6458 u94 94),Z1670,Z1670⟩,⟨(R (R Z2460 u16 16) u64 64),(R Z7345 u16 16),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,⟨(R u124 Z3307 124),(R Z7782 u94 94),(R u124 Z3307 124),(R u124 Z3307 124)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3672,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u87 Z1187 87),Z5657,(R u87 Z1187 87),(R u87 Z1187 87)⟩,⟨(R u70 Z1973 70),Z6822,(R u70 Z1973 70),(R u70 Z1973 70)⟩,⟨(R u84 Z2670 84),(R Z7455 u94 94),(R u84 Z2670 84),(R u84 Z2670 84)⟩⟩,⟨⟨(R u65 Z446 65),Z4104,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1361,(R (R Z5772 u62 62) u126 126),Z1361,Z1361⟩,⟨(R Z2097 u72 72),(R Z7157 u64 64),(R Z2097 u72 72),(R Z2097 u72 72)⟩,⟨Z2852,(R Z7599 u94 94),Z2852,Z2852⟩⟩,⟨⟨(R u109 Z664 109),(R (R Z4644 u62 62) u126 126),(R u109 Z664 109),(R u109 Z664 109)⟩,⟨Z1575,(R Z6236 u16 16),Z1575,Z1575⟩,⟨(R u45 Z2300 45),(R Z7286 u64 64),(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R u124 Z3090 124),Z7695,(R u124 Z3090 124),(R u124 Z3090 124)⟩⟩,⟨⟨(R u84 Z1026 84),Z5050,(R u84 Z1026 84),(R u84 Z1026 84)⟩,⟨Z1756,(R Z6580 u94 94),Z1756,Z1756⟩,⟨(R u113 Z2507 113),(R (R Z7365 u16 16) u94 94),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3359,Z7803,Z3359,Z3359⟩⟩⟩,⟨⟨⟨Z176,Z3756,Z176,Z176⟩,⟨Z1216,Z5688,Z1216,Z1216⟩,⟨Z2018,(R Z6853 u94 94),Z2018,Z2018⟩,⟨(R u113 Z2725 113),Z7477,(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨(R u43 Z522 43),(R (R Z4246 u62 62) u126 126),(R u43 Z522 43),(R u43 Z522 43)⟩,⟨Z1390,Z5801,Z1390,Z1390⟩,⟨Z2201,Z7191,Z2201,Z2201⟩,⟨Z2876,Z7627,Z2876,Z2876⟩⟩,⟨⟨Z772,Z4720,Z772,Z772⟩,⟨(R u87 Z1606 87),(R Z6288 u16 16),(R u87 Z1606 87),(R u87 Z1606 87)⟩,⟨(R u109 Z2320 109),(R Z7305 u16 16),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R u45 Z3119 45),Z7728,(R u45 Z3119 45),(R u45 Z3119 45)⟩⟩,⟨⟨Z1042,Z5267,Z1042,Z1042⟩,⟨(R u107 Z1818 107),(R Z6672 u64 64),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u49 Z2524 49),(R Z7383 u16 16),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3464,Z7835,Z3464,Z3464⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3491,(R Z7841 u64 64),(R u1 Z4 1)⟩,⟨(R u87 Z1070 87),Z5273,(R u87 Z1070 87),(R u87 Z1070 87)⟩,⟨Z1833,Z6690,Z1833,Z1833⟩,⟨(R u49 Z2530 49),(R Z7388 u16 16),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R Z189 u72 72),Z3762,(R Z189 u72 72),(R Z189 u72 72)⟩,⟨(R u87 Z1229 87),(R (R Z5700 u62 62) u126 126),(R u87 Z1229 87),(R u87 Z1229 87)⟩,⟨Z2025,Z6858,Z2025,Z2025⟩,⟨(R Z2756 u62 62),Z7484,(R Z2756 u62 62),(R Z2756 u62 62)⟩⟩,⟨⟨(R u107 Z548 107),Z4356,(R u107 Z548 107),(R u107 Z548 107)⟩,⟨Z1410,(R (R Z5812 u62 62) u126 126),Z1410,Z1410⟩,⟨Z2206,Z7198,Z2206,Z2206⟩,⟨Z2881,Z7637,Z2881,Z2881⟩⟩,⟨⟨(R u78 Z804 78),Z4928,(R u78 Z804 78),(R u78 Z804 78)⟩,⟨Z1611,Z6302,Z1611,Z1611⟩,⟨(R u109 Z2325 109),(R Z7314 u16 16),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R u109 Z3150 109),(R Z7736 u94 94),(R u109 Z3150 109),(R u109 Z3150 109)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3546,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1108,Z5306,Z1108,Z1108⟩,⟨Z1875,(R (R Z6770 u16 16) u94 94),Z1875,Z1875⟩,⟨(R u49 Z2588 49),Z7418,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R (R u70 Z296 70) u72 72),Z3817,(R (R u70 Z296 70) u72 72),(R (R u70 Z296 70) u72 72)⟩,⟨(R Z1301 u90 90),(R (R Z5730 u62 62) u126 126),(R Z1301 u90 90),(R Z1301 u90 90)⟩,⟨(R u8 Z2053 8),(R Z7058 u16 16),(R u8 Z2053 8),(R u8 Z2053 8)⟩,⟨Z2787,(R Z7535 u94 94),Z2787,Z2787⟩⟩,⟨⟨Z596,Z4518,Z596,Z596⟩,⟨(R u124 Z1458 124),(R (R Z5848 u62 62) u126 126),(R u124 Z1458 124),(R u124 Z1458 124)⟩,⟨(R u107 Z2233 107),Z7236,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R u113 Z2928 113),Z7661,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R Z906 u20 20),Z5005,(R Z906 u20 20),(R Z906 u20 20)⟩,⟨(R (R Z1648 u16 16) u64 64),Z6404,(R (R Z1648 u16 16) u64 64),(R (R Z1648 u16 16) u64 64)⟩,⟨(R u45 (R u43 Z2394 43) 45),(R (R Z7334 u16 16) u94 94),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,⟨Z3255,(R Z7770 u94 94),Z3255,Z3255⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3617,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨(R u87 Z1176 87),Z5489,(R u87 Z1176 87),(R u87 Z1176 87)⟩,⟨(R u109 Z1925 109),(R Z6797 u94 94),(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨(R (R Z2653 u20 20) u60 60),Z7436,(R (R Z2653 u20 20) u60 60),(R (R Z2653 u20 20) u60 60)⟩⟩,⟨⟨(R u8 Z360 8),Z3880,(R u8 Z360 8),(R u8 Z360 8)⟩,⟨(R u26 Z1319 26),Z5756,(R u26 Z1319 26),(R u26 Z1319 26)⟩,⟨(R u8 Z2069 8),Z7112,(R u8 Z2069 8),(R u8 Z2069 8)⟩,⟨(R u87 Z2831 87),Z7576,(R u87 Z2831 87),(R u87 Z2831 87)⟩⟩,⟨⟨(R u45 Z631 45),Z4588,(R u45 Z631 45),(R u45 Z631 45)⟩,⟨(R Z1514 u94 94),(R Z5994 u94 94),(R Z1514 u94 94),(R Z1514 u94 94)⟩,⟨(R u107 Z2269 107),(R Z7258 u94 94),(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨(R u124 (R u107 Z3035 107) 124),Z7680,(R u124 (R u107 Z3035 107) 124),(R u124 (R u107 Z3035 107) 124)⟩⟩,⟨⟨(R u87 Z981 87),Z5031,(R u87 Z981 87),(R u87 Z981 87)⟩,⟨Z1676,Z6472,Z1676,Z1676⟩,⟨Z2481,(R (R Z7352 u16 16) u64 64),Z2481,Z2481⟩,⟨Z3318,(R Z7787 u94 94),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3683,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u87 Z1192 87),Z5664,(R u87 Z1192 87),(R u87 Z1192 87)⟩,⟨(R u70 Z1982 70),(R Z6828 u64 64),(R u70 Z1982 70),(R u70 Z1982 70)⟩,⟨(R u49 Z2682 49),(R (R Z7460 u64 64) u94 94),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u26 Z469 26),Z4196,(R u26 Z469 26),(R u26 Z469 26)⟩,⟨Z1369,(R (R Z5781 u62 62) u126 126),Z1369,Z1369⟩,⟨(R u45 (R u43 Z2103 43) 45),(R Z7169 u64 64),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨(R Z2865 u64 64),(R (R Z7604 u64 64) u94 94),(R Z2865 u64 64),(R Z2865 u64 64)⟩⟩,⟨⟨(R u78 (R u70 Z712 70) 78),(R (R Z4668 u62 62) u126 126),(R u78 (R u70 Z712 70) 78),(R u78 (R u70 Z712 70) 78)⟩,⟨Z1584,(R Z6256 u16 16),Z1584,Z1584⟩,⟨(R u45 Z2308 45),(R Z7294 u16 16),(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨(R u124 Z3096 124),(R Z7700 u94 94),(R u124 Z3096 124),(R u124 Z3096 124)⟩⟩,⟨⟨(R u84 Z1031 84),Z5248,(R u84 Z1031 84),(R u84 Z1031 84)⟩,⟨Z1772,(R (R Z6597 u64 64) u94 94),Z1772,Z1772⟩,⟨(R u113 Z2512 113),(R Z7370 u16 16),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3395,Z7809,Z3395,Z3395⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3500,(R Z7847 u64 64),(R u1 Z18 1)⟩,⟨Z1077,Z5281,Z1077,Z1077⟩,⟨Z1852,(R Z6732 u16 16),Z1852,Z1852⟩,⟨(R u113 Z2551 113),(R (R Z7394 u16 16) u64 64),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R u70 (R u65 Z225 65) 70),Z3767,(R u70 (R u65 Z225 65) 70),(R u70 (R u65 Z225 65) 70)⟩,⟨(R u87 Z1236 87),Z5709,(R u87 Z1236 87),(R u87 Z1236 87)⟩,⟨Z2032,Z6869,Z2032,Z2032⟩,⟨Z2764,Z7490,Z2764,Z2764⟩⟩,⟨⟨(R u107 Z557 107),Z4470,(R u107 Z557 107),(R u107 Z557 107)⟩,⟨(R u26 Z1414 26),Z5819,(R u26 Z1414 26),(R u26 Z1414 26)⟩,⟨(R u43 Z2214 43),Z7211,(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨Z2886,Z7646,Z2886,Z2886⟩⟩,⟨⟨(R u78 Z815 78),Z4933,(R u78 Z815 78),(R u78 Z815 78)⟩,⟨(R u87 Z1615 87),(R Z6316 u94 94),(R u87 Z1615 87),(R u87 Z1615 87)⟩,⟨Z2329,(R Z7321 u16 16),Z2329,Z2329⟩,⟨(R Z3232 u64 64),(R (R Z7740 u64 64) u94 94),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3572,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z1119 u6 6),Z5450,(R Z1119 u6 6),(R Z1119 u6 6)⟩,⟨Z1882,(R Z6774 u16 16),Z1882,Z1882⟩,⟨(R u113 Z2604 113),Z7424,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R u8 Z307 8),Z3825,(R u8 Z307 8),(R u8 Z307 8)⟩,⟨Z1306,(R (R Z5736 u62 62) u126 126),Z1306,Z1306⟩,⟨Z2057,(R Z7064 u16 16),Z2057,Z2057⟩,⟨(R Z2809 u23 23),Z7548,(R Z2809 u23 23),(R Z2809 u23 23)⟩⟩,⟨⟨Z603,(R (R Z4546 u62 62) u126 126),Z603,Z603⟩,⟨Z1468,Z5856,Z1468,Z1468⟩,⟨(R u107 Z2237 107),Z7240,(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨Z2942,(R Z7666 u64 64),Z2942,Z2942⟩⟩,⟨⟨(R Z934 u90 90),(R (R Z5010 u62 62) u126 126),(R Z934 u90 90),(R Z934 u90 90)⟩,⟨Z1657,(R Z6416 u94 94),Z1657,Z1657⟩,⟨(R u109 (R u107 Z2420 107) 109),(R Z7338 u16 16),(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,⟨Z3262,(R (R Z7775 u64 64) u94 94),Z3262,Z3262⟩⟩⟩,⟨⟨⟨Z88,Z3632,Z88,Z88⟩,⟨(R u87 Z1180 87),(R (R Z5501 u62 62) u126 126),(R u87 Z1180 87),(R u87 Z1180 87)⟩,⟨Z1943,(R Z6809 u94 94),Z1943,Z1943⟩,⟨(R u124 Z2662 124),(R Z7444 u94 94),(R u124 Z2662 124),(R u124 Z2662 124)⟩⟩,⟨⟨(R (R u8 (R Z375 u6 6) 8) u16 16),Z3884,(R (R u8 (R Z375 u6 6) 8) u16 16),(R (R u8 (R Z375 u6 6) 8) u16 16)⟩,⟨(R u26 Z1323 26),Z5763,(R u26 Z1323 26),(R u26 Z1323 26)⟩,⟨Z2080,(R Z7138 u94 94),Z2080,Z2080⟩,⟨Z2840,Z7584,Z2840,Z2840⟩⟩,⟨⟨(R u109 (R u78 Z651 78) 109),Z4608,(R u109 (R u78 Z651 78) 109),(R u109 (R u78 Z651 78) 109)⟩,⟨(R u26 Z1520 26),(R Z6105 u16 16),(R u26 Z1520 26),(R u26 Z1520 26)⟩,⟨(R u107 Z2273 107),(R Z7263 u94 94),(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨(R u107 Z3044 107),(R Z7684 u64 64),(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩,⟨⟨(R u84 Z1019 84),Z5038,(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨(R u113 (R u65 Z1714 65) 113),Z6480,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨Z2485,(R Z7356 u16 16),Z2485,Z2485⟩,⟨Z3327,(R Z7791 u94 94),Z3327,Z3327⟩⟩⟩,⟨⟨⟨Z139,Z3708,Z139,Z139⟩,⟨(R u87 Z1196 87),(R (R Z5670 u62 62) u126 126),(R u87 Z1196 87),(R u87 Z1196 87)⟩,⟨(R u70 Z1987 70),Z6842,(R u70 Z1987 70),(R u70 Z1987 70)⟩,⟨(R u113 Z2708 113),Z7468,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u78 Z496 78),Z4214,(R u78 Z496 78),(R u78 Z496 78)⟩,⟨Z1382,(R (R Z5788 u62 62) u126 126),Z1382,Z1382⟩,⟨(R u109 (R u107 Z2141 107) 109),(R Z7178 u16 16),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨Z2869,Z7614,Z2869,Z2869⟩⟩,⟨⟨(R Z746 u16 16),Z4692,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1599,(R Z6270 u16 16),Z1599,Z1599⟩,⟨(R u45 Z2312 45),(R (R Z7298 u16 16) u94 94),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R u124 Z3100 124),Z7706,(R u124 Z3100 124),(R u124 Z3100 124)⟩⟩,⟨⟨(R u84 Z1035 84),Z5257,(R u84 Z1035 84),(R u84 Z1035 84)⟩,⟨Z1779,Z6630,Z1779,Z1779⟩,⟨(R u113 Z2516 113),(R Z7374 u16 16),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3434,(R Z7816 u64 64),Z3434,Z3434⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3517,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1095,(R (R Z5290 u62 62) u126 126),Z1095,Z1095⟩,⟨Z1859,(R Z6747 u64 64),Z1859,Z1859⟩,⟨(R u113 Z2555 113),(R Z7402 u94 94),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3794,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1254,(R (R Z5715 u62 62) u126 126),Z1254,Z1254⟩,⟨Z2044,(R Z6873 u64 64),Z2044,Z2044⟩,⟨Z2776,Z7508,Z2776,Z2776⟩⟩,⟨⟨Z579,Z4493,Z579,Z579⟩,⟨(R u84 Z1444 84),(R (R Z5830 u62 62) u126 126),(R u84 Z1444 84),(R u84 Z1444 84)⟩,⟨(R u43 Z2224 43),(R Z7218 u94 94),(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨Z2890,(R Z7652 u94 94),Z2890,Z2890⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z4964 u62 62) u126 126),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1621,Z6336,Z1621,Z1621⟩,⟨(R u109 Z2356 109),(R Z7325 u16 16),(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3237,Z7752,Z3237,Z3237⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3589,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1128,Z5473,Z1128,Z1128⟩,⟨Z1887,Z6780,Z1887,Z1887⟩,⟨(R u113 Z2616 113),Z7428,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z341,Z3831,Z341,Z341⟩,⟨(R u26 Z1311 26),Z5742,(R u26 Z1311 26),(R u26 Z1311 26)⟩,⟨Z2061,(R Z7073 u94 94),Z2061,Z2061⟩,⟨(R u87 Z2817 87),Z7568,(R u87 Z2817 87),(R u87 Z2817 87)⟩⟩,⟨⟨Z610,Z4556,Z610,Z610⟩,⟨Z1503,(R (R Z5864 u62 62) u126 126),Z1503,Z1503⟩,⟨(R u107 Z2241 107),(R Z7247 u64 64),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R u124 Z2986 124),(R Z7672 u64 64),(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩,⟨⟨(R (R Z959 u20 20) u23 23),Z5015,(R (R Z959 u20 20) u23 23),(R (R Z959 u20 20) u23 23)⟩,⟨Z1661,Z6442,Z1661,Z1661⟩,⟨(R Z2457 u16 16),(R (R Z7342 u16 16) u64 64),(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨(R u124 Z3297 124),(R Z7779 u94 94),(R u124 Z3297 124),(R u124 Z3297 124)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3652,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u87 Z1184 87),Z5654,(R u87 Z1184 87),(R u87 Z1184 87)⟩,⟨(R Z1966 u6 6),Z6814,(R Z1966 u6 6),(R Z1966 u6 6)⟩,⟨(R u84 Z2667 84),(R Z7452 u64 64),(R u84 Z2667 84),(R u84 Z2667 84)⟩⟩,⟨⟨(R u1 Z414 1),Z4056,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u26 Z1327 26),Z5768,(R u26 Z1327 26),(R u26 Z1327 26)⟩,⟨Z2087,(R Z7142 u94 94),Z2087,Z2087⟩,⟨Z2846,Z7595,Z2846,Z2846⟩⟩,⟨⟨(R u109 Z659 109),Z4632,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨(R (R Z1543 u14 14) u62 62),Z6190,(R (R Z1543 u14 14) u62 62),(R (R Z1543 u14 14) u62 62)⟩,⟨(R u107 Z2277 107),Z7274,(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨(R u124 Z3082 124),Z7689,(R u124 Z3082 124),(R u124 Z3082 124)⟩⟩,⟨⟨(R u84 Z1023 84),Z5046,(R u84 Z1023 84),(R u84 Z1023 84)⟩,⟨Z1742,(R Z6498 u94 94),Z1742,Z1742⟩,⟨(R u49 Z2500 49),(R (R Z7362 u16 16) u94 94),(R u49 Z2500 49),(R u49 Z2500 49)⟩,⟨Z3352,(R (R Z7796 u64 64) u94 94),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u8 Z159 8),Z3721,(R u8 Z159 8),(R u8 Z159 8)⟩,⟨(R u87 Z1200 87),Z5680,(R u87 Z1200 87),(R u87 Z1200 87)⟩,⟨Z1996,(R Z6850 u94 94),Z1996,Z1996⟩,⟨(R u113 Z2718 113),Z7474,(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨(R Z509 u90 90),Z4232,(R Z509 u90 90),(R Z509 u90 90)⟩,⟨Z1387,(R (R Z5794 u62 62) u126 126),Z1387,Z1387⟩,⟨Z2177,(R Z7186 u16 16),Z2177,Z2177⟩,⟨Z2873,(R Z7622 u64 64),Z2873,Z2873⟩⟩,⟨⟨Z750,Z4708,Z750,Z750⟩,⟨(R u87 Z1603 87),(R Z6278 u16 16),(R u87 Z1603 87),(R u87 Z1603 87)⟩,⟨(R u109 Z2316 109),(R Z7302 u16 16),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R u124 Z3104 124),Z7720,(R u124 Z3104 124),(R u124 Z3104 124)⟩⟩,⟨⟨(R u84 Z1039 84),Z5263,(R u84 Z1039 84),(R u84 Z1039 84)⟩,⟨Z1784,Z6658,Z1784,Z1784⟩,⟨(R u113 Z2520 113),(R Z7379 u16 16),(R u113 Z2520 113),(R u113 Z2520 113)⟩,⟨Z3460,(R Z7829 u64 64),Z3460,Z3460⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3525,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1100,Z5299,Z1100,Z1100⟩,⟨Z1866,Z6760,Z1866,Z1866⟩,⟨Z2574,Z7413,Z2574,Z2574⟩⟩,⟨⟨(R u78 (R u70 Z282 70) 78),Z3810,(R u78 (R u70 Z282 70) 78),(R u78 (R u70 Z282 70) 78)⟩,⟨Z1292,(R (R Z5723 u62 62) u126 126),Z1292,Z1292⟩,⟨Z2049,(R Z7044 u94 94),Z2049,Z2049⟩,⟨Z2783,(R Z7531 u94 94),Z2783,Z2783⟩⟩,⟨⟨Z589,Z4510,Z589,Z589⟩,⟨(R u124 (R u84 Z1448 84) 124),(R (R Z5841 u62 62) u126 126),(R u124 (R u84 Z1448 84) 124),(R u124 (R u84 Z1448 84) 124)⟩,⟨(R u107 Z2228 107),Z7228,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R u49 Z2902 49),(R Z7656 u94 94),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4997,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1630,Z6356,Z1630,Z1630⟩,⟨(R u109 (R u78 Z2362 78) 109),(R Z7330 u16 16),(R u109 (R u78 Z2362 78) 109),(R u109 (R u78 Z2362 78) 109)⟩,⟨Z3246,Z7759,Z3246,Z3246⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3613,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u70 Z1137 70),Z5481,(R u70 Z1137 70),(R u70 Z1137 70)⟩,⟨(R u45 Z1892 45),Z6787,(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R Z2649 u60 60),Z7432,(R Z2649 u60 60),(R Z2649 u60 60)⟩⟩,⟨⟨(R u87 Z345 87),Z3861,(R u87 Z345 87),(R u87 Z345 87)⟩,⟨(R u26 Z1315 26),(R (R Z5748 u62 62) u126 126),(R u26 Z1315 26),(R u26 Z1315 26)⟩,⟨(R u8 Z2065 8),Z7091,(R u8 Z2065 8),(R u8 Z2065 8)⟩,⟨Z2821,Z7572,Z2821,Z2821⟩⟩,⟨⟨Z615,Z4576,Z615,Z615⟩,⟨Z1507,(R Z5968 u16 16),Z1507,Z1507⟩,⟨(R u43 Z2246 43),Z7251,(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨(R u43 Z3018 43),Z7676,(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩,⟨⟨(R u87 (R u84 Z969 84) 87),Z5025,(R u87 (R u84 Z969 84) 87),(R u87 (R u84 Z969 84) 87)⟩,⟨Z1671,(R Z6460 u94 94),Z1671,Z1671⟩,⟨Z2475,(R Z7346 u16 16),Z2475,Z2475⟩,⟨(R u124 Z3308 124),(R Z7783 u94 94),(R u124 Z3308 124),(R u124 Z3308 124)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3677,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u87 Z1188 87),Z5658,(R u87 Z1188 87),(R u87 Z1188 87)⟩,⟨Z1975,Z6823,Z1975,Z1975⟩,⟨(R u124 Z2671 124),(R Z7456 u94 94),(R u124 Z2671 124),(R u124 Z2671 124)⟩⟩,⟨⟨(R u65 Z449 65),(R (R Z4114 u62 62) u126 126),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1362,Z5773,Z1362,Z1362⟩,⟨(R Z2098 u72 72),Z7158,(R Z2098 u72 72),(R Z2098 u72 72)⟩,⟨Z2853,(R Z7600 u94 94),Z2853,Z2853⟩⟩,⟨⟨(R u78 (R u70 Z699 70) 78),Z4656,(R u78 (R u70 Z699 70) 78),(R u78 (R u70 Z699 70) 78)⟩,⟨Z1576,(R Z6240 u16 16),Z1576,Z1576⟩,⟨(R u45 Z2301 45),Z7288,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R u124 Z3091 124),(R Z7696 u64 64),(R u124 Z3091 124),(R u124 Z3091 124)⟩⟩,⟨⟨(R u84 Z1027 84),(R (R Z5052 u62 62) u126 126),(R u84 Z1027 84),(R u84 Z1027 84)⟩,⟨Z1768,(R Z6582 u94 94),Z1768,Z1768⟩,⟨(R u113 Z2508 113),(R (R Z7366 u16 16) u94 94),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3388,Z7805,Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u84 Z177 84),Z3758,(R u84 Z177 84),(R u84 Z177 84)⟩,⟨(R u8 Z1217 8),(R (R Z5691 u62 62) u126 126),(R u8 Z1217 8),(R u8 Z1217 8)⟩,⟨Z2020,(R Z6854 u94 94),Z2020,Z2020⟩,⟨(R u113 Z2726 113),(R Z7478 u64 64),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R u43 Z531 43),(R (R Z4248 u62 62) u126 126),(R u43 Z531 43),(R u43 Z531 43)⟩,⟨Z1397,(R (R Z5805 u62 62) u126 126),Z1397,Z1397⟩,⟨Z2202,Z7192,Z2202,Z2202⟩,⟨Z2877,Z7628,Z2877,Z2877⟩⟩,⟨⟨Z773,(R (R Z4730 u62 62) u126 126),Z773,Z773⟩,⟨(R u87 Z1607 87),(R (R Z6290 u16 16) u64 64),(R u87 Z1607 87),(R u87 Z1607 87)⟩,⟨(R u109 Z2321 109),(R (R Z7306 u16 16) u64 64),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R u45 Z3121 45),(R Z7732 u64 64),(R u45 Z3121 45),(R u45 Z3121 45)⟩⟩,⟨⟨(R Z1063 u23 23),Z5268,(R Z1063 u23 23),(R Z1063 u23 23)⟩,⟨(R u107 Z1819 107),Z6674,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u49 Z2525 49),(R Z7384 u16 16),(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3465,(R Z7836 u64 64),Z3465,Z3465⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3495,(R Z7842 u64 64),(R u1 Z8 1)⟩,⟨(R u87 Z1071 87),(R (R Z5275 u62 62) u126 126),(R u87 Z1071 87),(R u87 Z1071 87)⟩,⟨Z1837,(R Z6698 u64 64),Z1837,Z1837⟩,⟨(R u49 Z2532 49),(R Z7389 u16 16),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z194,Z3763,Z194,Z194⟩,⟨(R u87 Z1231 87),Z5701,(R u87 Z1231 87),(R u87 Z1231 87)⟩,⟨Z2026,Z6863,Z2026,Z2026⟩,⟨Z2757,(R Z7485 u64 64),Z2757,Z2757⟩⟩,⟨⟨(R u107 Z551 107),(R (R Z4362 u62 62) u126 126),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1411,Z5813,Z1411,Z1411⟩,⟨(R u43 Z2210 43),Z7200,(R u43 Z2210 43),(R u43 Z2210 43)⟩,⟨Z2882,Z7639,Z2882,Z2882⟩⟩,⟨⟨(R u78 Z806 78),Z4929,(R u78 Z806 78),(R u78 Z806 78)⟩,⟨(R u87 Z1612 87),Z6304,(R u87 Z1612 87),(R u87 Z1612 87)⟩,⟨(R u109 Z2326 109),(R Z7316 u16 16),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R u109 Z3151 109),(R Z7737 u94 94),(R u109 Z3151 109),(R u109 Z3151 109)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3547,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1110,(R (R Z5308 u62 62) u126 126),Z1110,Z1110⟩,⟨Z1876,(R Z6771 u16 16),Z1876,Z1876⟩,⟨(R u49 Z2590 49),Z7419,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z300,Z3818,Z300,Z300⟩,⟨(R Z1302 u90 90),Z5731,(R Z1302 u90 90),(R Z1302 u90 90)⟩,⟨Z2054,(R (R Z7059 u16 16) u94 94),Z2054,Z2054⟩,⟨Z2795,(R Z7536 u94 94),Z2795,Z2795⟩⟩,⟨⟨Z597,Z4520,Z597,Z597⟩,⟨(R u124 (R u84 Z1459 84) 124),Z5849,(R u124 (R u84 Z1459 84) 124),(R u124 (R u84 Z1459 84) 124)⟩,⟨(R u107 Z2234 107),(R Z7237 u64 64),(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R u113 Z2930 113),Z7662,(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩,⟨⟨(R u84 Z921 84),Z5006,(R u84 Z921 84),(R u84 Z921 84)⟩,⟨(R (R Z1649 u16 16) u64 64),Z6406,(R (R Z1649 u16 16) u64 64),(R (R Z1649 u16 16) u64 64)⟩,⟨(R u45 (R u43 Z2395 43) 45),(R Z7335 u16 16),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,⟨Z3258,(R Z7771 u94 94),Z3258,Z3258⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3618,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u87 Z1177 87),(R (R Z5492 u62 62) u126 126),(R u87 Z1177 87),(R u87 Z1177 87)⟩,⟨(R u109 Z1930 109),Z6800,(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R (R Z2654 u20 20) u60 60),Z7438,(R (R Z2654 u20 20) u60 60),(R (R Z2654 u20 20) u60 60)⟩⟩,⟨⟨(R u8 Z363 8),Z3881,(R u8 Z363 8),(R u8 Z363 8)⟩,⟨(R u26 Z1320 26),Z5757,(R u26 Z1320 26),(R u26 Z1320 26)⟩,⟨Z2076,Z7114,Z2076,Z2076⟩,⟨(R u87 Z2832 87),(R Z7577 u64 64),(R u87 Z2832 87),(R u87 Z2832 87)⟩⟩,⟨⟨(R u45 Z633 45),Z4592,(R u45 Z633 45),(R u45 Z633 45)⟩,⟨(R Z1515 u94 94),(R Z5996 u94 94),(R Z1515 u94 94),(R Z1515 u94 94)⟩,⟨(R u107 Z2270 107),(R Z7259 u94 94),(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨(R u107 Z3037 107),(R Z7681 u64 64),(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨(R u84 Z1016 84),Z5032,(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨(R Z1677 u94 94),Z6474,(R Z1677 u94 94),(R Z1677 u94 94)⟩,⟨Z2482,(R (R Z7353 u16 16) u94 94),Z2482,Z2482⟩,⟨Z3320,(R Z7788 u94 94),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3684,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u87 Z1193 87),Z5665,(R u87 Z1193 87),(R u87 Z1193 87)⟩,⟨(R u70 Z1984 70),(R Z6830 u94 94),(R u70 Z1984 70),(R u70 Z1984 70)⟩,⟨(R u49 Z2688 49),Z7464,(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨(R u26 Z475 26),Z4206,(R u26 Z475 26),(R u26 Z475 26)⟩,⟨Z1371,Z5782,Z1371,Z1371⟩,⟨(R u109 (R u107 Z2129 107) 109),(R Z7173 u16 16),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨(R Z2866 u64 64),Z7608,(R Z2866 u64 64),(R Z2866 u64 64)⟩⟩,⟨⟨(R u78 (R u70 Z715 70) 78),Z4676,(R u78 (R u70 Z715 70) 78),(R u78 (R u70 Z715 70) 78)⟩,⟨Z1585,(R (R Z6258 u16 16) u94 94),Z1585,Z1585⟩,⟨(R u45 Z2309 45),(R Z7295 u16 16),(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨(R u124 Z3097 124),(R Z7701 u94 94),(R u124 Z3097 124),(R u124 Z3097 124)⟩⟩,⟨⟨(R u84 Z1032 84),Z5249,(R u84 Z1032 84),(R u84 Z1032 84)⟩,⟨Z1773,(R (R Z6598 u64 64) u94 94),Z1773,Z1773⟩,⟨(R u113 Z2513 113),(R Z7371 u16 16),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3399,(R Z7811 u64 64),Z3399,Z3399⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3501,(R Z7850 u64 64),(R u65 Z19 65)⟩,⟨(R u87 Z1082 87),(R (R Z5283 u62 62) u126 126),(R u87 Z1082 87),(R u87 Z1082 87)⟩,⟨Z1853,Z6735,Z1853,Z1853⟩,⟨(R u113 Z2552 113),(R Z7395 u16 16),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R u70 (R u65 Z226 65) 70),Z3769,(R u70 (R u65 Z226 65) 70),(R u70 (R u65 Z226 65) 70)⟩,⟨(R u84 Z1238 84),Z5710,(R u84 Z1238 84),(R u84 Z1238 84)⟩,⟨Z2038,Z6870,Z2038,Z2038⟩,⟨Z2770,(R Z7492 u94 94),Z2770,Z2770⟩⟩,⟨⟨(R u107 Z558 107),Z4474,(R u107 Z558 107),(R u107 Z558 107)⟩,⟨(R u26 Z1416 26),(R (R Z5821 u62 62) u126 126),(R u26 Z1416 26),(R u26 Z1416 26)⟩,⟨(R u43 Z2221 43),Z7215,(R u43 Z2221 43),(R u43 Z2221 43)⟩,⟨Z2887,Z7647,Z2887,Z2887⟩⟩,⟨⟨(R u78 Z816 78),(R (R Z4935 u62 62) u126 126),(R u78 Z816 78),(R u78 Z816 78)⟩,⟨(R u87 Z1616 87),Z6326,(R u87 Z1616 87),(R u87 Z1616 87)⟩,⟨(R u45 Z2330 45),(R Z7322 u16 16),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R Z3234 u64 64),Z7742,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3575,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u70 Z1124 70),(R (R Z5452 u62 62) u126 126),(R u70 Z1124 70),(R u70 Z1124 70)⟩,⟨Z1884,(R Z6775 u16 16),Z1884,Z1884⟩,⟨(R u113 Z2612 113),(R Z7425 u94 94),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R u8 Z309 8),Z3826,(R u8 Z309 8),(R u8 Z309 8)⟩,⟨(R u26 Z1308 26),Z5737,(R u26 Z1308 26),(R u26 Z1308 26)⟩,⟨(R u8 Z2058 8),(R Z7065 u16 16),(R u8 Z2058 8),(R u8 Z2058 8)⟩,⟨(R Z2810 u23 23),Z7557,(R Z2810 u23 23),(R Z2810 u23 23)⟩⟩,⟨⟨Z605,(R (R Z4548 u62 62) u126 126),Z605,Z605⟩,⟨Z1471,(R (R Z5858 u62 62) u126 126),Z1471,Z1471⟩,⟨(R u107 Z2238 107),Z7242,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨Z2946,Z7667,Z2946,Z2946⟩⟩,⟨⟨Z936,Z5012,Z936,Z936⟩,⟨Z1658,Z6422,Z1658,Z1658⟩,⟨(R u109 (R u107 Z2421 107) 109),(R Z7339 u16 16),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,⟨Z3263,(R Z7776 u94 94),Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3633,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u87 Z1181 87),(R (R Z5504 u62 62) u126 126),(R u87 Z1181 87),(R u87 Z1181 87)⟩,⟨Z1955,Z6811,Z1955,Z1955⟩,⟨(R u124 (R u84 Z2663 84) 124),Z7447,(R u124 (R u84 Z2663 84) 124),(R u124 (R u84 Z2663 84) 124)⟩⟩,⟨⟨(R (R u8 (R Z377 u6 6) 8) u16 16),Z3885,(R (R u8 (R Z377 u6 6) 8) u16 16),(R (R u8 (R Z377 u6 6) 8) u16 16)⟩,⟨(R u26 Z1324 26),Z5764,(R u26 Z1324 26),(R u26 Z1324 26)⟩,⟨Z2081,(R Z7139 u94 94),Z2081,Z2081⟩,⟨Z2841,Z7586,Z2841,Z2841⟩⟩,⟨⟨(R u109 (R u78 Z653 78) 109),(R (R Z4614 u62 62) u126 126),(R u109 (R u78 Z653 78) 109),(R u109 (R u78 Z653 78) 109)⟩,⟨Z1521,(R Z6108 u16 16),Z1521,Z1521⟩,⟨(R u124 (R u107 Z2274 107) 124),(R (R Z7264 u64 64) u94 94),(R u124 (R u107 Z2274 107) 124),(R u124 (R u107 Z2274 107) 124)⟩,⟨(R u107 Z3045 107),(R Z7686 u64 64),(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩,⟨⟨(R u84 Z1020 84),(R (R Z5040 u62 62) u126 126),(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨(R u113 (R u65 Z1720 65) 113),Z6482,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u49 Z2490 49),(R Z7358 u16 16),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3328,(R Z7792 u94 94),Z3328,Z3328⟩⟩⟩,⟨⟨⟨Z141,Z3716,Z141,Z141⟩,⟨(R u87 Z1197 87),Z5671,(R u87 Z1197 87),(R u87 Z1197 87)⟩,⟨(R u70 Z1988 70),(R Z6847 u64 64),(R u70 Z1988 70),(R u70 Z1988 70)⟩,⟨(R u113 Z2712 113),Z7469,(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨(R u78 Z498 78),Z4216,(R u78 Z498 78),(R u78 Z498 78)⟩,⟨Z1383,Z5789,Z1383,Z1383⟩,⟨Z2155,(R (R Z7179 u16 16) u94 94),Z2155,Z2155⟩,⟨Z2870,(R Z7617 u64 64),Z2870,Z2870⟩⟩,⟨⟨(R Z747 u16 16),Z4696,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u87 Z1600 87),(R Z6272 u16 16),(R u87 Z1600 87),(R u87 Z1600 87)⟩,⟨(R u109 Z2313 109),(R Z7299 u16 16),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R u124 Z3101 124),Z7708,(R u124 Z3101 124),(R u124 Z3101 124)⟩⟩,⟨⟨(R u84 Z1036 84),Z5258,(R u84 Z1036 84),(R u84 Z1036 84)⟩,⟨Z1780,Z6638,Z1780,Z1780⟩,⟨(R u113 Z2517 113),(R Z7375 u16 16),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3436,Z7819,Z3436,Z3436⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3519,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1096,Z5294,Z1096,Z1096⟩,⟨Z1862,Z6752,Z1862,Z1862⟩,⟨(R u113 Z2556 113),Z7407,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R u65 Z237 65),Z3795,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u26 Z1255 26),Z5716,(R u26 Z1255 26),(R u26 Z1255 26)⟩,⟨Z2046,Z6874,Z2046,Z2046⟩,⟨Z2779,(R Z7511 u64 64),Z2779,Z2779⟩⟩,⟨⟨(R Z586 u16 16),Z4496,(R Z586 u16 16),(R Z586 u16 16)⟩,⟨Z1445,(R (R Z5833 u62 62) u126 126),Z1445,Z1445⟩,⟨(R u43 Z2225 43),Z7223,(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨Z2891,(R Z7653 u94 94),Z2891,Z2891⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4991,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1625,(R Z6346 u64 64),Z1625,Z1625⟩,⟨(R u109 Z2357 109),(R Z7326 u16 16),(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3238,Z7754,Z3238,Z3238⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3591,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u70 Z1131 70),Z5474,(R u70 Z1131 70),(R u70 Z1131 70)⟩,⟨Z1888,Z6781,Z1888,Z1888⟩,⟨(R u113 Z2617 113),Z7429,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u87 Z342 87),Z3832,(R u87 Z342 87),(R u87 Z342 87)⟩,⟨(R u26 Z1312 26),Z5743,(R u26 Z1312 26),(R u26 Z1312 26)⟩,⟨(R u8 Z2062 8),Z7078,(R u8 Z2062 8),(R u8 Z2062 8)⟩,⟨Z2818,(R Z7569 u94 94),Z2818,Z2818⟩⟩,⟨⟨Z612,Z4560,Z612,Z612⟩,⟨Z1504,Z5865,Z1504,Z1504⟩,⟨Z2242,(R Z7248 u94 94),Z2242,Z2242⟩,⟨(R (R Z2997 u90 90) u126 126),Z7673,(R (R Z2997 u90 90) u126 126),(R (R Z2997 u90 90) u126 126)⟩⟩,⟨⟨(R Z960 u20 20),Z5016,(R Z960 u20 20),(R Z960 u20 20)⟩,⟨Z1668,(R Z6446 u64 64),Z1668,Z1668⟩,⟨(R (R Z2458 u16 16) u64 64),(R Z7343 u16 16),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨Z3298,(R Z7780 u94 94),Z3298,Z3298⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3653,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u87 Z1185 87),Z5655,(R u87 Z1185 87),(R u87 Z1185 87)⟩,⟨(R Z1967 u6 6),(R Z6817 u64 64),(R Z1967 u6 6),(R Z1967 u6 6)⟩,⟨(R u124 Z2668 124),(R Z7453 u94 94),(R u124 Z2668 124),(R u124 Z2668 124)⟩⟩,⟨⟨(R u65 Z434 65),Z4076,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u26 Z1330 26),Z5769,(R u26 Z1330 26),(R u26 Z1330 26)⟩,⟨Z2089,(R (R Z7144 u64 64) u94 94),Z2089,Z2089⟩,⟨Z2847,(R Z7597 u94 94),Z2847,Z2847⟩⟩,⟨⟨(R u109 Z660 109),Z4636,(R u109 Z660 109),(R u109 Z660 109)⟩,⟨Z1572,(R Z6198 u94 94),Z1572,Z1572⟩,⟨(R u124 (R u107 Z2278 107) 124),Z7281,(R u124 (R u107 Z2278 107) 124),(R u124 (R u107 Z2278 107) 124)⟩,⟨(R u124 Z3085 124),Z7690,(R u124 Z3085 124),(R u124 Z3085 124)⟩⟩,⟨⟨(R u84 Z1024 84),Z5047,(R u84 Z1024 84),(R u84 Z1024 84)⟩,⟨Z1754,(R Z6574 u94 94),Z1754,Z1754⟩,⟨(R u49 Z2505 49),(R (R Z7363 u16 16) u94 94),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3353,Z7797,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R Z165 u20 20),Z3722,(R Z165 u20 20),(R Z165 u20 20)⟩,⟨Z1201,Z5682,Z1201,Z1201⟩,⟨Z2006,(R Z6851 u94 94),Z2006,Z2006⟩,⟨(R u113 Z2719 113),Z7475,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z512,Z4236,Z512,Z512⟩,⟨Z1388,Z5798,Z1388,Z1388⟩,⟨Z2178,(R (R Z7187 u16 16) u64 64),Z2178,Z2178⟩,⟨Z2874,Z7623,Z2874,Z2874⟩⟩,⟨⟨Z756,(R (R Z4714 u62 62) u126 126),Z756,Z756⟩,⟨Z1604,(R Z6280 u16 16),Z1604,Z1604⟩,⟨(R u109 Z2317 109),(R Z7303 u16 16),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3105,(R Z7722 u64 64),Z3105,Z3105⟩⟩,⟨⟨(R u84 Z1040 84),Z5264,(R u84 Z1040 84),(R u84 Z1040 84)⟩,⟨(R u43 Z1789 43),Z6662,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u113 Z2521 113),(R Z7381 u16 16),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3462,Z7833,Z3462,Z3462⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3528,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1102,(R (R Z5301 u62 62) u126 126),Z1102,Z1102⟩,⟨Z1867,(R Z6766 u16 16),Z1867,Z1867⟩,⟨Z2575,(R Z7414 u94 94),Z2575,Z2575⟩⟩,⟨⟨(R u78 (R u70 Z290 70) 78),Z3811,(R u78 (R u70 Z290 70) 78),(R u78 (R u70 Z290 70) 78)⟩,⟨Z1293,Z5724,Z1293,Z1293⟩,⟨Z2050,(R Z7053 u16 16),Z2050,Z2050⟩,⟨(R Z2784 u126 126),(R Z7532 u94 94),(R Z2784 u126 126),(R Z2784 u126 126)⟩⟩,⟨⟨(R Z590 u16 16),Z4512,(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R u124 Z1449 124),Z5842,(R u124 Z1449 124),(R u124 Z1449 124)⟩,⟨(R u107 Z2229 107),(R Z7229 u94 94),(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨Z2916,(R Z7657 u94 94),Z2916,Z2916⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z5000 u62 62) u126 126),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1636,(R Z6366 u94 94),Z1636,Z1636⟩,⟨(R u109 (R u78 Z2364 78) 109),(R (R Z7331 u16 16) u64 64),(R u109 (R u78 Z2364 78) 109),(R u109 (R u78 Z2364 78) 109)⟩,⟨Z3248,Z7764,Z3248,Z3248⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3614,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u70 Z1140 70),Z5483,(R u70 Z1140 70),(R u70 Z1140 70)⟩,⟨(R u45 Z1899 45),Z6788,(R u45 Z1899 45),(R u45 Z1899 45)⟩,⟨(R (R Z2650 u20 20) u60 60),(R Z7433 u64 64),(R (R Z2650 u20 20) u60 60),(R (R Z2650 u20 20) u60 60)⟩⟩,⟨⟨(R u87 Z346 87),Z3866,(R u87 Z346 87),(R u87 Z346 87)⟩,⟨(R u26 Z1316 26),(R (R Z5752 u62 62) u126 126),(R u26 Z1316 26),(R u26 Z1316 26)⟩,⟨Z2066,(R Z7098 u94 94),Z2066,Z2066⟩,⟨(R u87 Z2822 87),Z7573,(R u87 Z2822 87),(R u87 Z2822 87)⟩⟩,⟨⟨Z616,(R (R Z4582 u62 62) u126 126),Z616,Z616⟩,⟨Z1509,Z5978,Z1509,Z1509⟩,⟨(R u43 Z2247 43),Z7253,(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨(R u124 (R u107 Z3028 107) 124),(R Z7677 u64 64),(R u124 (R u107 Z3028 107) 124),(R u124 (R u107 Z3028 107) 124)⟩⟩,⟨⟨(R u84 Z970 84),(R (R Z5027 u62 62) u126 126),(R u84 Z970 84),(R u84 Z970 84)⟩,⟨(R Z1672 u94 94),Z6462,(R Z1672 u94 94),(R Z1672 u94 94)⟩,⟨Z2478,(R Z7347 u16 16),Z2478,Z2478⟩,⟨(R u124 Z3309 124),(R Z7784 u94 94),(R u124 Z3309 124),(R u124 Z3309 124)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3679,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u87 Z1189 87),Z5659,(R u87 Z1189 87),(R u87 Z1189 87)⟩,⟨(R u70 Z1976 70),Z6824,(R u70 Z1976 70),(R u70 Z1976 70)⟩,⟨(R u124 (R u84 Z2672 84) 124),(R Z7457 u94 94),(R u124 (R u84 Z2672 84) 124),(R u124 (R u84 Z2672 84) 124)⟩⟩,⟨⟨Z455,(R (R Z4116 u62 62) u126 126),Z455,Z455⟩,⟨Z1363,Z5774,Z1363,Z1363⟩,⟨(R Z2099 u72 72),Z7159,(R Z2099 u72 72),(R Z2099 u72 72)⟩,⟨Z2856,(R Z7601 u94 94),Z2856,Z2856⟩⟩,⟨⟨(R u78 (R u70 Z702 70) 78),Z4658,(R u78 (R u70 Z702 70) 78),(R u78 (R u70 Z702 70) 78)⟩,⟨Z1578,(R Z6246 u16 16),Z1578,Z1578⟩,⟨(R u45 Z2304 45),(R Z7289 u64 64),(R u45 Z2304 45),(R u45 Z2304 45)⟩,⟨(R u124 Z3093 124),(R Z7697 u94 94),(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩,⟨⟨(R u84 Z1028 84),(R (R Z5056 u62 62) u126 126),(R u84 Z1028 84),(R u84 Z1028 84)⟩,⟨Z1769,(R Z6584 u94 94),Z1769,Z1769⟩,⟨(R u113 Z2509 113),(R (R Z7367 u16 16) u94 94),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3392,Z7806,Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u84 Z181 84),Z3759,(R u84 Z181 84),(R u84 Z181 84)⟩,⟨(R u8 Z1221 8),Z5692,(R u8 Z1221 8),(R u8 Z1221 8)⟩,⟨Z2021,(R (R Z6855 u64 64) u94 94),Z2021,Z2021⟩,⟨Z2731,Z7479,Z2731,Z2731⟩⟩,⟨⟨(R u107 Z542 107),Z4250,(R u107 Z542 107),(R u107 Z542 107)⟩,⟨Z1407,Z5806,Z1407,Z1407⟩,⟨Z2203,(R Z7193 u94 94),Z2203,Z2203⟩,⟨Z2878,(R Z7629 u64 64),Z2878,Z2878⟩⟩,⟨⟨Z774,(R (R Z4732 u62 62) u126 126),Z774,Z774⟩,⟨Z1608,(R (R Z6292 u16 16) u64 64),Z1608,Z1608⟩,⟨(R u109 Z2322 109),(R Z7308 u16 16),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R u109 Z3143 109),(R Z7733 u94 94),(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩,⟨⟨(R Z1064 u23 23),Z5269,(R Z1064 u23 23),(R Z1064 u23 23)⟩,⟨(R u107 Z1827 107),Z6678,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u49 Z2526 49),(R Z7385 u16 16),(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3467,Z7837,Z3467,Z3467⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3496,Z7843,(R u1 Z11 1)⟩,⟨(R u87 Z1072 87),Z5276,(R u87 Z1072 87),(R u87 Z1072 87)⟩,⟨Z1849,(R Z6700 u64 64),Z1849,Z1849⟩,⟨(R u113 Z2549 113),(R (R Z7391 u16 16) u64 64),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R u1 Z206 1),Z3764,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R u87 (R u84 Z1232 84) 87),(R (R Z5703 u62 62) u126 126),(R u87 (R u84 Z1232 84) 87),(R u87 (R u84 Z1232 84) 87)⟩,⟨Z2028,Z6865,Z2028,Z2028⟩,⟨(R Z2759 u62 62),(R Z7487 u64 64),(R Z2759 u62 62),(R Z2759 u62 62)⟩⟩,⟨⟨(R u107 Z554 107),(R (R Z4364 u62 62) u126 126),(R u107 Z554 107),(R u107 Z554 107)⟩,⟨Z1412,(R (R Z5816 u62 62) u126 126),Z1412,Z1412⟩,⟨(R u43 Z2212 43),(R Z7201 u64 64),(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨Z2883,(R Z7643 u94 94),Z2883,Z2883⟩⟩,⟨⟨(R u78 Z807 78),Z4931,(R u78 Z807 78),(R u78 Z807 78)⟩,⟨(R u87 Z1613 87),Z6306,(R u87 Z1613 87),(R u87 Z1613 87)⟩,⟨(R u109 Z2327 109),(R (R Z7319 u16 16) u64 64),(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨(R Z3153 u126 126),(R Z7738 u94 94),(R Z3153 u126 126),(R Z3153 u126 126)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3551,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1113,Z5309,Z1113,Z1113⟩,⟨Z1878,(R Z6772 u16 16),Z1878,Z1878⟩,⟨(R u49 Z2591 49),Z7420,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R u8 Z304 8),Z3820,(R u8 Z304 8),(R u8 Z304 8)⟩,⟨(R Z1304 u90 90),Z5732,(R Z1304 u90 90),(R Z1304 u90 90)⟩,⟨Z2055,(R Z7062 u16 16),Z2055,Z2055⟩,⟨Z2804,(R Z7537 u94 94),Z2804,Z2804⟩⟩,⟨⟨Z599,Z4538,Z599,Z599⟩,⟨Z1466,(R (R Z5852 u62 62) u126 126),Z1466,Z1466⟩,⟨(R u107 Z2235 107),Z7238,(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨(R u113 Z2934 113),Z7663,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u84 Z922 84),Z5007,(R u84 Z922 84),(R u84 Z922 84)⟩,⟨(R (R Z1650 u16 16) u64 64),Z6410,(R (R Z1650 u16 16) u64 64),(R (R Z1650 u16 16) u64 64)⟩,⟨(R u109 (R u107 Z2409 107) 109),(R Z7336 u16 16),(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,⟨Z3260,(R Z7772 u94 94),Z3260,Z3260⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3619,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u87 Z1178 87),Z5494,(R u87 Z1178 87),(R u87 Z1178 87)⟩,⟨(R u109 Z1931 109),Z6802,(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R u124 Z2659 124),Z7442,(R u124 Z2659 124),(R u124 Z2659 124)⟩⟩,⟨⟨(R u8 Z372 8),Z3882,(R u8 Z372 8),(R u8 Z372 8)⟩,⟨(R u26 Z1321 26),(R (R Z5759 u62 62) u126 126),(R u26 Z1321 26),(R u26 Z1321 26)⟩,⟨Z2077,(R Z7117 u64 64),Z2077,Z2077⟩,⟨(R u87 Z2833 87),Z7578,(R u87 Z2833 87),(R u87 Z2833 87)⟩⟩,⟨⟨(R u45 Z634 45),Z4600,(R u45 Z634 45),(R u45 Z634 45)⟩,⟨(R Z1516 u94 94),Z6014,(R Z1516 u94 94),(R Z1516 u94 94)⟩,⟨(R u124 (R u107 Z2271 107) 124),(R Z7260 u94 94),(R u124 (R u107 Z2271 107) 124),(R u124 (R u107 Z2271 107) 124)⟩,⟨(R u107 Z3041 107),Z7682,(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨(R u84 Z1017 84),(R (R Z5034 u62 62) u126 126),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1678,Z6476,Z1678,Z1678⟩,⟨Z2483,(R Z7354 u16 16),Z2483,Z2483⟩,⟨Z3322,(R Z7789 u94 94),Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3688,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u87 Z1194 87),Z5666,(R u87 Z1194 87),(R u87 Z1194 87)⟩,⟨(R u70 Z1985 70),Z6833,(R u70 Z1985 70),(R u70 Z1985 70)⟩,⟨(R u49 Z2694 49),Z7466,(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨(R u78 Z486 78),Z4208,(R u78 Z486 78),(R u78 Z486 78)⟩,⟨Z1377,(R (R Z5784 u62 62) u126 126),Z1377,Z1377⟩,⟨(R u109 (R u107 Z2139 107) 109),(R Z7176 u16 16),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨Z2867,Z7612,Z2867,Z2867⟩⟩,⟨⟨(R (R u78 Z720 78) u94 94),(R (R Z4686 u62 62) u126 126),(R (R u78 Z720 78) u94 94),(R (R u78 Z720 78) u94 94)⟩,⟨Z1588,(R (R Z6260 u16 16) u94 94),Z1588,Z1588⟩,⟨(R u45 Z2310 45),(R Z7296 u16 16),(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨(R u124 Z3098 124),(R Z7703 u94 94),(R u124 Z3098 124),(R u124 Z3098 124)⟩⟩,⟨⟨(R u84 Z1033 84),Z5253,(R u84 Z1033 84),(R u84 Z1033 84)⟩,⟨Z1774,(R (R Z6599 u64 64) u94 94),Z1774,Z1774⟩,⟨(R u113 Z2514 113),(R Z7372 u16 16),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3432,Z7812,Z3432,Z3432⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3505,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u87 Z1083 87),Z5285,(R u87 Z1083 87),(R u87 Z1083 87)⟩,⟨Z1856,(R Z6739 u94 94),Z1856,Z1856⟩,⟨(R u113 Z2553 113),(R (R Z7396 u16 16) u64 64),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R u70 (R u65 Z227 65) 70),Z3774,(R u70 (R u65 Z227 65) 70),(R u70 (R u65 Z227 65) 70)⟩,⟨(R u84 Z1240 84),Z5712,(R u84 Z1240 84),(R u84 Z1240 84)⟩,⟨Z2041,Z6871,Z2041,Z2041⟩,⟨Z2772,(R Z7503 u94 94),Z2772,Z2772⟩⟩,⟨⟨Z559,Z4476,Z559,Z559⟩,⟨Z1419,(R (R Z5826 u62 62) u126 126),Z1419,Z1419⟩,⟨(R u43 Z2222 43),Z7216,(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨Z2888,Z7648,Z2888,Z2888⟩⟩,⟨⟨(R u78 Z819 78),Z4960,(R u78 Z819 78),(R u78 Z819 78)⟩,⟨Z1617,Z6328,Z1617,Z1617⟩,⟨(R u45 Z2331 45),(R (R Z7323 u16 16) u94 94),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R Z3235 u64 64),(R Z7747 u64 64),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3578,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1125,(R (R Z5462 u62 62) u126 126),Z1125,Z1125⟩,⟨Z1885,(R Z6777 u16 16),Z1885,Z1885⟩,⟨(R u113 Z2613 113),Z7426,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R Z326 u23 23),Z3829,(R Z326 u23 23),(R Z326 u23 23)⟩,⟨(R u26 Z1309 26),Z5739,(R u26 Z1309 26),(R u26 Z1309 26)⟩,⟨(R u8 Z2059 8),(R (R Z7067 u16 16) u64 64),(R u8 Z2059 8),(R u8 Z2059 8)⟩,⟨Z2815,(R Z7560 u64 64),Z2815,Z2815⟩⟩,⟨⟨Z608,Z4550,Z608,Z608⟩,⟨Z1477,Z5859,Z1477,Z1477⟩,⟨(R u107 Z2239 107),Z7244,(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R u26 Z2956 26),Z7668,(R u26 Z2956 26),(R u26 Z2956 26)⟩⟩,⟨⟨(R (R Z957 u20 20) u23 23),Z5013,(R (R Z957 u20 20) u23 23),(R (R Z957 u20 20) u23 23)⟩,⟨Z1659,Z6430,Z1659,Z1659⟩,⟨Z2435,(R Z7340 u16 16),Z2435,Z2435⟩,⟨(R u124 Z3295 124),(R Z7777 u94 94),(R u124 Z3295 124),(R u124 Z3295 124)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3639,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u87 Z1182 87),(R (R Z5508 u62 62) u126 126),(R u87 Z1182 87),(R u87 Z1182 87)⟩,⟨Z1964,Z6812,Z1964,Z1964⟩,⟨(R u84 Z2664 84),Z7449,(R u84 Z2664 84),(R u84 Z2664 84)⟩⟩,⟨⟨(R (R u8 Z378 8) u16 16),Z3886,(R (R u8 Z378 8) u16 16),(R (R u8 Z378 8) u16 16)⟩,⟨(R u26 Z1325 26),(R (R Z5766 u62 62) u126 126),(R u26 Z1325 26),(R u26 Z1325 26)⟩,⟨Z2083,(R Z7140 u94 94),Z2083,Z2083⟩,⟨Z2843,(R Z7588 u94 94),Z2843,Z2843⟩⟩,⟨⟨(R u109 (R u78 Z654 78) 109),(R (R Z4616 u62 62) u126 126),(R u109 (R u78 Z654 78) 109),(R u109 (R u78 Z654 78) 109)⟩,⟨(R u26 Z1524 26),Z6174,(R u26 Z1524 26),(R u26 Z1524 26)⟩,⟨(R u107 Z2275 107),(R Z7271 u64 64),(R u107 Z2275 107),(R u107 Z2275 107)⟩,⟨(R u124 Z3079 124),(R Z7687 u64 64),(R u124 Z3079 124),(R u124 Z3079 124)⟩⟩,⟨⟨(R u84 Z1021 84),Z5041,(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨(R u113 (R u65 Z1723 65) 113),(R Z6490 u64 64),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u49 Z2491 49),(R Z7360 u16 16),(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3339,(R (R Z7793 u64 64) u94 94),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u8 Z148 8),Z3718,(R u8 Z148 8),(R u8 Z148 8)⟩,⟨(R u87 Z1198 87),Z5675,(R u87 Z1198 87),(R u87 Z1198 87)⟩,⟨(R u70 Z1989 70),(R Z6848 u94 94),(R u70 Z1989 70),(R u70 Z1989 70)⟩,⟨(R u113 Z2713 113),Z7470,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z500,Z4218,Z500,Z500⟩,⟨Z1384,Z5791,Z1384,Z1384⟩,⟨Z2175,(R Z7180 u16 16),Z2175,Z2175⟩,⟨Z2871,Z7618,Z2871,Z2871⟩⟩,⟨⟨(R Z748 u16 16),(R (R Z4702 u62 62) u126 126),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1601,(R Z6274 u16 16),Z1601,Z1601⟩,⟨(R u109 Z2314 109),(R Z7300 u16 16),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R u124 Z3102 124),Z7710,(R u124 Z3102 124),(R u124 Z3102 124)⟩⟩,⟨⟨(R u84 Z1037 84),Z5259,(R u84 Z1037 84),(R u84 Z1037 84)⟩,⟨Z1781,(R Z6650 u64 64),Z1781,Z1781⟩,⟨(R u113 Z2518 113),(R (R Z7376 u16 16) u64 64),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3437,(R Z7822 u64 64),Z3437,Z3437⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3521,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1097,(R (R Z5296 u62 62) u126 126),Z1097,Z1097⟩,⟨Z1863,(R Z6755 u94 94),Z1863,Z1863⟩,⟨(R u113 Z2557 113),(R Z7410 u64 64),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R u65 Z239 65),Z3799,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u26 Z1258 26),Z5718,(R u26 Z1258 26),(R u26 Z1258 26)⟩,⟨Z2047,(R Z6877 u64 64),Z2047,Z2047⟩,⟨(R Z2781 u126 126),(R Z7513 u94 94),(R Z2781 u126 126),(R Z2781 u126 126)⟩⟩,⟨⟨(R Z587 u16 16),(R (R Z4506 u62 62) u126 126),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨(R u124 Z1446 124),Z5834,(R u124 Z1446 124),(R u124 Z1446 124)⟩,⟨(R u107 Z2226 107),Z7225,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z2892,(R Z7654 u94 94),Z2892,Z2892⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4992,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1626,(R Z6348 u64 64),Z1626,Z1626⟩,⟨(R u109 (R u78 Z2359 78) 109),(R Z7327 u16 16),(R u109 (R u78 Z2359 78) 109),(R u109 (R u78 Z2359 78) 109)⟩,⟨Z3239,Z7755,Z3239,Z3239⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3595,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨(R u70 Z1133 70),Z5476,(R u70 Z1133 70),(R u70 Z1133 70)⟩,⟨Z1889,(R Z6784 u94 94),Z1889,Z1889⟩,⟨Z2626,Z7430,Z2626,Z2626⟩⟩,⟨⟨(R u87 Z343 87),Z3835,(R u87 Z343 87),(R u87 Z343 87)⟩,⟨(R u26 Z1313 26),(R (R Z5745 u62 62) u126 126),(R u26 Z1313 26),(R u26 Z1313 26)⟩,⟨Z2063,(R Z7081 u64 64),Z2063,Z2063⟩,⟨Z2819,Z7570,Z2819,Z2819⟩⟩,⟨⟨Z613,Z4568,Z613,Z613⟩,⟨Z1505,(R (R Z5868 u62 62) u126 126),Z1505,Z1505⟩,⟨(R u43 Z2243 43),Z7249,(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨Z2999,Z7674,Z2999,Z2999⟩⟩,⟨⟨(R u87 (R u84 Z967 84) 87),(R (R Z5019 u62 62) u126 126),(R u87 (R u84 Z967 84) 87),(R u87 (R u84 Z967 84) 87)⟩,⟨Z1669,(R Z6448 u64 64),Z1669,Z1669⟩,⟨(R (R Z2459 u16 16) u64 64),(R (R Z7344 u16 16) u94 94),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨Z3299,(R (R Z7781 u64 64) u94 94),Z3299,Z3299⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3654,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u87 Z1186 87),Z5656,(R u87 Z1186 87),(R u87 Z1186 87)⟩,⟨(R Z1969 u6 6),(R Z6820 u94 94),(R Z1969 u6 6),(R Z1969 u6 6)⟩,⟨(R u124 (R u84 Z2669 84) 124),(R Z7454 u94 94),(R u124 (R u84 Z2669 84) 124),(R u124 (R u84 Z2669 84) 124)⟩⟩,⟨⟨(R u65 Z440 65),Z4080,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1360,Z5770,Z1360,Z1360⟩,⟨Z2092,Z7152,Z2092,Z2092⟩,⟨Z2850,(R Z7598 u94 94),Z2850,Z2850⟩⟩,⟨⟨(R u109 Z663 109),(R (R Z4642 u62 62) u126 126),(R u109 Z663 109),(R u109 Z663 109)⟩,⟨Z1573,(R Z6234 u16 16),Z1573,Z1573⟩,⟨(R u45 Z2299 45),(R Z7282 u64 64),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u124 Z3089 124),Z7693,(R u124 Z3089 124),(R u124 Z3089 124)⟩⟩,⟨⟨(R u84 Z1025 84),(R (R Z5049 u62 62) u126 126),(R u84 Z1025 84),(R u84 Z1025 84)⟩,⟨Z1755,(R Z6578 u94 94),Z1755,Z1755⟩,⟨(R u113 Z2506 113),(R (R Z7364 u16 16) u94 94),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3357,Z7798,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u84 Z175 84),Z3735,(R u84 Z175 84),(R u84 Z175 84)⟩,⟨(R u8 Z1215 8),(R (R Z5685 u62 62) u126 126),(R u8 Z1215 8),(R u8 Z1215 8)⟩,⟨Z2017,(R Z6852 u94 94),Z2017,Z2017⟩,⟨(R u113 Z2720 113),Z7476,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u43 Z519 43),Z4240,(R u43 Z519 43),(R u43 Z519 43)⟩,⟨Z1389,(R (R Z5800 u62 62) u126 126),Z1389,Z1389⟩,⟨Z2197,Z7190,Z2197,Z2197⟩,⟨Z2875,(R Z7626 u64 64),Z2875,Z2875⟩⟩,⟨⟨Z758,(R (R Z4716 u62 62) u126 126),Z758,Z758⟩,⟨Z1605,(R Z6282 u16 16),Z1605,Z1605⟩,⟨(R u109 Z2319 109),(R Z7304 u16 16),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R u45 Z3117 45),(R Z7726 u64 64),(R u45 Z3117 45),(R u45 Z3117 45)⟩⟩,⟨⟨(R u84 Z1041 84),(R (R Z5266 u62 62) u126 126),(R u84 Z1041 84),(R u84 Z1041 84)⟩,⟨(R u107 Z1815 107),(R Z6670 u64 64),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u49 Z2523 49),(R (R Z7382 u16 16) u64 64),(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3463,Z7834,Z3463,Z3463⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3533,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1104,Z5303,Z1104,Z1104⟩,⟨Z1870,(R Z6767 u16 16),Z1870,Z1870⟩,⟨(R u49 Z2576 49),Z7415,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R u78 (R u70 Z291 70) 78),Z3813,(R u78 (R u70 Z291 70) 78),(R u78 (R u70 Z291 70) 78)⟩,⟨Z1296,Z5725,Z1296,Z1296⟩,⟨Z2051,(R Z7056 u16 16),Z2051,Z2051⟩,⟨(R Z2785 u126 126),(R Z7533 u94 94),(R Z2785 u126 126),(R Z2785 u126 126)⟩⟩,⟨⟨(R Z591 u16 16),Z4514,(R Z591 u16 16),(R Z591 u16 16)⟩,⟨(R u84 Z1456 84),Z5843,(R u84 Z1456 84),(R u84 Z1456 84)⟩,⟨(R u107 Z2230 107),Z7232,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R u113 Z2921 113),(R Z7658 u94 94),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z5001,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R Z1646 u16 16),Z6378,(R Z1646 u16 16),(R Z1646 u16 16)⟩,⟨(R u45 (R u43 Z2383 43) 45),(R Z7332 u16 16),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,⟨Z3250,(R Z7768 u64 64),Z3250,Z3250⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3615,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨(R Z1143 u94 94),Z5484,(R Z1143 u94 94),(R Z1143 u94 94)⟩,⟨(R u109 Z1918 109),Z6789,(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R Z2651 u20 20),Z7434,(R Z2651 u20 20),(R Z2651 u20 20)⟩⟩,⟨⟨(R Z348 u72 72),Z3868,(R Z348 u72 72),(R Z348 u72 72)⟩,⟨(R u26 Z1317 26),Z5754,(R u26 Z1317 26),(R u26 Z1317 26)⟩,⟨(R u8 Z2067 8),Z7103,(R u8 Z2067 8),(R u8 Z2067 8)⟩,⟨(R u87 Z2823 87),Z7574,(R u87 Z2823 87),(R u87 Z2823 87)⟩⟩,⟨⟨Z617,(R (R Z4584 u62 62) u126 126),Z617,Z617⟩,⟨Z1510,Z5982,Z1510,Z1510⟩,⟨(R u43 Z2249 43),Z7255,(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨(R u124 (R u107 Z3031 107) 124),Z7678,(R u124 (R u107 Z3031 107) 124),(R u124 (R u107 Z3031 107) 124)⟩⟩,⟨⟨(R u87 Z979 87),Z5028,(R u87 Z979 87),(R u87 Z979 87)⟩,⟨(R Z1673 u94 94),Z6466,(R Z1673 u94 94),(R Z1673 u94 94)⟩,⟨Z2479,(R Z7350 u16 16),Z2479,Z2479⟩,⟨(R Z3314 u126 126),(R Z7785 u94 94),(R Z3314 u126 126),(R Z3314 u126 126)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3680,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u87 Z1190 87),(R (R Z5661 u62 62) u126 126),(R u87 Z1190 87),(R u87 Z1190 87)⟩,⟨(R u70 Z1979 70),Z6825,(R u70 Z1979 70),(R u70 Z1979 70)⟩,⟨(R u84 Z2673 84),(R Z7458 u94 94),(R u84 Z2673 84),(R u84 Z2673 84)⟩⟩,⟨⟨Z459,Z4118,Z459,Z459⟩,⟨Z1365,(R (R Z5777 u62 62) u126 126),Z1365,Z1365⟩,⟨(R Z2100 u72 72),Z7160,(R Z2100 u72 72),(R Z2100 u72 72)⟩,⟨Z2859,(R Z7602 u94 94),Z2859,Z2859⟩⟩,⟨⟨(R u78 (R u70 Z708 70) 78),Z4660,(R u78 (R u70 Z708 70) 78),(R u78 (R u70 Z708 70) 78)⟩,⟨Z1579,(R Z6248 u16 16),Z1579,Z1579⟩,⟨(R u45 Z2306 45),(R Z7291 u64 64),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R u124 Z3094 124),(R Z7698 u94 94),(R u124 Z3094 124),(R u124 Z3094 124)⟩⟩,⟨⟨(R u84 Z1029 84),(R (R Z5220 u62 62) u126 126),(R u84 Z1029 84),(R u84 Z1029 84)⟩,⟨Z1770,(R Z6586 u94 94),Z1770,Z1770⟩,⟨(R u113 Z2510 113),(R (R Z7368 u16 16) u94 94),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3393,(R Z7807 u64 64),Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R u84 Z183 84),Z3760,(R u84 Z183 84),(R u84 Z183 84)⟩,⟨(R (R Z1223 u20 20) u23 23),Z5693,(R (R Z1223 u20 20) u23 23),(R (R Z1223 u20 20) u23 23)⟩,⟨Z2022,Z6856,Z2022,Z2022⟩,⟨Z2734,(R Z7482 u64 64),Z2734,Z2734⟩⟩,⟨⟨(R u107 Z545 107),Z4252,(R u107 Z545 107),(R u107 Z545 107)⟩,⟨Z1408,Z5807,Z1408,Z1408⟩,⟨Z2204,Z7194,Z2204,Z2204⟩,⟨Z2879,Z7633,Z2879,Z2879⟩⟩,⟨⟨Z775,Z4926,Z775,Z775⟩,⟨(R u87 Z1609 87),Z6298,(R u87 Z1609 87),(R u87 Z1609 87)⟩,⟨(R u109 Z2323 109),(R (R Z7311 u16 16) u94 94),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R u109 Z3145 109),(R Z7734 u94 94),(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩,⟨⟨(R Z1065 u23 23),Z5271,(R Z1065 u23 23),(R Z1065 u23 23)⟩,⟨(R u107 Z1828 107),(R Z6686 u64 64),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u49 Z2528 49),(R Z7386 u16 16),(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3488,Z7838,Z3488,Z3488⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39727 ok39727)
