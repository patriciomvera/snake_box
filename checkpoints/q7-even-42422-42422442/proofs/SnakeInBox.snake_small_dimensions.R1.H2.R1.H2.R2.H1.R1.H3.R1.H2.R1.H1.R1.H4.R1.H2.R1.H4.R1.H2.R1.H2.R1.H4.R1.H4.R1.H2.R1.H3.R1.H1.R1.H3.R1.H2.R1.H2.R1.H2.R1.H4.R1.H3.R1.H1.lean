import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1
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
private def s22945 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 7084387477402337886232) (lf 57349) (lf 57349)) (node (lf 1417261) (lf 140746883989516) (lf 1417261) (lf 1417261)) (lf 134704738771141) (lf 1153058959399813308)) (node (node (lf 1138699) (lf 7600833264370896437278) (lf 1138699) (lf 1138699)) (node (lf 138001394393259) (lf 1098971778305130538) (lf 138001394393259) (lf 138001394393259)) (lf 2056395) (lf 3227941)) (node (node (lf 10403094675) (lf 7822347331036307374138) (lf 10403094675) (lf 10403094675)) (node (lf 112713432342661) (lf 1153049059365027882) (lf 112713432342661) (lf 112713432342661)) (lf 7047258149) (lf 3539297)) (node (node (lf 34636696838159) (lf 14161510448) (lf 34636696838159) (lf 34636696838159)) (node (lf 130305886871693) (lf 8781695128555888640080) (lf 130305886871693) (lf 130305886871693)) (lf 7315726417) (lf 918828892922937388))) (node (node (node (lf 1335443) (lf 864777994168942620) (lf 1335443) (lf 1335443)) (node (lf 103915460010125) (lf 1153051256375050252) (lf 103915460010125) (lf 103915460010125)) (lf 103367511432038938879508502) (lf 17249067201)) (node (node (lf 24740957888523) (lf 7822320294045380313118) (lf 24740957888523) (lf 24740957888523)) (node (lf 35738356244511) (lf 129754989854828) (lf 35738356244511) (lf 35738356244511)) (lf 1810637) (lf 3162419)) (node (node (lf 116558434312338) (lf 9371954901322555981888) (lf 116558434312338) (lf 116558434312338)) (node (lf 13893165191) (lf 1062953972912341040) (lf 13893165191) (lf 13893165191)) (lf 1892455) (lf 3539321)) (node (node (lf 15100813471) (lf 17181696188) (lf 15100813471) (lf 15100813471)) (lf 1695823) (lf 16443547861) (lf 15033983072))) (node (node (node (lf 11074084997) (lf 14227767324) (lf 11074084997) (lf 11074084997)) (node (lf 15973466254) (lf 140748226986004) (lf 15973466254) (lf 15973466254)) (lf 5973385289) (lf 3211529)) (node (node (lf 1215988393071165446) (lf 8265096202707324796972) (lf 1215988393071165446) (lf 1215988393071165446)) (node (lf 17114325179) (lf 103365099257892) (lf 17114325179) (lf 17114325179)) (lf 141302345441489) (lf 3227973)) (node (node (lf 1237127) (lf 950352989393338382) (lf 1237127) (lf 1237127)) (node (lf 128107132035271) (lf 140750106329144) (lf 128107132035271) (lf 128107132035271)) (lf 16040960235) (lf 10201096216)) (node (node (lf 10773348923200854310916) (lf 936823494652854280) (lf 10773348923200854310916) (lf 10773348923200854310916)) (lf 5436465229) (lf 1693417238545760312) (lf 1008919579315667022))) (node (node (node (lf 1188963496369373188) (lf 927851479636181020) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 135252682408086) (lf 765702107344224292) (lf 135252682408086) (lf 135252682408086)) (lf 761931) (lf 3408153)) (node (node (lf 14026924169) (lf 113263120072776) (lf 14026924169) (lf 14026924169)) (node (lf 141300197728441) (lf 140753326932006) (lf 141300197728441) (lf 141300197728441)) (lf 1990885) (lf 3391829)) (node (node (lf 2080612379) (lf 140752454975524) (lf 2080612379) (lf 2080612379)) (node (lf 15772262603) (lf 1071986466303623276) (lf 15772262603) (lf 15772262603)) (lf 15906676909) (lf 109964249595932)) (node (node (lf 15570600072) (lf 1153035862943596552) (lf 15570600072) (lf 15570600072)) (lf 14027432137) (lf 17249034429) (lf 86871619387416)))) (node (node (node (node (lf 77978150488493595035746308) (lf 7527136356769936703512) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 24741897609229) (lf 936852085981970444) (lf 24741897609229) (lf 24741897609229)) (lf 8117540287063797563540) (lf 14093884496544902529118)) (node (node (lf 5033287691) (lf 112160789856286) (lf 5033287691) (lf 5033287691)) (node (lf 138001260109995) (lf 104464342564912) (lf 138001260109995) (lf 138001260109995)) (lf 1810525) (lf 3211559)) (node (node (lf 1220629) (lf 7600959383852160712768) (lf 1220629) (lf 1220629)) (node (lf 117111747289221) (lf 103366441500720) (lf 117111747289221) (lf 117111747289221)) (lf 7852564517) (lf 3285391)) (node (node (lf 88521357615247) (lf 116011631607876) (lf 88521357615247) (lf 88521357615247)) (node (lf 121510062301325) (lf 8781713156148537688168) (lf 121510062301325) (lf 121510062301325)) (lf 1657385143260479568) (lf 12482797626))) (node (node (node (lf 872488965) (lf 954849988058529820) (lf 872488965) (lf 872488965)) (node (lf 1062952877763674276) (lf 103363622862862) (lf 1062952877763674276) (lf 1062952877763674276)) (lf 2023641) (lf 3162371)) (node (node (lf 9887797121271134789642) (lf 102266124582956) (lf 9887797121271134789642) (lf 9887797121271134789642)) (node (lf 12953575611) (lf 140750240350270) (lf 12953575611) (lf 12953575611)) (lf 778271) (lf 3391803)) (node (node (lf 2080579607) (lf 9371954905720602493000) (lf 2080579607) (lf 2080579607)) (node (lf 40136939708425) (lf 1044949469739221040) (lf 40136939708425) (lf 40136939708425)) (lf 16040927463) (lf 3359103)) (node (node (lf 123708011454617) (lf 7674512142180183867400) (lf 123708011454617) (lf 123708011454617)) (lf 100949364644900102929465358) (lf 1040503) (lf 17047249022))) (node (node (node (lf 13221601413) (lf 900822184887795740) (lf 13221601413) (lf 13221601413)) (node (lf 1378133375235407890) (lf 140747420860436) (lf 1378133375235407890) (lf 1378133375235407890)) (lf 794713) (lf 3178765)) (node (node (lf 13892706443) (lf 109963645616186) (lf 13892706443) (lf 13892706443)) (node (lf 17114325151) (lf 936852087592583204) (lf 17114325151) (lf 17114325151)) (lf 8302034753247350751392) (lf 3408201)) (node (node (lf 31337759285257) (lf 116011094409236) (lf 31337759285257) (lf 31337759285257)) (node (lf 128107668906181) (lf 140750240579646) (lf 128107668906181) (lf 128107668906181)) (lf 16846282987) (lf 900827138058944536)) (node (node (lf 1026915284114751620) (lf 936852085713534984) (lf 1026915284114751620) (lf 1026915284114751620)) (lf 53331750395977) (lf 8523833403) (lf 711652306021744664))) (node (node (node (lf 10268778631) (lf 927853678659469340) (lf 10268778631) (lf 10268778631)) (node (lf 1581241) (lf 855774099891798052) (lf 1581241) (lf 1581241)) (lf 1007699) (lf 3391773)) (node (node (lf 14027071629) (lf 116561923440716) (lf 14027071629) (lf 14027071629)) (node (lf 1153027620231151800) (lf 846777896424374314) (lf 1153027620231151800) (lf 1153027620231151800)) (lf 1990887) (lf 3359063)) (node (node (lf 10671579275) (lf 116009885630506) (lf 10671579275) (lf 10671579275)) (node (lf 1679437) (lf 140753461805166) (lf 1679437) (lf 1679437)) (lf 8523735119) (lf 116561319460892)) (node (node (lf 10994520700901422022666) (lf 1153002877862707212) (lf 10994520700901422022666) (lf 10994520700901422022666)) (lf 696403) (lf 17248985325) (lf 94568200896536)))) (node (node (node (node (lf 1335429) (lf 9371810764144247308312) (lf 1335429) (lf 1335429)) (node (lf 59926672416805) (lf 1098981672567603212) (lf 59926672416805) (lf 59926672416805)) (lf 729159) (lf 141304358953199)) (node (node (lf 13624254603) (lf 139648580960286) (lf 13624254603) (lf 13624254603)) (node (lf 9224227824150619963546) (lf 129753110380592) (lf 9224227824150619963546) (lf 9224227824150619963546)) (lf 6241820749) (lf 3195179)) (node (node (lf 15944596496389) (lf 7600977398250670227520) (lf 15944596496389) (lf 15944596496389)) (node (lf 8412670172895966150788) (lf 114361826410544) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 15638241477) (lf 3506545)) (node (node (lf 8191210140627843104918) (lf 127557510332520) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 130305886822541) (lf 7852679219) (lf 13422362659))) (node (node (node (lf 1409392645) (lf 900814488306286620) (lf 1409392645) (lf 1409392645)) (node (lf 12819193999) (lf 1153049057485979662) (lf 12819193999) (lf 12819193999)) (lf 1728663) (lf 3227907)) (node (node (lf 13758472331) (lf 123156845821996) (lf 13758472331) (lf 13758472331)) (node (lf 12953575583) (lf 1062977066146562152) (lf 12953575583) (lf 12953575583)) (lf 1826975) (lf 3408193)) (node (node (lf 10268893331) (lf 116011094310920) (lf 10268893331) (lf 10268893331)) (node (lf 57729259970569) (lf 1062977062656868400) (lf 57729259970569) (lf 57729259970569)) (lf 1908841) (lf 3473791)) (node (node (lf 319523) (lf 1062937482117349384) (lf 319523) (lf 319523)) (lf 8781650092566125297862) (lf 17114783975) (lf 1008913531800387648))) (node (node (node (lf 7231862348606289805445) (lf 1144016568389681180) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 12550824083) (lf 1062952876085444628) (lf 12550824083) (lf 12550824083)) (lf 729113) (lf 3326221)) (node (node (lf 1302671) (lf 123157785346106) (lf 1302671) (lf 1302671)) (node (lf 175926223028280) (lf 140750106165284) (lf 175926223028280) (lf 175926223028280)) (lf 876645) (lf 3457357)) (node (node (lf 88520954912905) (lf 14966816928) (lf 88520954912905) (lf 88520954912905)) (node (lf 8560262142083443769540) (lf 140750643232836) (lf 8560262142083443769540) (lf 8560262142083443769540)) (lf 15772246187) (lf 1144021517937393688)) (node (node (lf 1324114368157466630) (lf 140750105935880) (lf 1324114368157466630) (lf 1324114368157466630)) (lf 12396644407632502292552) (lf 2056379) (lf 864774695634042904))) (node (node (node (lf 10268778629) (lf 1008919572671741980) (lf 10268778629) (lf 10268778629)) (node (lf 34638576115755) (lf 10737811494) (lf 34638576115755) (lf 34638576115755)) (lf 1810643) (lf 3359007)) (node (node (lf 114358739894408) (lf 123159127523406) (lf 114358739894408) (lf 114358739894408)) (node (lf 1630403) (lf 1062952877561839658) (lf 1630403) (lf 1630403)) (lf 1925315) (lf 3391835)) (node (node (lf 837756402512576650) (lf 122608164356138) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 59928551661581) (lf 9003074061943710777406) (lf 59928551661581) (lf 59928551661581)) (lf 17114718415) (lf 10940039198)) (node (node (lf 12550774955) (lf 855771899526365196) (lf 12550774955) (lf 12550774955)) (lf 1990867) (lf 17248919741) (lf 102264782405656)))) (node (node (node (node (lf 1597575) (lf 9371900836136794882072) (lf 1597575) (lf 1597575)) (node (lf 95119232770189) (lf 1153029266142167052) (lf 95119232770189) (lf 95119232770189)) (lf 778263) (lf 9445881521099197104318)) (node (node (lf 11476885643) (lf 7379562407478526738462) (lf 11476885643) (lf 11476885643)) (node (lf 12685107373) (lf 1062950677867495480) (lf 12685107373) (lf 12685107373)) (lf 15101305037) (lf 3178801)) (node (node (lf 117108257235091) (lf 8265069192104676802624) (lf 117108257235091) (lf 117108257235091)) (node (lf 13893181639) (lf 134153036005424) (lf 13893181639) (lf 13893181639)) (lf 15906676901) (lf 3408249)) (node (node (lf 10805829785) (lf 129757338894444) (lf 10805829785) (lf 10805829785)) (lf 8707800064226900869260) (lf 7852679253) (lf 14228676692))) (node (node (node (lf 4630683653) (lf 12885426204) (lf 4630683653) (lf 4630683653)) (node (lf 12752076942) (lf 103364831641620) (lf 12752076942) (lf 12752076942)) (lf 2023575) (lf 3350935)) (node (node (lf 918828891447050372) (lf 8264979109117012951084) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 1564859) (lf 140753461575790) (lf 1564859) (lf 1564859)) (lf 1585320401457348696) (lf 3522881)) (node (node (lf 10671546515) (lf 950352989259120652) (lf 10671546515) (lf 10671546515)) (node (lf 99135754527523827993837576) (lf 140753326932016) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (lf 128108541542600) (lf 107212584484888)) (node (node (lf 1400995) (lf 936823494652772360) (lf 1400995) (lf 1400995)) (lf 8781650092016033906830) (lf 1693418338862825560) (lf 1008916280780783688))) (node (node (node (lf 2617368583) (lf 954868679756480540) (lf 2617368583) (lf 2617368583)) (node (lf 104465954128022) (lf 8560226080294565445652) (lf 104465954128022) (lf 104465954128022)) (lf 15101272265) (lf 3326223)) (node (node (lf 9597722761) (lf 113262583201856) (lf 9597722761) (lf 9597722761)) (node (lf 106115691421857) (lf 12616859686) (lf 106115691421857) (lf 106115691421857)) (lf 942187) (lf 3490127)) (node (node (lf 7969822186296669536392) (lf 950352990869733412) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 8560262142083443753096) (lf 140751448539216) (lf 8560262142083443753096) (lf 8560262142083443753096)) (lf 13429720636300764741676) (lf 548892)) (node (node (lf 15637717129) (lf 8560226073697495678984) (lf 15637717129) (lf 15637717129)) (lf 123709085573321) (lf 16846315707) (lf 954846689523630104))) (node (node (node (lf 1253513) (lf 1144037459110920220) (lf 1253513) (lf 1253513)) (node (lf 105016045559987) (lf 828755800662409258) (lf 105016045559987) (lf 105016045559987)) (lf 2056415) (lf 3490079)) (node (node (lf 1204243) (lf 7379562422871689527354) (lf 1204243) (lf 1204243)) (node (lf 97926681079912863791333380) (lf 8560145027595900534826) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 1597603) (lf 3440993)) (node (node (lf 1279072873654468620) (lf 1071972721200316458) (lf 1279072873654468620) (lf 1279072873654468620)) (node (lf 130306155323595) (lf 1153035866970128452) (lf 130306155323595) (lf 130306155323595)) (lf 7449976881) (lf 918841536971112478)) (node (node (lf 129205167038635) (lf 846770197829599244) (lf 129205167038635) (lf 129205167038635)) (lf 64327135043605) (lf 15906611389) (lf 113259898847256))))) (node (node (node (node (node (lf 90117) (lf 7527109335172172431384) (lf 90117) (lf 90117)) (node (lf 26941055131685) (lf 846777894411108364) (lf 26941055131685) (lf 26941055131685)) (lf 134704738771093) (lf 1126034063100707004)) (node (node (lf 1006739467) (lf 102265185058846) (lf 1006739467) (lf 1006739467)) (node (lf 105015911211163) (lf 140748898172970) (lf 105015911211163) (lf 105015911211163)) (lf 1663131) (lf 3309861)) (node (node (lf 12013707411) (lf 8265096210403906191418) (lf 12013707411) (lf 12013707411)) (node (lf 125908377215173) (lf 1153051258388316202) (lf 125908377215173) (lf 125908377215173)) (lf 7315693637) (lf 3309923)) (node (node (lf 10551960965571011592206) (lf 14966816816) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 130306155323589) (lf 1153049061915164752) (lf 130306155323589) (lf 130306155323589)) (lf 7315726385) (lf 1144021519279570988))) (node (node (node (lf 1597587) (lf 900806791724777500) (lf 1597587) (lf 1597587)) (node (lf 130304812884133) (lf 1153052355886694412) (lf 130304812884133) (lf 130304812884133)) (lf 1777875) (lf 141304358772929)) (node (node (lf 42334217805837) (lf 8265096195010743402526) (lf 42334217805837) (lf 42334217805837)) (node (lf 69823350956091) (lf 130854501482606) (lf 69823350956091) (lf 69823350956091)) (lf 794719) (lf 3195187)) (node (node (lf 116558232961156) (lf 7822347338732888768584) (lf 116558232961156) (lf 116558232961156)) (node (lf 15503777927) (lf 1098982770468175920) (lf 15503777927) (lf 15503777927)) (lf 7449944167) (lf 3187075)) (node (node (lf 123708011454623) (lf 846753704886501384) (lf 123708011454623) (lf 123708011454623)) (lf 61028331806735) (lf 134706416615636) (lf 17046683683))) (node (node (node (lf 13221568645) (lf 15033171996) (lf 13221568645) (lf 13221568645)) (node (lf 4362477613) (lf 846766899831537684) (lf 4362477613) (lf 4362477613)) (lf 729173) (lf 3227913)) (node (node (lf 1216014781350232070) (lf 9371900847131911159852) (lf 1216014781350232070) (lf 1216014781350232070)) (node (lf 140200551866527) (lf 855774093315014692) (lf 140200551866527) (lf 140200551866527)) (lf 141302345441441) (lf 3260741)) (node (node (lf 1253401) (lf 116009215361044) (lf 1253401) (lf 1253401)) (node (lf 119311039013061) (lf 8707718987882426777656) (lf 119311039013061) (lf 119311039013061)) (lf 16846266603) (lf 13087473688)) (node (node (lf 1315106069256880132) (lf 7674647250169005228040) (lf 1315106069256880132) (lf 1315106069256880132)) (lf 53331750412361) (lf 2056315) (lf 1008922877850550356))) (node (node (node (lf 1188989884648439812) (lf 954873077803057180) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 135252682358934) (lf 90170691289124) (lf 135252682358934) (lf 135252682358934)) (lf 1007709) (lf 3424537)) (node (node (lf 14027071631) (lf 116561655005256) (lf 14027071631) (lf 14027071631)) (node (lf 141300197728417) (lf 103365501911082) (lf 141300197728417) (lf 141300197728417)) (lf 1876163) (lf 3424597)) (node (node (lf 3959660571) (lf 116009885581350) (lf 3959660571) (lf 3959660571)) (node (lf 13758980235) (lf 1099008064067895404) (lf 13758980235) (lf 13758980235)) (lf 15906480301) (lf 112163272884252)) (node (node (lf 15570763912) (lf 1153055654153191432) (lf 15570763912) (lf 15570763912)) (lf 15101206733) (lf 16846332141) (lf 6862900447727854010392)))) (node (node (node (node (lf 1106053) (lf 7600923333064909127704) (lf 1106053) (lf 1106053)) (node (lf 59926403964965) (lf 1044938477039058956) (lf 59926403964965) (lf 59926403964965)) (lf 9003002018649834406036) (lf 14093884496544902398014)) (node (node (lf 9597722763) (lf 113260301500446) (lf 9597722763) (lf 9597722763)) (node (lf 7010609527555859234970) (lf 107762877497392) (lf 7010609527555859234970) (lf 7010609527555859234970)) (lf 6510321749) (lf 3227943)) (node (node (lf 15944596496403) (lf 7822320312737077985344) (lf 15944596496403) (lf 15944596496403)) (node (lf 8412670172896167502018) (lf 855785088431358000) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 6778560549) (lf 3375473)) (node (node (lf 105014166282395) (lf 122608701374532) (lf 105014166282395) (lf 105014166282395)) (node (lf 130306155323533) (lf 1153052362060709992) (lf 130306155323533) (lf 130306155323533)) (lf 1657385143260282928) (lf 13087752250))) (node (node (node (lf 1409359877) (lf 1144001175226662940) (lf 1409359877) (lf 1409359877)) (node (lf 1062944631225090188) (lf 1044938477173276686) (lf 1062944631225090188) (lf 1062944631225090188)) (lf 1777815) (lf 3187075)) (node (node (lf 81000834017453136196747268) (lf 105564659515436) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 12953575611) (lf 936856485370658884) (lf 12953575611) (lf 12953575611)) (lf 1843423) (lf 3506491)) (node (node (lf 1677910023) (lf 9371900865823608832078) (lf 1677910023) (lf 1677910023)) (node (lf 57729259986953) (lf 1062963868517138480) (lf 57729259986953) (lf 57729259986953)) (lf 16577798375) (lf 3383707)) (node (node (lf 15101075617) (lf 1153002877594271752) (lf 15101075617) (lf 15101075617)) (lf 100949364644900102929432590) (lf 974951) (lf 900827140743299136))) (node (node (node (lf 11074183301) (lf 927843783054671900) (lf 11074183301) (lf 11074183301)) (node (lf 1378164162030886946) (lf 882808890990297108) (lf 1378164162030886946) (lf 1378164162030886946)) (lf 6510288921) (lf 3195149)) (node (node (lf 10671480967) (lf 112162668904506) (lf 10671480967) (lf 10671480967)) (node (lf 17114325151) (lf 1044938478649671716) (lf 17114325151) (lf 17114325151)) (lf 9445746397716005191840) (lf 3424585)) (node (node (lf 10330573011789929414664) (lf 122606553661476) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 128106595131529) (lf 936856487249707076) (lf 128106595131529) (lf 128106595131529)) (lf 16040943819) (lf 918841536568459288)) (node (node (lf 161630826807302) (lf 1044938476770623496) (lf 161630826807302) (lf 161630826807302)) (lf 5436448841) (lf 2089211) (lf 774702701744455704))) (node (node (node (lf 1122439) (lf 1008918473160097820) (lf 1122439) (lf 1122439)) (node (lf 12953526425) (lf 1062939682751217700) (lf 12953526425) (lf 12953526425)) (lf 1007691) (lf 3440925)) (node (node (lf 14027071625) (lf 123158993305676) (lf 14027071625) (lf 14027071625)) (node (lf 1153027620231119008) (lf 882808892466692138) (lf 1153027620231119008) (lf 1153027620231119008)) (lf 1892547) (lf 3424599)) (node (node (lf 12550660251) (lf 950357389318963242) (lf 12550660251) (lf 12550660251)) (node (lf 59928820162629) (lf 140753864458356) (lf 59928820162629) (lf 59928820162629)) (lf 17114718443) (lf 123156241842204)) (node (node (lf 10994736881380184383522) (lf 765699906978791436) (lf 10994736881380184383522) (lf 10994736881380184383522)) (lf 679955) (lf 17248985309) (lf 7379472332187444281368)))) (node (node (node (node (lf 1597573) (lf 8265042148516679974936) (lf 1597573) (lf 1597573)) (node (lf 59926672416781) (lf 140750105968652) (lf 59926672416781) (lf 59926672416781)) (lf 974937) (lf 141304358887615)) (node (node (lf 10403045515) (lf 7084387480700872769566) (lf 10403045515) (lf 10403045515)) (node (lf 9224227823600260169882) (lf 130852622024752) (lf 9224227823600260169882) (lf 9224227823600260169882)) (lf 6241820701) (lf 3244331)) (node (node (lf 46731190542357) (lf 7822338327135587500096) (lf 46731190542357) (lf 46731190542357)) (node (lf 1630279) (lf 127555966140464) (lf 1630279) (lf 1630279)) (lf 15638241445) (lf 3277173)) (node (node (lf 8191210140627843104910) (lf 127558315638888) (lf 8191210140627843104910) (lf 8191210140627843104910)) (lf 130306960629901) (lf 16443662515) (lf 13422362691))) (node (node (node (lf 2483134469) (lf 954857684640038940) (lf 2483134469) (lf 2483134469)) (node (lf 16040583339) (lf 1153051256509267982) (lf 16040583339) (lf 16040583339)) (lf 1826967) (lf 3252619)) (node (node (lf 11610988677) (lf 139649520484396) (lf 11610988677) (lf 11610988677)) (node (lf 17114341567) (lf 1071984265401319528) (lf 17114341567) (lf 17114341567)) (lf 1843297) (lf 3440961)) (node (node (lf 10671562903) (lf 122608164077576) (lf 10671562903) (lf 10671562903)) (node (lf 57729796874249) (lf 1071984262045827120) (lf 57729796874249) (lf 57729796874249)) (lf 860233) (lf 3506559)) (node (node (lf 352291) (lf 140748226887688) (lf 352291) (lf 352291)) (lf 8191291231262545068174) (lf 2089207) (lf 1144021520621748288))) (node (node (node (lf 1006706695) (lf 900825483422728220) (lf 1006706695) (lf 1006706695)) (node (lf 16308986035) (lf 1071960075340202004) (lf 16308986035) (lf 16308986035)) (lf 15101272277) (lf 3162383)) (node (node (lf 13892837519) (lf 139650460008506) (lf 13892837519) (lf 13892837519)) (node (lf 175926223028272) (lf 8707718976887310499876) (lf 175926223028272) (lf 175926223028272)) (lf 876647) (lf 3359055)) (node (node (lf 6789122479188201341064) (lf 114359947386960) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 7969930299079227113608) (lf 1044949475376562256) (lf 7969930299079227113608) (lf 7969930299079227113608)) (lf 1941613) (lf 107212987154460)) (node (node (lf 1324114368157466630) (lf 7674701293364533772296) (lf 1324114368157466630) (lf 1324114368157466630)) (lf 114912858317001) (lf 17114816755) (lf 900803493189877784))) (node (node (node (lf 1122437) (lf 1144027563506122780) (lf 1122437) (lf 1122437)) (node (lf 11585104751532957909018) (lf 12617777190) (lf 11585104751532957909018) (lf 11585104751532957909018)) (lf 1810635) (lf 3408159)) (node (node (lf 114359947870348) (lf 123159530176596) (lf 114359947870348) (lf 114359947870348)) (node (lf 1663171) (lf 1071960076816597034) (lf 1663171) (lf 1663171)) (lf 1925283) (lf 3318163)) (node (node (lf 1279038238836817932) (lf 950367284923760682) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 100344827939109294114947140) (lf 1153051259730493502) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 1144045712696983758) (lf 13087522846)) (node (node (lf 11611234443) (lf 1062937482385784844) (lf 11611234443) (lf 11611234443)) (lf 1728659) (lf 17248788669) (lf 105563317338136)))) (node (node (node (node (lf 1204363) (lf 774706000279355420) (lf 1204363) (lf 1204363)) (node (lf 130303739125925) (lf 1153035863212032012) (lf 130303739125925) (lf 130303739125925)) (lf 974919) (lf 9445881518900173848766)) (node (node (lf 13624500363) (lf 7527136360068471586846) (lf 13624500363) (lf 13624500363)) (node (lf 12953559213) (lf 140749837697080) (lf 12953559213) (lf 12953559213)) (lf 1843421) (lf 3211569)) (node (node (lf 117108257235077) (lf 9371873836529263165504) (lf 117108257235077) (lf 117108257235077)) (node (lf 15503794375) (lf 17181409328) (lf 15503794375) (lf 15503794375)) (lf 16443547845) (lf 3424633)) (node (node (lf 106113677910169) (lf 130856045215854) (lf 106113677910169) (lf 106113677910169)) (lf 8707854109071898132620) (lf 7852564565) (lf 15033172003))) (node (node (node (lf 4630814725) (lf 13422362652) (lf 4630814725) (lf 4630814725)) (node (lf 15973466282) (lf 936836693356052500) (lf 15973466282) (lf 15973466282)) (lf 9076798002143725928598) (lf 3514795)) (node (node (lf 1171471) (lf 7527172396562072010796) (lf 1171471) (lf 1171471)) (node (lf 12819325087) (lf 846770199440212004) (lf 12819325087) (lf 12819325087)) (lf 1585320401457348688) (lf 3547567)) (node (node (lf 1237139) (lf 116011094343692) (lf 1237139) (lf 1237139)) (node (lf 99135754527527676485877768) (lf 140753863868464) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (lf 7315742763) (lf 878296495538143256)) (node (node (lf 1466531) (lf 846770197561163784) (lf 1466531) (lf 1466531)) (lf 1712209) (lf 1693418338862825528) (lf 1144024269602144328))) (node (node (node (lf 9597689991) (lf 1008911876090232860) (lf 9597689991) (lf 9597689991)) (node (lf 135252682408114) (lf 1153035863748902932) (lf 135252682408114) (lf 135252682408114)) (lf 15101272217) (lf 3391763)) (node (node (lf 10805698701) (lf 116561118134336) (lf 10805698701) (lf 10805698701)) (node (lf 141300197744829) (lf 114361826410534) (lf 141300197744829) (lf 141300197744829)) (lf 106994141370981130044981282) (lf 3539279)) (node (node (lf 7969822190145161576584) (lf 116011094540324) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 1663051) (lf 1062977068025610344) (lf 1663051) (lf 1663051)) (lf 15906726093) (lf 1597468)) (node (node (lf 15637880969) (lf 8707800026287440527368) (lf 15637880969) (lf 15637880969)) (lf 14027448521) (lf 16846250171) (lf 1008889885857382424))) (node (node (node (lf 13490135177) (lf 94568603549726) (lf 13490135177) (lf 13490135177)) (node (lf 105016045559979) (lf 103365502828586) (lf 105016045559979) (lf 105016045559979)) (lf 1826971) (lf 3522847)) (node (node (lf 3422724115) (lf 7822284280641524072506) (lf 3422724115) (lf 3422724115)) (node (lf 97926681115941660810297348) (lf 8707718980185845383210) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 8929278100447367282850) (lf 3473761)) (node (node (lf 10478164980977407000588) (lf 1098994318964588586) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 114912724082829) (lf 1153049061109858372) (lf 114912724082829) (lf 114912724082829)) (lf 7449944145) (lf 954870333990141982)) (node (node (lf 12550758539) (lf 1153014972490792972) (lf 12550758539) (lf 12550758539)) (lf 102762974726248130400632900) (lf 1153058959936815324) (lf 116558433779736))))) (node (node (node (node (node (lf 90119) (lf 7600896311467144855576) (lf 90119) (lf 90119)) (node (lf 26941055131661) (lf 7010591487311040937996) (lf 26941055131661) (lf 26941055131661)) (lf 134704470204565) (lf 1153055660864929980)) (node (node (lf 2885787659) (lf 105563719991326) (lf 2885787659) (lf 2885787659)) (node (lf 138001528610987) (lf 101165807632432) (lf 138001528610987) (lf 138001528610987)) (lf 2056347) (lf 3326245)) (node (node (lf 12013756563) (lf 9371900854828492554298) (lf 12013756563) (lf 12013756563)) (node (lf 117111478853765) (lf 1153052357899960362) (lf 117111478853765) (lf 117111478853765)) (lf 7315693605) (lf 3342691)) (node (node (lf 10551960982613777399830) (lf 17181597744) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 114912724033677) (lf 8781713142954398154832) (lf 114912724033677) (lf 114912724033677)) (lf 7315529777) (lf 12482723875))) (node (node (node (lf 7158066364012550996100) (lf 918821190502694940) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 130303739076749) (lf 1153055654421626892) (lf 130303739076749) (lf 130303739076749)) (lf 1827033) (lf 17248821441)) (node (node (lf 9887652997285959254020) (lf 9371900839435329765406) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 69823350956063) (lf 17181409440) (lf 69823350956063) (lf 69823350956063)) (lf 778319) (lf 3227955)) (node (node (lf 116558434312324) (lf 8265096218100487585864) (lf 116558434312324) (lf 116558434312324)) (node (lf 8486430125394151096454) (lf 140750239547440) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 7047274535) (lf 3219847)) (node (node (lf 12953329817) (lf 7674476113383164837896) (lf 12953329817) (lf 12953329817)) (lf 100949364644900102929465414) (lf 2023543) (lf 17046986878))) (node (node (node (lf 10000375941) (lf 17046683676) (lf 10000375941) (lf 10000375941)) (node (lf 167130062790700) (lf 846770198366470164) (lf 167130062790700) (lf 167130062790700)) (lf 5973385241) (lf 3293449)) (node (node (lf 10671480971) (lf 9371954890327439704108) (lf 10671480971) (lf 10671480971)) (node (lf 1564831) (lf 140748494602276) (lf 1564831) (lf 1564831)) (lf 141302345375905) (lf 3342661)) (node (node (lf 13745439023113) (lf 122606285127700) (lf 13745439023113) (lf 13745439023113)) (node (lf 128107132035269) (lf 1044939579771912254) (lf 128107132035269) (lf 128107132035269)) (lf 15906726091) (lf 864780748853870616)) (node (node (lf 11611185285) (lf 7674674271766769500168) (lf 11611185285) (lf 11611185285)) (lf 5436465225) (lf 8523833459) (lf 1144030866671910996))) (node (node (node (lf 1188989885655097350) (lf 1008916274136809500) (lf 1188989885655097350) (lf 1188989885655097350)) (node (lf 1515577) (lf 828752502127525924) (lf 1515577) (lf 1515577)) (lf 761883) (lf 3522841)) (node (node (lf 10805682313) (lf 123158724870216) (lf 10805682313) (lf 10805682313)) (node (lf 141300197695649) (lf 855777391849898026) (lf 141300197695649) (lf 141300197695649)) (lf 1876131) (lf 3473749)) (node (node (lf 3959676955) (lf 14161510438) (lf 3959676955) (lf 3959676955)) (node (lf 13893197963) (lf 140753327587436) (lf 13893197963) (lf 13893197963)) (lf 1067481769849749676) (lf 113260637044764)) (node (node (lf 1400875) (lf 720657313635139596) (lf 1400875) (lf 1400875)) (lf 15101206729) (lf 16846332093) (lf 7084261376612771282968)))) (node (node (node (node (lf 1138821) (lf 7822284261949826400280) (lf 1138821) (lf 1138821)) (node (lf 59926403964941) (lf 1062952875548573708) (lf 59926403964941) (lf 59926403964941)) (lf 9002984002601856041108) (lf 14093884496544365527102)) (node (node (lf 10403029131) (lf 116558836432926) (lf 10403029131) (lf 10403029131)) (node (lf 9224227824150620029098) (lf 114359947362352) (lf 9224227824150620029098) (lf 9224227824150620029098)) (lf 6510321741) (lf 3309863)) (node (node (lf 46730922074131) (lf 8265042170506912530496) (lf 46730922074131) (lf 46730922074131)) (node (lf 8412634141899923931268) (lf 104466221613104) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 15906709733) (lf 3457393)) (node (node (lf 105014166282383) (lf 116012436914256) (lf 105014166282383) (lf 105014166282383)) (lf 130306960629957) (lf 1657385142991847472) (lf 12886237248))) (node (node (node (lf 2483101701) (lf 11543085084) (lf 2483101701) (lf 2483101701)) (node (lf 1062952877763674252) (lf 1062952875682791438) (lf 1062952877763674252) (lf 1062952877763674252)) (lf 1728711) (lf 3195139)) (node (node (lf 9887797121271134789636) (lf 109962706092076) (lf 9887797121271134789636) (lf 9887797121271134789636)) (node (lf 106115691405471) (lf 1044942876427747396) (lf 106115691405471) (lf 106115691405471)) (lf 1827023) (lf 3350935)) (node (node (lf 2080563219) (lf 9371954912317672259668) (lf 2080563219) (lf 2080563219)) (node (lf 57729796874309) (lf 1071971067906097200) (lf 57729796874309) (lf 57729796874309)) (lf 15638257863) (lf 3408255)) (node (node (lf 1008911880453079192) (lf 87970057420808) (lf 1008911880453079192) (lf 1008911880453079192)) (lf 131405666967695) (lf 17114783987) (lf 954870336271843392))) (node (node (node (lf 13221666949) (lf 954865381221548060) (lf 13221666949) (lf 13221666949)) (node (lf 1378164161560985618) (lf 936852086518841364) (lf 1378164161560985618) (lf 1378164161560985618)) (lf 729161) (lf 3244301)) (node (node (lf 1171591) (lf 113262180548666) (lf 1171591) (lf 1171591)) (node (lf 1581121) (lf 1062952877159186468) (lf 1581121) (lf 1581121)) (lf 9445746397716005126304) (lf 3457353)) (node (node (lf 10330573028832560988180) (lf 116009886548010) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 128107668971721) (lf 1044942878306795588) (lf 128107668971721) (lf 128107668971721)) (lf 16040943787) (lf 954852741401444376)) (node (node (lf 161635054706722) (lf 1062952875280138248) (lf 161635054706722) (lf 161635054706722)) (lf 6510223437) (lf 2056435) (lf 10200776728))) (node (node (node (lf 13490004103) (lf 1144026463994478620) (lf 13490004103) (lf 13490004103)) (node (lf 1515673) (lf 1098968479770247204) (lf 1515673) (lf 1515673)) (lf 1007643) (lf 3473693)) (node (node (lf 87970460827784) (lf 139651667968076) (lf 87970460827784) (lf 87970460827784)) (node (lf 565315) (lf 936852087995236394) (lf 565315) (lf 565315)) (lf 1892515) (lf 3490135)) (node (node (lf 12550627475) (lf 950360687853895722) (lf 12550627475) (lf 12550627475)) (node (lf 44535388872717) (lf 8560226103384309628990) (lf 44535388872717) (lf 44535388872717)) (lf 17114718439) (lf 123158389325852)) (node (node (lf 10994736873683535806474) (lf 87970325856268) (lf 10994736873683535806474) (lf 10994736873683535806474)) (lf 1745107) (lf 17248985277) (lf 7822194189957278826520)))) (node (node (node (node (lf 1138823) (lf 7600977376260437671960) (lf 1138823) (lf 1138823)) (node (lf 59926403915789) (lf 9002866868873060663308) (lf 59926403915789) (lf 59926403915789)) (lf 729111) (lf 9445881521099734106334)) (node (node (lf 11476787339) (lf 7822257243650597011486) (lf 11476787339) (lf 11476787339)) (node (lf 106115557187757) (lf 134151156957232) (lf 106115557187757) (lf 106115557187757)) (lf 6241755165) (lf 3309867)) (node (node (lf 46731190509573) (lf 8265060184905422045248) (lf 46731190509573) (lf 46731190509573)) (node (lf 5302198343) (lf 129754989428784) (lf 5302198343) (lf 5302198343)) (lf 16443613413) (lf 3252619)) (node (node (lf 8191210140627843072142) (lf 129754989428819) (lf 8191210140627843072142) (lf 8191210140627843072142)) (lf 8707854109071898132676) (lf 9224480056519836713138) (lf 13423370312))) (node (node (node (lf 4630618117) (lf 1008900880973791260) (lf 4630618117) (lf 4630618117)) (node (lf 16040419471) (lf 738678309751390228) (lf 16040419471) (lf 16040419471)) (lf 2023623) (lf 3293443)) (node (node (lf 13758472325) (lf 7379535393577343860780) (lf 13758472325) (lf 13758472325)) (node (lf 12953575583) (lf 140753058922600) (lf 12953575583) (lf 12953575583)) (lf 12986944728738600517712) (lf 3473729)) (node (node (lf 10268893319) (lf 950373879711924232) (lf 10268893319) (lf 10268893319)) (node (lf 99135754527527676485877828) (lf 140753058463792) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (lf 15638257865) (lf 3539327)) (node (node (lf 417827) (lf 846766899026231304) (lf 417827) (lf 417827)) (lf 8781650092566125297806) (lf 2023655) (lf 918844288233209928))) (node (node (node (lf 2617319431) (lf 918839882200645660) (lf 2617319431) (lf 2617319431)) (node (lf 16308920467) (lf 140750106034196) (lf 16308920467) (lf 16308920467)) (lf 14564368585) (lf 3244303)) (node (node (lf 1695887) (lf 109964048269376) (lf 1695887) (lf 1695887)) (node (lf 1441187619047669808) (lf 1153025969217847332) (lf 1441187619047669808) (lf 1441187619047669808)) (lf 942183) (lf 3440975)) (node (node (lf 7969714099905612644488) (lf 129756533358700) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 8560226109437932765320) (lf 1062963873886077008) (lf 8560226109437932765320) (lf 8560226109437932765320)) (lf 7315693613) (lf 286748)) (node (node (lf 12416491657) (lf 7674728314962298044424) (lf 12416491657) (lf 12416491657)) (lf 123709085573325) (lf 17114816747) (lf 918817891967795224))) (node (node (node (lf 13490004101) (lf 1008922871206674460) (lf 13490004101) (lf 13490004101)) (node (lf 11585104751532957843482) (lf 17181179942) (lf 11585104751532957843482) (lf 11585104751532957843482)) (lf 2056413) (lf 3440927)) (node (node (lf 114359947870344) (lf 139652204838996) (lf 114359947870344) (lf 114359947870344)) (node (lf 1613893) (lf 1098981674580869162) (lf 1613893) (lf 1613893)) (lf 1990851) (lf 3375457)) (node (node (lf 10478164980977407000588) (lf 1044951123436044330) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 100344827939109294114947084) (lf 1153052359242137662) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 7449976937) (lf 878307491057238046)) (node (node (lf 15772000427) (lf 846766899294666764) (lf 15772000427) (lf 15772000427)) (lf 1744981) (lf 16443613405) (lf 109961363914776)))) (node (node (node (node (lf 1335435) (lf 10603446300) (lf 1335435) (lf 1335435)) (node (lf 103915460059277) (lf 8707908114877520871436) (lf 103915460059277) (lf 103915460059277)) (lf 581655) (lf 9408965512754617893054)) (node (node (lf 7453250302387237781643) (lf 7600923336363444011038) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 105565801365676) (lf 107764757299268) (lf 105565801365676) (lf 105565801365676)) (lf 14832804045) (lf 3244337)) (node (node (lf 83572884127876) (lf 8265096213702441074752) (lf 83572884127876) (lf 83572884127876)) (node (lf 13490512007) (lf 936853181466918960) (lf 13490512007) (lf 13490512007)) (lf 16443547813) (lf 3449251)) (node (node (lf 123705863954585) (lf 130856850522222) (lf 123705863954585) (lf 123705863954585)) (lf 8707854107422429315212) (lf 1675403390463279188) (lf 15033720928))) (node (node (node (lf 9463472261) (lf 13690830876) (lf 9463472261) (lf 9463472261)) (node (lf 15973302414) (lf 1062937482922655764) (lf 15973302414) (lf 15973302414)) (lf 1777753) (lf 3547567)) (node (node (lf 43432789794827) (lf 7822320301741961707564) (lf 43432789794827) (lf 43432789794827)) (node (lf 17114325179) (lf 7010528450110397169700) (lf 17114325179) (lf 17114325179)) (lf 1585320401457315920) (lf 3178821)) (node (node (lf 10671546503) (lf 122608164110348) (lf 10671546503) (lf 10671546503)) (node (lf 99135754527527676485861384) (lf 140750106279986) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (lf 7449960491) (lf 10200834072)) (node (node (lf 1315075282931302404) (lf 7674611221371986198536) (lf 1315075282931302404) (lf 1315075282931302404)) (lf 44535523156041) (lf 1693418338862694456) (lf 1008918479804039244))) (node (node (node (lf 891795199122014343) (lf 1144019866924613660) (lf 891795199122014343) (lf 891795199122014343)) (node (lf 1107989974287270038) (lf 1153049057888632852) (lf 1107989974287270038) (lf 1107989974287270038)) (lf 14564270233) (lf 3178773)) (node (node (lf 14026924173) (lf 123158187999296) (lf 14026924173) (lf 14026924173)) (node (lf 141300197744801) (lf 129754989428774) (lf 141300197744801) (lf 141300197744801)) (lf 1892581) (lf 3342673)) (node (node (lf 7969822190145161560200) (lf 122608164306980) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 5302231115) (lf 1071984267280367720) (lf 5302231115) (lf 5302231115)) (lf 15906726061) (lf 107214866432028)) (node (node (lf 12349374600) (lf 8781587002582412951560) (lf 12349374600) (lf 12349374600)) (lf 15101206735) (lf 17249034485) (lf 1143997876691763224))) (node (node (node (lf 1646729) (lf 6862963501421172195358) (lf 1646729) (lf 1646729)) (node (lf 103916399648939) (lf 1044928582776586282) (lf 103916399648939) (lf 103916399648939)) (lf 1728715) (lf 3178789)) (node (node (lf 82814444134824463330082835) (lf 8265006138411358617658) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 97926681115943859833552900) (lf 1153025969620500522) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (lf 7852597349) (lf 3490145)) (node (node (lf 1279072873654419468) (lf 140751649718314) (lf 1279072873654419468) (lf 1279072873654419468)) (node (lf 130305886871749) (lf 1153051260133146692) (lf 130305886871749) (lf 130305886871749)) (lf 7449944113) (lf 1144021518340046878)) (node (node (lf 15772115115) (lf 103363488645132) (lf 15772115115) (lf 15772115115)) (lf 102762089264516544363790356) (lf 1153058959936815292) (lf 123155503644696))))) (node (node (node (node (node (lf 155655) (lf 7379562404179991855128) (lf 155655) (lf 155655)) (node (lf 59926672416811) (lf 882808890453426188) (lf 59926672416811) (lf 59926672416811)) (lf 9003002018649834406084) (lf 2089087)) (node (node (lf 2885804043) (lf 109961766567966) (lf 2885804043) (lf 2885804043)) (node (lf 102816351084699) (lf 12617777200) (lf 102816351084699) (lf 102816351084699)) (lf 9224371956932425629850) (lf 3162407)) (node (node (lf 7748434236364146507923) (lf 7527172407557188288576) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 125908377247941) (lf 936846584397054000) (lf 125908377247941) (lf 125908377247941)) (lf 7852564549) (lf 3342701)) (node (node (lf 10551960982613777399822) (lf 17181696048) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 130306960662733) (lf 1153052360450097232) (lf 130306960662733) (lf 130306960662733)) (lf 7047094321) (lf 12483584058))) (node (node (node (lf 1089541) (lf 927828389891653660) (lf 1089541) (lf 1089541)) (node (lf 846771849111306380) (lf 87970460073998) (lf 846771849111306380) (lf 846771849111306380)) (lf 1777863) (lf 141304291655872)) (node (node (lf 9887797112474035109892) (lf 9371954882630858309662) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 69823216705567) (lf 1062953976402378814) (lf 69823216705567) (lf 69823216705567)) (lf 1040479) (lf 3359035)) (node (node (lf 1237015) (lf 9371900862525073948744) (lf 1237015) (lf 1237015)) (node (lf 1646665) (lf 140750642249776) (lf 1646665) (lf 1646665)) (lf 7449927719) (lf 3416479)) (node (node (lf 15100813465) (lf 7674485120582419595272) (lf 15100813465) (lf 15100813465)) (lf 100948774286038799349235726) (lf 974963) (lf 17046683715))) (node (node (node (lf 11074117765) (lf 864793387331960860) (lf 11074117765) (lf 11074117765)) (node (lf 1466419) (lf 103364025516052) (lf 1466419) (lf 1466419)) (lf 6510288969) (lf 3326217)) (node (node (lf 1171595) (lf 105565599039546) (lf 1171595) (lf 1171595)) (node (lf 2089151) (lf 882808892064038948) (lf 2089151) (lf 2089151)) (lf 9445746397716005191888) (lf 3375433)) (node (node (lf 31337759301641) (lf 950352989795991572) (lf 31337759301641) (lf 31337759301641)) (node (lf 114912455598217) (lf 1062953978281427006) (lf 114912455598217) (lf 114912455598217)) (lf 15906726059) (lf 878307490654584856)) (node (node (lf 15369347237) (lf 882808890184990728) (lf 15369347237) (lf 15369347237)) (lf 6510223439) (lf 8523833451) (lf 1144037463741677664))) (node (node (node (lf 1188989885655097348) (lf 1144024264971190300) (lf 1188989885655097348) (lf 1188989885655097348)) (node (lf 4362543129) (lf 103365100175396) (lf 4362543129) (lf 4362543129)) (lf 680011) (lf 3375389)) (node (node (lf 14026907785) (lf 139651399532616) (lf 14026907785) (lf 14026907785)) (node (lf 869299194305118368) (lf 140748897255466) (lf 869299194305118368) (lf 869299194305118368)) (lf 1925351) (lf 3539285)) (node (node (lf 10671579283) (lf 17181696038) (lf 10671579283) (lf 10671579283)) (node (lf 8634004080183119200394) (lf 1099009163579523182) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 1957999) (lf 116559171977244)) (node (node (lf 58827831861259) (lf 846758103201513484) (lf 58827831861259) (lf 58827831861259)) (lf 1008921229322191048) (lf 16846266557) (lf 7822131139562495524888)))) (node (node (node (node (lf 1204357) (lf 8265006119719660945432) (lf 1204357) (lf 1204357)) (node (lf 26941055082509) (lf 1071960074803331084) (lf 26941055082509) (lf 26941055082509)) (lf 9003002017000365523092) (lf 14093884494345342271550)) (node (node (lf 11476770955) (lf 123155906297886) (lf 11476770955) (lf 11476770955)) (node (lf 9224227824150620029082) (lf 127554087092272) (lf 9224227824150620029082) (lf 9224227824150620029082)) (lf 6510321693) (lf 3162411)) (node (node (lf 46731190509587) (lf 9371846814931498893376) (lf 46731190509587) (lf 46731190509587)) (node (lf 8412670170696942895236) (lf 107764756545584) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 16443580645) (lf 3482023)) (node (node (lf 8191075032088930599054) (lf 122609506680912) (lf 8191075032088930599054) (lf 8191075032088930599054)) (lf 121509793800333) (lf 1657384043480219696) (lf 13087801408))) (node (node (node (lf 4630585349) (lf 837764092583575580) (lf 4630585349) (lf 4630585349)) (node (lf 1062952877763625100) (lf 140750105985038) (lf 1062952877763625100) (lf 1062952877763625100)) (lf 2023635) (lf 3219847)) (node (node (lf 11610988683) (lf 116559775957036) (lf 11610988683) (lf 11610988683)) (node (lf 1581247) (lf 1044949473497514064) (lf 1581247) (lf 1581247)) (lf 2089183) (lf 3375425)) (node (node (lf 2080563207) (lf 950352988990685192) (lf 2080563207) (lf 2080563207)) (node (lf 44535120437257) (lf 140751447654448) (lf 44535120437257) (lf 44535120437257)) (lf 16040911047) (lf 3441023)) (node (node (lf 303139) (lf 103364831543304) (lf 303139) (lf 303139)) (lf 131405532717199) (lf 2023667) (lf 1008911880586788928))) (node (node (node (lf 13221798021) (lf 1008908577555300380) (lf 13221798021) (lf 13221798021)) (node (lf 11289920815357025861650) (lf 1044938477575929876) (lf 11289920815357025861650) (lf 11289920815357025861650)) (lf 5973286937) (lf 3293453)) (node (node (lf 13892706439) (lf 116560715481146) (lf 13892706439) (lf 13892706439)) (node (lf 35738356228145) (lf 1098981674178215972) (lf 35738356228145) (lf 35738356228145)) (lf 843877) (lf 3391821)) (node (node (lf 10330573028832560988168) (lf 14966587440) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 128107132035209) (lf 1062957276816310340) (lf 128107132035209) (lf 128107132035209)) (lf 16846250155) (lf 954870333587488792)) (node (node (lf 1324114368157466630) (lf 1071960074534895624) (lf 1324114368157466630) (lf 1324114368157466630)) (lf 6510223433) (lf 2056427) (lf 837753097467166744))) (node (node (node (lf 13490004103) (lf 954876376337989660) (lf 13490004103) (lf 13490004103)) (node (lf 1531963) (lf 140748495519780) (lf 1531963) (lf 1531963)) (lf 104576584825608356753915930) (lf 3522845)) (node (node (lf 936836692953890952) (lf 116562057658446) (lf 936836692953890952) (lf 936836692953890952)) (node (lf 1614019) (lf 1044938479052324906) (lf 1614019) (lf 1614019)) (lf 1990891) (lf 3359067)) (node (node (lf 12550627467) (lf 116011094589482) (lf 12550627467) (lf 12550627467)) (node (lf 59928820162573) (lf 8707908142365311565886) (lf 59928820162573) (lf 59928820162573)) (lf 16040911055) (lf 139651063988252)) (node (node (lf 10994736881380117200906) (lf 103364831576076) (lf 10994736881380117200906) (lf 10994736881380117200906)) (lf 1728707) (lf 17248919773) (lf 8264916047727113371672)))) (node (node (node (node (lf 1204359) (lf 8265096191712208519192) (lf 1204359) (lf 1204359)) (node (lf 103915460059301) (lf 1153025967607234572) (lf 103915460059301) (lf 103915460059301)) (lf 680007) (lf 9445881521099733975230)) (node (node (lf 13624270987) (lf 8264979101420431556638) (lf 13624270987) (lf 13624270987)) (node (lf 12953559227) (lf 17181179952) (lf 12953559227) (lf 12953559227)) (lf 15101305045) (lf 3326251)) (node (node (lf 10182981046450943836164) (lf 7822347334334842257472) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 6912860231) (lf 130854501072944) (lf 6912860231) (lf 6912860231)) (lf 15906676933) (lf 3375481)) (node (node (lf 8191210140077751713934) (lf 129756533588076) (lf 8191210140077751713934) (lf 8191210140077751713934)) (lf 8117504253868195217548) (lf 2007157) (lf 13826023502))) (node (node (node (lf 2483200005) (lf 12482723868) (lf 2483200005) (lf 2483200005)) (node (lf 16040583311) (lf 87970862727188) (lf 16040583311) (lf 16040583311)) (lf 1630359) (lf 3326211)) (node (node (lf 13758734477) (lf 7822257251347178405932) (lf 13758734477) (lf 13758734477)) (node (lf 140200686117023) (lf 1071986464424575084) (lf 140200686117023) (lf 140200686117023)) (lf 12986944728738600517712) (lf 3506497)) (node (node (lf 1253527) (lf 1004417075240370184) (lf 1253527) (lf 1253527)) (node (lf 99135164195684672269221896) (lf 1071986461069115440) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (lf 15638241481) (lf 89620398440472)) (node (node (lf 1351843) (lf 7674584199774221926408) (lf 1351843) (lf 1351843)) (lf 8781650092566125265038) (lf 7852597305) (lf 954873085252239432))) (node (node (node (lf 4764803079) (lf 927847081589604380) (lf 4764803079) (lf 4764803079)) (node (lf 1089973376418857106) (lf 7674728321559367811092) (lf 1089973376418857106) (lf 1089973376418857106)) (lf 14564368537) (lf 3293455)) (node (node (lf 13892837519) (lf 112163071557696) (lf 13892837519) (lf 13892837519)) (node (lf 175926222979120) (lf 1153051257985663012) (lf 175926222979120) (lf 175926222979120)) (lf 843843) (lf 3457359)) (node (node (lf 7969822190145161576596) (lf 129757338665068) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 8560262138234951729288) (lf 1071971073140834384) (lf 8560262138234951729288) (lf 8560262138234951729288)) (lf 7315497005) (lf 1335324)) (node (node (lf 15637880997) (lf 1153029265873731592) (lf 15637880997) (lf 15637880997)) (lf 14027448525) (lf 17114816699) (lf 927825091356753944))) (node (node (node (lf 13490004101) (lf 1144030862041055260) (lf 13490004101) (lf 13490004101)) (node (lf 11585104749883086422042) (lf 93469226172458) (lf 11585104749883086422042) (lf 11585104749883086422042)) (lf 1810587) (lf 3473695)) (node (node (lf 114359947853960) (lf 139653010145376) (lf 114359947853960) (lf 114359947853960)) (node (lf 46734412161093) (lf 140750106214442) (lf 46734412161093) (lf 46734412161093)) (lf 1990819) (lf 3408225)) (node (node (lf 1279072873654468628) (lf 1062965521945559082) (lf 1279072873654468628) (lf 1279072873654468628)) (node (lf 100344827939107644646129676) (lf 8560226106682844512324) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (lf 7449976913) (lf 900827138461597726)) (node (node (lf 102815948431499) (lf 1153011673955860492) (lf 102815948431499) (lf 102815948431499)) (lf 51132995510293) (lf 16443613373) (lf 112160387203096)))) (node (node (node (node (lf 1597579) (lf 837756396002066460) (lf 1597579) (lf 1597579)) (node (lf 130303739125901) (lf 1153049057351761932) (lf 130303739125901) (lf 130303739125901)) (lf 974871) (lf 17249067233)) (node (node (lf 1155085) (lf 7822284265248361283614) (lf 1155085) (lf 1155085)) (node (lf 1564735) (lf 127555966599272) (lf 1564735) (lf 1564735)) (lf 1810645) (lf 3309873)) (node (node (lf 954846693886673028) (lf 9371900858127027437632) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 15503843527) (lf 1044939574134423600) (lf 15503843527) (lf 15503843527)) (lf 15369543845) (lf 3506553)) (node (node (lf 12953329823) (lf 17181597884) (lf 12953329823) (lf 12953329823)) (lf 8707854109071898083468) (lf 16443662549) (lf 15033172035))) (node (node (node (lf 10000343173) (lf 13825064988) (lf 10000343173) (lf 10000343173)) (node (lf 130854635782286) (lf 1071944682177413140) (lf 130854635782286) (lf 130854635782286)) (lf 6510288981) (lf 3178761)) (node (node (lf 43432789794823) (lf 9371846803936382615596) (lf 43432789794823) (lf 43432789794823)) (node (lf 12819325087) (lf 1153014974101405732) (lf 12819325087) (lf 12819325087)) (lf 141302345474257) (lf 3195205)) (node (node (lf 1302679) (lf 140752454778892) (lf 1302679) (lf 1302679)) (node (lf 128106595147973) (lf 1062952878501363768) (lf 128106595147973) (lf 128106595147973)) (lf 7181262891) (lf 10939990040)) (node (node (lf 1315106069726666786) (lf 103363220209672) (lf 1315106069726666786) (lf 1315106069726666786)) (lf 53331750412365) (lf 1693418338057388088) (lf 1144026468625399884))) (node (node (node (lf 1122313) (lf 918844280247222300) (lf 1122313) (lf 1122313)) (node (lf 135252279705750) (lf 1153052356423565332) (lf 135252279705750) (lf 135252279705750)) (lf 1008925627771322520) (lf 3375385)) (node (node (lf 10805698697) (lf 139650862661696) (lf 10805698697) (lf 10805698697)) (node (lf 106115557171361) (lf 17181409318) (lf 106115557171361) (lf 106115557171361)) (lf 1925349) (lf 3375445)) (node (node (lf 1269787) (lf 140751649669156) (lf 1269787) (lf 1269787)) (node (lf 13893214411) (lf 140753059151976) (lf 13893214411) (lf 13893214411)) (lf 15906676941) (lf 107215269134364)) (node (node (lf 15570763940) (lf 9002947931467330224136) (lf 15570763940) (lf 15570763940)) (lf 123709085556937) (lf 17249034477) (lf 6346391613663047041048))) (node (node (node (lf 13490135177) (lf 7379472335485979164702) (lf 13490135177) (lf 13490135177)) (node (lf 103916399583387) (lf 1062942981286101034) (lf 103916399583387) (lf 103916399583387)) (lf 1728667) (lf 3195173)) (node (node (lf 10134659219) (lf 7822320309438543102010) (lf 10134659219) (lf 10134659219)) (node (lf 117111747322053) (lf 1153035865225297962) (lf 117111747322053) (lf 117111747322053)) (lf 7047258181) (lf 3514795)) (node (node (lf 1302559) (lf 140752455024682) (lf 1302559) (lf 1302559)) (node (lf 112713566560397) (lf 8707908152260916215888) (lf 112713566560397) (lf 112713566560397)) (lf 7449747505) (lf 11543273516)) (node (node (lf 8633913990596238000266) (lf 1062926485121531916) (lf 8633913990596238000266) (lf 8633913990596238000266)) (lf 102762974726248130400632852) (lf 1153058959936684220) (lf 139648178307096))))))
set_option maxRecDepth 524288 in
private def p22945 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x45e4e48117039213641bf81e7115513660e481d713b227041118bde86ff07241bf82cd137a06cc601826f0539079e17089e083930dfc4dc89bd0366078c28986330392270c0e686890c5e1a4435181e706fe26f40d98117036e19744d480fb049a13640f680850e11079e1bf89bd0f022f8a0e4c63306fe26e44de81b3022e0734344862f0d2207244e48221044626944ed80850a7607b20e4c9b903ce27041bf89bd036618cc0e686870c56045c344862f0d221af40f18513036e1dfc0e4823b004e011c027804b0a5226944ea89a9179a0214600832703da09bc2688be105f60fe44ef41e783c6144c0db81e70e0e072411b804701e12e460d986870d1e073c4e2c00503d91c1e4e489e10be22e420f3c63306fe26e44de81b303ce07341bf89bd13ba14f40d981170d1218bc348878103d9079e1bf89bd03661c1c6028bdd03ce27125eec37f137a06cc3838bdc8c971c9432547078c660dfc4dc89bd0d2218bc3448bd90e0d27161bf89bd0366045c5f646338c660dfc4de89c50f0302143c049c59372149c4ee84d306fe26f40d9811703da1a443178689039601644d3823713a60dfc4de81b3022e134c0f6868f0c561a644e289c1059e0912319c52109ae134c26781e30a260dfc4de81b3022e301c0138047009e012c4d289d51352021431981ed13861a3c31586bd179a0c9c17d83f507f22f3c4ef4c0783c6144c5fec1b703912fb60f680870e0d2fae25085fe8c670dfc4dc89bd0366045c26984d503da1a44349862f0c661a243528beb03952f8e1bf89bd03662f7608b81ed0a76301a332c6930d162f62314c62900110dfe605837f138a045c4e081b717ba144c0e4804701e208d411889d3059e22ac5c885470cca0a5c4e44bdd86fe078a389c16d051d0dfe605837e8d2f1a1c391838f8d3209121bfc38f0a9a0dfc13781d713b2045c0db81ff001a023c34b462d8c5a0022332c00d03fd0dfe1bf838f83ae27645ee89c086ff0dfc4e18117046a0e3c5f188a8871f0864078437f86fe075c4ec89b9036227040db824b17fa16444d489df009614740e4821b17bd0dfe4dc81d713b21494351862f0d122fca08bc9c1036e080408b84df0a26146428e89d913b6277c1098207134a26f404781ff04de304c4e181b50b2226e42928bec822f045c4e4415d836207340e5852700b2277411a89a6822f08044e0865d1352045c0138031007226944ea837f13b6081c0ae89bc86ff0e44332415d836e24d449b808f01720e440ae4117840227040db811713b6084c384415d871e0dfc0ae854d1721045e10081b7022e1c2660b89a48ccb011c49a8937017217e42f38b8e86230bbc1c8831085fb0bb428383f905f9045e100865d1352045c60a465d836e012c0e441178402270410289bd036e151c08b81c8871b0e341be8486822f270410289bd040206dc006804f181207fc4ea89c304de0bb428383f9036a164407d824f0d4218ac32e86bd022e028c17e463d8e461a82302c63d0cc917f62fe84750c091b0e17783108b3b0bb417e859d0d861c243894be1836e2f82603cc0713b51c1e11b89a68c7318e43834c198e461a1a3c0c9a504422722345c6330d151a5e0db81c90a3e275428c89db138226941cc83710f0107ae0f5853b0d2e1c1626d86390e09305e02381c8982b17dc4ef4c13840e2f8c4de41eb8a7607aa2a1c5430a8a121a602c201180a2702608c6870e461a62607c4fb004a16d4606c14104c1302e10b89c89813011c4d2800d138206dc10989c913b62fd613e8bf4980f088c4e44c05980207ac4d2853b044a276a601c9c1036e075c4dc89d90a4a0734344862f0d2230044d28047039214644ed853b040e07aa600c085040a07a25ffc7250d212ff607d824897f72fc43244bf985de013c28f830c97ef184c313430f85de013c28f830e97eb151c0ff4bf3836207325f8c7230d1d2fbe2a3856497db073412586890e4a1a8a5f5c00704990e7e215826087330e7c23983988c9f1bcc3274be98c9a1b0638a86c097cf164c12b41d38362074a340c7150d012f962a8809b03fd2f8e13e89c897c314742c98257001e07223c0c781039214645efc58313b52f762be89dc97b7125c22984c897b306cc02c81ce97af1cac3384bd58a522e725e9c5110a712f4628b85fa979f164c2d141d180aa07425e6c1e303ba2f2e289853897931c6c38e86b28d9b1c3c3664bc7895611641f284c8978b14cc4434bc38032002c28d830e869312ac1ea835f07650cfe1a4833f08752f062a485728bb7176c2ec84fa977f2e7c0cb835982d200920e8c52503a10d561ac842706a9152e17784050a360c422a4c54b0a92121a5dec45d02b12eee22e815a97731bdc5dbc7270dc12ed624983fd02ea1b8c38e866a8db319a439386f68c7718ec36c4419883e10643054bb3895a0c641af83d307652ec62e881f105320a425d7c4ab07be12642634bad8ba2180a5d5c4af0b66175c30e823505212ea6338872b0cbd2e9e25481650b92061c5d2c60b0cf21bfc3994ba38b6a13ea5d0c551090d057614681ff0502121a0a9c15d0856054a146c27f013207fa145c28d090a0a2a5cfc13902ce065a5cec50f0a712e6e2ad855f09f52e662ae856109f52e5e0b58190972b15ec2bb8b5a9727128c21f848b09712e464ee89db0af227025c7c08d0122121a5c6c1af0381) (q (ReplayFast.packedGroup 6 0x317a652c5bf0e2e1ca639584a70e52182a624c4ab18911a9638a86a49353123c2e48163054e26a4651c41508262e92650c5b3095e159c163861c984316241d2855318412fb62e584af0b662fb264fc4490b920a9c4d44407826606642034c2b89620c641ed8c2a880f12c41648406993712c464d4c9d8b96045e25882c9022d326e1658190993302d401243fd87d20ff264bc4b10936116c0ce84ca880f03440ca4303880e3094181856498bb12a462e4c95883e16fa649c68f0d61324617b8b7a991f124c6384c8d862a0cea645c1a7178d18d600486f30c6932262478161187f12a461f4c8782520532205c3ed093e102a0aec4af02b919a637b87270cd205e25ddc1371775321609b843a98f31c6c38e8c788da71cac3694c838a923206294857298ff11b42318176984b0fb4612427b87da09ea386c70f0e1931f625085fa98f70c0c2034c798d660b5a63bc2bb18eb04fc0b58c73896203440cb4c51888a314237ec6fd0dfe1adc16b4c71822605da319c4a90c6518be150812905a218bc4de4bab857a05ac5d58c6898df1724636c2a7174b129c5d24c6b80e216f24e1c4a7138531a6258813f02d6065a633c35f090d096e08c802484b3096421c825a98cb31042dc4ba5974a0612629c5b318a5318e09b845702ad314e257862118a5318606680f482bb0af40ae4c5f8b520a8c4e14c5d830a18bc16a4c138252058413384510926044c609454b8a960b4a62dc07b177501c65db871880d301c403480248d531c9c3544c598ad6315a374c72b0dd2108262bc5ad0b6213ea205c45708151ae635d86b898ab1cc436bc70f0dad314e2e5861698a3044c0a64c4f8892123c25c4c4d8c4a3122625c61f1893126c2654c47889a311629985be93ab176c4ea44b5888e0f3c25a49d585720a3c148825313a9310e5c780249883106c19d4c37852e30da600c0d51765271624789c48ce31abc35b872b0dfe19c437e8c0103091e061f68780987f27140948701030a19ee35d867a987b12641f184c89877123c22589c5029a1be4331c71d0cc530e61dd833a986f17442ff4c358d5e1adc39586ff0ce21bf40c28465097118ce31981848a97152c3944b9789620afc5cb4c33895e0adc0c884850c2d2f7e5ef8670986317542e984fa985f011408e801b017130b61f885d30b2930ae06983b298530fb424e840a984f0fb42054c2585fe101a611c3d706be0e5a610c35b0739307e0bc8c1d813e03b260dc3ed080d305e37f86fc839f15040e74c1582c605da609c14d02ee19863478660880b0584094840503092ea65d4814c981704a44de4c09895e0b2c30b4c078ce21cac602c6af05a5300e2b3858c9803105425c4bf58ad615b427d4bed858e185a4d2c11307d226925f1c0bb17560eac0af841d030526a625389a897bf1cac37a4bdd89620ac409f8190935312e437a872b0ce21ca44d44bdb82d203140c749b7888a0fa44db49df85a21bf437f86b693bb1bd44edc72b0e51274e15d84b113a527560fe84fa93a704fc5cb49c5889612e24e1c60b0e521cac4e0c6af05a126f625482a102ca0612370c6e10d931c9c36446e38e3a1b8a4dccbb9172526de1ff814d0dc21c9c33049a9830a107c30549a7857a185a4d2c3ff126f1b8c38e866b02ed24d629486148cf31bfc33c46a18db205da347c7270cd11a1e37e86ff0e3d18ce168862f8ce2152e39586ae880b05dc338872b0ccd0a062558bda838300ec0e0427b893a0bfc204427184ce11440a7424980c6073634387230c7d05762eb81178b66185a003c15d1386045c4db81af126a24dc4e081cd000e08041018211041e26f44ed89a5139206e42a38b91011e0a341408709049226a401b80fb04e2070c33e87230d42093c2c88c1484e3270408b89b7000e08444ed89c90a123052124c0450171001e4dc8117136e05744e181cd035e101433e87230d0e1a840e580070491073e2868564839b073c4e9815d138609c44de81b904de270408b89b7035e26e413d89a7046a277429381cd0d0e1c8c33e854b134a2e444ed82110809152e08b89b7041e101213dc9c1022e26dc4dc815d1386073c4e98271137a09bc0d780bb00b209040e5854d0d0e1c8c33e827b080913660dc808f043a07fa13dc1b9022e26dc10784d9011e26920e7c9b90a9609ec4de8117136e10140e7867d134e1c8c11b862e8a9709ec4de8117136e080c4e0427b822e26dc0dc8233138227742938bf30d0e1c8c33e8405041e08444d289c913b609ec5c84405822e26dc0d781bd037e009c01d80370066141428489d5135226944ed89df0722152a0aec9b90c66101433e87230d1e1a1c08b89b7035e05740e681cb137a134c4e24633938218cc4e44b918a8e023c10f81fe93c302642434405822e26dc0d781bf037a142420289de8eff06ec4f046918a7a27620e7c059035e1a440e784cf09a606fc3bf89d88d2306bc34386890e461c9433e8691037e13444ec49e182062f9a4ecc08703d91e0624b840a8eff2fc433e470987020e4c2434707808a04722acc53b0ab11a8e18e802485f70bb41fc82fa8c6706ec08b89b70402083c1018211134a26f44ed808f17e9101608b89b7004e00ec01b89d51352101408181228c5f2774293853d172118ae04180a489b3045c4db8201040607fc4de437f8a0a2e320f3c455087507260b7816d0049) (ReplayFast.packedGroup 6 0xbdc1fe4d6f8d0e12da0a6c4510dba198c2df841f029935b604381e89ad70aac0f882909ad307c41134bff88b2132a34dcbff0d35359e2478d5588921b62659c48f19652eee2478d550dd501fe03f826d177535960b181789aa30a5c6a84c6f8b5204a40b08c6e824b1ca437a4121824a003c0904d6382261c3a6b0c4931aaa2e4a6afc2970552357613482e89ab322ac0d58d589ab711041b94d59915e1fa4455819f105a22c4089849317261bdc3478cb310f5355e28685fc8d43044c24986a09aab1bdc3478cb28d431a844e24d5385e6121a6a8c2ab05d1353e24584b69a9b0abc1304d4b8a3235260238bfc9a8f16a42de407783c601bc03b80249a8b14d429b84fa9a87150427d4d418ae2090269fc5d7051d34f62b8861c9a2b059468a46858d8a1a1269dc517061901c603885b89a6b1b7436584210b7e0cec09382651a6918de31b871e874f0e9c0c146d98db212e269cc71f182e12e269bc5d70c3934d602f815a87630c641d84cb580fe09b465a4d3388d60dd2698c35d08dd10e621c81569a5f0c545d34d2d891610fc1e482f719c1338e67183fe9a570af430e4d2981960172693c07902a5349612985948d87147c3614d238dae1bea1d3c41d074d34861df8ba69a3f159c30e4d1d8a82159268dc2f50b2e306a68cc61f1939345e36b87310c1d31ae63583fe9a2b0a9c6584d1380920c32688c3a518aa182267bc43903210cf61628190866f113c2cb840f05ea0cf467b83369a1f12041ce4d0d813e0e72368c5b305921872336c6d10cd9342e23681749813172c6044d058b523412684c0170239341e20f85bc9a0b15a43044d0397360d841ca4d0188d6182267fc46d0c1533f60fd829097db187c5f6471d88a61c7267dc5a90c1133e600d811c99ef10742db814e99eb0fe42dc4cf38b9233c62d4860a8a9315241d7836699df0c641d94ced86c2121a38dc1410e3532f661282ff197933ae06a80f499d304a40b0818299cf123c25c81610dea2f5c0c14ce593ba12e2671cbb70dee12e21b9c2f707fa0dcc36886e499c30ff45db86f7096d1b8624882f70dc20ff231dc3a50b1218ec38846c9866a1b241b94cdf8272009266ec0bb1839336e28d830c81df027c05d80ee99b30d7c1d84cd78ace02ec18a83aa99ab02ec0c14cd38a022e325dcc4b717720ffa26dc63509b5334630f815c999f14441864ccd8a521872665c5750749332633186dd08a232546284cc781be01cc3794cc58ace0902661c08f0171308661085b8977f1b745df8be305ea165c2074cc18a9a07fa64fc04f189f147c5fe4c3b8b96185a61ac6870499308620d833497c714cc2e04bbf8d961b742998335083616fa5dac5cb0c292e9e1ae83a493b3013418649a586be0eca395c379090d1c9e2b483a4821b1444185402b80560434392c0630c5a1902391c03f0086102238ec497098d1c6e09d80248e2b0ae45f14303894a30820f5c3ed060506ce0d981ea8e1f128c61d4703894630d2202c4a908091bfe24989a48ce3128c338459d8a0e1672379c4b1177d1bc61f48bb48ddf059464f46ed854e2e9a0e0c50b03811bae2518c4e897b06c44ec41878952061a0e5c1b10395093625184bc836b06d4126424b836a092a127c1b5049d07b60d981ec83d306cc0f441ef836607ba17cc2ed05f106fe0d781be874f12941d343ff87d20ffa1fdc3e907f512ee25184ba8c17129c30541838952060a306c4a70c1918262538608875712941d543a5894a0e921d4c4a50751070e0d781c2837b06bc0de46378dfe18da318c7150c61190e38a86428c5b1c9431646bf8e4a1afa33fc7250cfd1b4638786d088431c7421046dd8e3a1c6a32dc7270cb503f639380fc8d9f1c9c367446f8e5611ba353c72b0d4d1ab635686dc8d8b1ab436246578de6195a322c6f30c8918a639186288ca71c8c32944db8e06136a237c6ef08dd196e378846e88431bac21046378dda108207ec65b01f9002631b80088c6318c40044cb78b5231b62e4816518d931ee29281d2896b128c25a41858952061225bc4a3096d309622a849d1849183e253860e98d3127c63d4935895e24d261ec4ab1879312e2578c4a989b12ac62642fd80720bf2348c1b30d212f3e28e8bce97cf06ec5f3430b85de0c2a2cac3f10b290a360dc828c820f0fcc08344cd89561332265c4ab0995132625584c8898f12ac263440f87da103a204c3ed081110361f6840c86cf0bcc1b3430d85de0c321d9c4ad07650c96178832483ff06e40ff43b5895a0ed21d8c4ad07610ede25683b6877312b41dc461d895e187230ac4af0c291866257861884af06ec12b4195896206520c7c4b1031d06462588190832712c40c94617895e185a30dc4af0c35314e22c8cb6985b0aec63442b38566314a2d6c5ad18592e460dc8b9097cb06e45f24baf88b22eba5cfc4b1173d0d2606a8348832f12c40cb4cbf863610ea65ec5e9073132ee1f0835298f70fb42d08c7a926b16c449a4cb98d5219ca5edc4b117b532de255849907be132265ac13717791b2636486ce996705840bb49a7895e175c4d346e18dc20cd24e2c4a31389031606280cb004912e625184b8996312a40948184995f124c0898c14995b0f0c6464cab879e16322e7c5cf0b9a13ea654c3d70729329e23b84850c051b2e38e86ca8d77159c11d466f8d7619ba62fc4a70b92))) (q (ReplayFast.packedGroup 6 0x109c1db4e8983fe137c5fe4e8785e20fbc21d4e858aae162a741c48d09693a0625783ed093e172c5c74e7f815e02cc0124439885210e273ec0cd1cf1397609b8e5d02b539ee5878b1907f2291a73cc31d00b939de15282a31105019e1f484910cb501963b3876900490006032800100cd16ee2dd84130b8131562b4860f18aa366a73ac13700f209b40ad4e73858e36ae2d9813704da0982624c2bf1b5530266248429181139c606a8cef87b633ba737c5a90b9215a46884e6d862a18ea68fc31506ba0fa424882f7066a1b1c369846f074a170c68f4e6b827e0b140ca4e6981aa15c41db4e6787ba1324213842b0766120c0c74ddd892235c26c3c4ed037213cc2b9823a988b111c62246e188821b825f1c44717c535fe1028dec96e7122c5b94d7d840635fa1f5cd871af903f61f580fc832304cc0c84c9b811e37720e0c13f193506be0d781c099c310fc2458ce09c7b114c71e41a988b606a215bc1a3056d31a622a8c689c9b17241518cf08d5709cc35586a90cf21cb47264e65980e061a731c4b5079e1bec386858e83cf0fb40f3454987860c541d24097890e025c2a44e6182d612c42e884a1090d38fe1ed8e3e9cbf18940be4da985de0bc422a8da89cbb10a412f4e5b88a6125c60d4e5985e60bc41ee80d50765395e17782f309320f8c1ca4e5585de0bc422c83e51b512dfe5bf8b290af22e02729c0bb00be03b2728c4850c01393e29987489c9b0594725c2a71c93182c723c41f0309391614184869c8717443004c858b663212720c5d1090d38fe17782f100f611741a94669891619a46a743658f7e1eec17b87c4819303241b283b286e70c5424a844f05ee044c1fe86e10dbe1b4c1b94e3d892e102271dc2b904c11bfe22286fe987f116c625497188c611b461f495d930625744b84e3985562e42188c0490a2e0c4271bc07303b938d603581dc9c670e0c5fc41d1836207424aec20312b938c600880b89c3326644c1821112b9253e70886008dfb1bf45c9494b9296255c108894e8d273864349493d927a257410789829c5f190c3494e2d82ca32c2715c079035938a6322868289cf139c2b24e278ca6030a45dc3711175389631385fe9133227c17b88988d2319f45f886909c4714ec0f64e2180a6018270fc07903b9387632780a49c37122c3774e198d162fca70bc0551c01385604381ec9c2701540e94e11895e12ac3134e0f8a7a07b2706c0591c01382e02c81ca9c1301640e94e078cfa381660c81ca9c0714a425684af0a8215ca700c52703a531ee02c8c7a9bff058424781749bfb16a43764dfb889209326a7c43f1a9d37e6043869b8d3609126fbc0330379132e22d84ca9beb080c6f9c02d171937c60198b8c868f0d1c5fc469b8d3607b26f7c6c50c8d37b604281ec9b2b0ad46ca4deb88b6069c61e4d95833e36526f4c0d71859379e0d282e68127040404980249bcb111c1264bdf8822107425b8bdf0309378e69183a493bf123c4ef84b89bc327f456082151629377e021851106960c3255bc5470a32086c2b24a93956e2a4c2c18ab29bbb086402380b89bb714cc3b04dd98e1a1bea6ebc3270a71146e28b851b0bf9375658d8ad1041e284a565caef1596080c5894dd39596282c1078b129ba312842af860097a3007c00980b8977314cc3dc47c18f820f3c1e687b48f831ee41e287c096e710fc5dc4191833606425a1c53316bd06a60d48c4c964b2b24504820f162113662a684d8940b2d0c6188a0495fb127c2d08bd118352b5e56289f704262b5a56acbe50a9a0a342434a1795fa2c941018207040a2b545b98c31142d35be6b785be9b9f1254051817a9b0b36145c6417d892e114c265417382e611940be4dcd889212e26e5c48d096d372624683cd096d371e025840e9b8b012c02784089b872cbc0748a00986b11241e78c351889370623583a49b7f1b746234aa798362a9c6134dbd984e306c0818aa7809a0472534c47508ee0a424f8c9f114d230c4553427b88aa09ea6ddc19f1b6136e62b28db789ce14e26dac045009210226d9c533171536c66d2819286b314340f04193818a04f66d28195032604f41ac461b98ae186a6b9c0c7019a009262cc07300d60092618c0471ae5186661886178c2e316430c4daf889612e2619c19f186536b624083949b5705ac0c943218a9a15ca067c321019e0eca6d4c07d06a52af61088abc9b4f13bc2d14cb9997209ca6d2c16702720642671c48b19c51a1634282f89b4707c41164da18942158c3004d9f82ce121a6cec3bf1b370d741d44d9983e20a2a6cbc5d1051d337e2b4860e999704f466f472787960d7418a872686e70f2c1ae8ccb06e5365606881929b1712646c5462387ba133215bc623056d30ce15a80d103290ade15b84cb085210ac61946378c6e16fa67bc3dd14750ade23b8475056e33dc15b86169b2714cc4734d9187c623b26c7c113148135ae14a8d6a9b1b1b742df4d8b87c613326c4c4ef0ac93616340864c9b07360c6c38d8515c5361e101820f13f1361610489fc9b072b046becd7d15753606101821115e135fe1058b149afb08144fa4d7b809635e628e8bfc869b11241a64ba982522ea4658452d88c612e21a6c44308a2205a1a0c34d068210ea295c52d0a5610ea6bbc51d0b45355e2878d56824b049425b4d738a3235ca6bac53103c135ce1128bfc9ae3) (q (ReplayFast.packedGroup 6 0x174402b87010d721d9413287430e7e3b5403e856b03c609641298d4480af11243758b9300ae12e23b2c07d0eca26bc7748a728ecb0b5c14c875984861fa23aac62715491c5601587f10eaa1c5437587cc8eab1d5413287cd0dd63c7c37a812717ae26f23aac44913be1f3202bc48d0fb2015c12647158dea276c72687fe86330c64734406d80da0c160a08e7c805703d43c3802b0892099c78e83051d4a1bac126881310da0eec612827b05fe165c0848c870c0a1c842dd853100fa0d52182c2671e3a04a418288451ac623d2182c44904ce04a437c8663029e017c64381090dba1e1c634849f08aa309c2048597060a16ec298862703c22ff4088c299154900ae22485d100563a943758b93049a015c1e3879280af0eec6d483c71daa31a42b8856b0ada21a43b284fb0b3e3092015c267089204a437a86f70df22f5c3478663029e017c3c8844904ce1be436e8663190e04244d38129029e017c38086b90dea1b4c5eb85d102221d543ac8ed50ace15c441f83c7005620f41f08715151a090c416402b878e112409486f90cc6053c64386f50da634846cd8057017a00aa088c2c10ba212a47958ed51066159c2b8829903e2044443749a785821744634849f08aa309c20485970b3e0bbc2de85a5134e18742f68bf510c306ec0dc828a90271bac5c988768f273c34437479182c2123c66e478784ce18bc78e88d304ce172c09488370f0e1e2c3878d630212233c76a8c69093e11545fa859f184d1c962cf8f228e2b0f8478c40f591ca03d43fa411184720f1c38a40f59e3a239c4098e9b1ea6174409480f502c21bac38786f50df21e443c9810b02222f5c3318183029e3b542b8805311c202f439240f590263a6c7a985d10b660af430e80f5049a0f1c2b8886081eb16cc2e882bd0c3a159c09484a90dea1be43808bd70da6198c35c814f00be15c443083c701ea3cac4188299016e1c5407640f590c2217c1f38d9b017603d27a9cf5313be232275dc1291d75204e224845110253d4e31788489ea3033c0e44f4b9e96103a7a7c68f19653d3628b851518353d2e0848cb29e93011408f49a587ae2692491c3cf078e248a7a3c72f1e8b1b742dc4f4386120e5a66ac15f19a935c61e58d709e830b4c64981789e7f0a942a5c54b1c993cf62968cf09e77031c0764f3999263cd279bc3e305013cd624a80a302f1277e15089de9e6705943554f019e020b42683c6dd0b2e341a75dc183029e02ec75d4f31860e103a797c35f07ae0e6a796c10902993cae12182d69e53218c1de886e8e470c143918db51b8a0142793c1f10471301e60381849e4b0ef46974f2397ea3b52790c185024e3c7e2d982c704c13c7622482a50b5204a474a89711e271bd47898ba499bb05e466e81829e3702dc1cc4f19816e03da78bcf0b1d353c561838e5a9e27119425c4de3862a0f0c6f14dab857a36aa36dc6db0b193c462d982629a0f10546834f019e0218ca787c45b1ce93c362b88ed49e17115c73a4d8d883e3632780c6b3082a3c02784c37106691706299844d0dba170420d8c468d9b0f2c24882f70a661b3265fc5b5197d3c1e39181589e0b16cc781c2bd1a6d1b3622686cc9dff04dc13681589dfb09b46934e858d161932610c2431d091c662cb85b88dcb3bfc406430d97f23bf418646cd87f61b945db86cd0e3230822a8c55106cd3c0636e8d069dff0bdc086478188a61e021ecc45906320f641a946a385e21a8a195c32b08413bf628b82289ae312442998d710dc22edc20d8719188d3b9e2e78ee69d3b1c5c62346db9d3a0b5a33dc5691b361b6c36b867b0e62060c2368cfa9df714cc46a4d1b8c9619022e0c6dd0d96170468d83349dab16cc163861c9557099c22885a9054a3b52086caab021a2aba20bc4170cb53be61ee80ce9def080c5684ef5918e32dc46f4ef38a1a14e2124c1d100aa0922778c5a1184d3bbe2d085610c053bb615c82409d272f5c4ed8e929dd714cc1e5858c9dd3000402a8e059c0a18fa773c6010bfe167c5cc4ee584ce18ba771c4e509da14e2770c4e309d614e276fc52b0a713b761358eaa98d7110c6354edb84c209642d782569db3276c30746c3809e1b0a76bc51b06153b562de871717ae276c67f8cb099d70f6c6754ed380fa078a768c04b1d6d3b3e08182569d9b16d42d78b989b1313846c44ecb97ca121a764c54703fd3b1e0db81b9044d333e1a28cce9d8b040c1474c6584d20b9a54cc44d0a660f2c632425d885210ac12e49b1953228f40a489b09d870964130813b04ad3b0621284869d7f02ec11c4ebd8a2a145c2074925888611344924ebb80be03d275cc3bf1b953ade28c8bfc9d6b172c3004eb38b5231b2758c1f104753abe04a82409d5b147c6a4439f88520e7a679c2a719e53aae15782e681930c640644da789be369a754c26903c53a9e0fe81fb181d07ae301845503d501de0dc81fd03f6351403b4ea5891a36ba751c5970c053a86214842b1c753a7e2c68e9d8e1a1ad274dc2670fe931b60948c6c85ab16dc16a49c1854a270474acbd713b63a5274cc2a50c6611b44e14e979d1e2a82699c4631a65317612b82629383099c4e047298b520a9416a8c5d0d5e11b43944e95854a3a4e678846d19613a465438b1b098a2c42747cb65098a2d52746cbd713b6061c2368cf09877187c61d4e8b86ba0c5473743b78992) (ReplayFast.packedGroup 6 0x155c2e186dd115616e414c8ea286cf126c5e388070a660f2c2e5861f189605f42668429101a0f7430a86cd1016159c2cb835d062a17ec2a9863a821b00ac46b802b11f2181424d8bc717da0d9c46a8451025212a41e58533021a16a4210812111b623640898cf6821b0f2c48f82f706e604341ee891a86cf00ac46b83670c0a2fb4015828107ba2364254802b0252114446f85a908410d9e302828107ba0eec1f68bed0252126c5e3802b121e1e4448389090ba219ec05d890709560ae4776823903f607c40fe8367115615cc243855709ba09fc2b28e969227035477647cb81761f2a302c60500561fca302c8f90c0a00ac46e812902c200ac4e28c890dea1bdc14f8bd70d1e060c05d8ef511ae08e40f889b28e1f36d405c46f1971e02e2302c451025223e40b0802b0e1e2a644898915123a044c17b8ddd0de21b7c373809f17ae18140c18e530295244e01585cb138a1bdc3478cb30226244c1e48ed50ace15c45d28916953300ac46e84510252058401589c50dea1bdc37c8bd70d1e198c0c180bb11ae2a640a58dff00be307254cc3c90cc61b2c36e849f021234e40a4833715311c3e47c802b0e1e29d646e89c50dee1a3c659811311b51c3e01588dd005604a40b089c519121bd414f8bd7030602ec46a807d0e1e099411c80ed19360772387cc6908aa127c2e581290e1e0424613878d0f1e1c924d9cf35115526be646805f01da26bc05b81fe926b12841f0807d184a0bfc2cf83550a6a340c6a2442187961c9c2b4835d062a1b546888469084124a6613840f08aa2fe247cc02b107120ce05d82408f23243c65b88f88ecb231c4948e2c8eb30f3c1e689068b571aa413a402b805601e473a8efd08ae16aa355c9c30f220b422d5c26d1cba077408181b38096048a02bc2f70f7900ae0d981610056015c49a89b304ca099c3b287ff0e861cfc299849b0d561fc415c8a890b561d62355c44d064e39342e48cb70e5e1aac093841d0d96091c12f84290b6a13244198bcc936724d402b81b302c200ac2268ca5054a1ffc299844d054a0a8414f88d30f521e940b085ab11663cac35786b10d662f5c34786631e6a364475d45ab853207c42d58a9f0a5208ea49ac057036600ac2998627126a099c3b287fd0a660584226848f0dd60f3c37a86f917be2f5c3658185066a0cec097802f00c218fc60c81cb14e924d655a8a9b03b6075c54b8a75136629bc121802d00aa072c344867f03791f2e2b38eec8cbf24d47798b9d0bf5015e5f685cb036600ac02b82670ffa09942d9853302c21bac1e786f50df62f5c3868f21053e0b3c601861c80af00ac29981b302c21134319829f005606cc02b85cb0b66197c30e85670a6615c42b687ca9067017c61c47cb8f3a23c43d085ab078a22c479582431d3d015e01581b300ae197e2998161089a123c37583cf186a1bd437b86f9083e106c5eb868f0d96060c19d80bb00be307a02bc0570ff906ce0d98f0f0cbe210a3c3c2c10e730a646cc465f8366197c13281371cea10a471d802b036639cc2268cdd0dea276c41b8e4d10891cde2d98d2a8cbf06cc0158c350b520ede73988448367358c0d9802b089a197c3ee85330b520a9454e8c470fb61c5c24d83b71db1197e32f88448db7090c16941b38056358c5548cd103661ce439b87db186a0f3c2d28de50e020af435c8d371e561f2c2b685aa836706cc29985b3057a34dc2b3876b0eda15b42b88871078a16ac3c386da8b570a645d881f102da0a2c11c82530b4f03345cc8e7f045906ce29983cf1bca1be40a683cf1bca1be40848d390dba2f8c61a841b0a661134365833507f2141c17686fb0e1a169c2d585a504de0b0469b85670b12163412181b310660a640f88a7a9a730f3c2268d389ac7099c3e64aa98f9a18bc5548bed109d2aa62268d630f9e14cc5544d63889a04a42998c35079e106c6f286f50df22f5c36e86cb029a26f45f18d3d866a04241fc884d1a73127c5df4cdd879e0932608cc11039532ae3178850994b14cc3194c958a6632aa61dc40919b6309a554c3cf02ca0a845548de4974b0c546f286f50da63482554c6f50df22f5c36e8c95030918ce16886331b1a1aca54ec5a9151a16fc2318d38951b16a46524a7385420a9442849df894202dc2b18f2e92530a7c69e43b78ace15a43eb83dd01aa0eda32fc5a91d2a3a72195c2670252113425485a91d2a0a945d287170cbe32c423485bf04e20cac33a4715854a24a4168402b80563c3c38a4929889224a24d7ce811e75269e14c8d6892531abc35b89db182e3cf238ac715005639d41368ea09027094409147938376098a3c8c6b10d1e31fa38ac02b00fe00ac38a88e511923c5c73987928e2b1e4446487150892277c62f88668f27239c70d88e28f2339cc015471598be24a2015c02b09362f1c3fa802b09362f1c5f689c111cd147e1608c4b085230ea07ac5970f0100ae01580f50ff90c162cf8d2481eb00ac07a89c111ed03d638a82c10056174407a8ed50ada01f41828791135a29c402a81cb0d1a19140318027005e00b45458a6305de06dc28f81c917622ff23c8c79114e626bc02a81cb0d1a19140318027005e00b454e8a6705de06dc28f81c913a91e4614c824311611e1e12188348e2b00ac3fe826700af18bc468402b8e2a00ac07a80570eca0ae43138aa88ecb0a943ff40578582)))) (q (q (ReplayFast.packedGroup 6 0x182a740c4a10ac636ba1fec11307f903be0d680ee9cfb067c4e9412b80a604ac0a54e798dbe1b4c7924e75833e0b9a302c4930c0905d6249811302e939a6081828a9ccf068c6264e5d893e121a729c6310caa030a725c6f70dd51ca609482670e510c06241847707c20c0405a8396983b06ec12c44ff89fe307225ecc1917e22f6426984bc9c8f0b2c06b861d090212141dc8437032d38ee6c18227115538b631281ab02f927865f2854713c207fa714c0d50481360608487808ccb149429d86649afb2fec0f64c85837606e41494135895e3212098c13102692e5622d81a71ce92b065608b9516a615d45aa4ac196ae2d742c08b6095772aec6c08d7d15c52aee5608acd040e2aea70dc169031d38562d48f4719e537fe13e82569bc3141410a8df0951b16a402d419188a22a3201fc191032a00fc214826099ff369476d43d582d60f52676cced09f50f5615f8bb0876b0f541da4ce58ad23cac35786b113b61a3c338cc7f19f50ea61d486f48a5b11246728e4c88271abc296867113b6104c67f4ddd8b52099c4e14dcf84162bda5efcbdf0d6e1bd26e5c26718bd36be2e882990c011a5631a8694980b0a943068c049b4704fc6394ca3877e372c65186f49b330aac0ff46658cca12f26c8cebd081e309c1c884551a25363629d8e1486d70dac19782f89adf08042b24687805e1a1c0314d538186195c34a4d37827e316c24281969a6b0f9422c84c68997069c2654c5582ce063a5d2c3dd174916761e08c548b2316442ce4d3193a20cc45a84d2d8aae0be21b3c3c106cd30e6080817088230aac2084693826e069461c46879c5206ba26ac4491add12d634786f7097506d62248ce682b706845e34157983218f470984d50369024e34981e880b7112429984b50d0e16e201fc15b02ae016c01f80929a57349c03c865d03b92cd66958b350af62cba695c57f0afa2e0a692c1331865345e0298d038052018a670c4ff03a20be435f868899b3338466c433b882a107419d444f9d5e07fa0a3c44f083a051c19d472388aa1c8a2a7c54f03fd34066fd8cfd93ba39321d4c6d313b60ea207ac10901e933de10b827d183e095c00d8e8899c333846f0820f1419338610a821113f9336656689f51bc132962e5849b0c3e17fa388c2991b45104614a82e6874b1c2c38886d3182e12ec126846108220e92651c4a5091a34c2646c1010239319e166802a98b716cc30e43a987560ea420d8d00988707140f04ba581a62e940d0847308ee0ecc21b818e987309ac62d4c1f801e003413e821703fe13be2778256983b0cc417c4c0984363ada601c1a51ce90cde0848149066d10160898404830f0594150818697bf05942e48ca3049901be0378e78977f187c6044ba58342399a1fdc43f07f52abe2d78d24924b11244924aa98882377254ec44d1a691c0e2268bbe86e70f041b946b782ca276c5eb85c91c95183e15285690c1915be2b78b9a8c1b2f5c4ed860d0c1e11b4723452d854a1abc35b870313b6305c296841893eb084c4fa4a998a26197253acd7b1da2180a51dc27904c126ce6bc8f3117f926be17982ef073902760fd809c92e3305c33c8daf08ca32c2487c5b3058e1e4c791490d84ce1ffa485c971025211242d48e931e250c661ed831881930f6c0644909857235cc0ee825903c608e412985131d4d241e1f78d5291f31a046f848078a6616223c8c13704da097a3b2c26d1c751cde06a83d7076b0d7c1da47278ac6180a1fdc48b07f51b362568c66874f1b4c5eb846d08d60e9a350c4490a6633741e786f91e5a2efa30ac04b03b9041e1578d5c80ff0944083402b805603bc30a8deb11ba01fc22683270c2a1284077802b1cea3bf42138457021220e4350809f0a660f3c36683d706be3364557839b0dcb14a477946cd879e14cc247844d09721bec38686f90d961bd436986a1013e12843668ce111b20bd418a83030ad239cc46f46d98a66398a366c44d0942245c2998315066a0bd418185670ad20ffc48f46a1891e1b646ff43ff8b963b52038c07107fd18560778f0f0c2a00ac46e4135886204d4621431f863e10ea33dc2991b9e22aa30ac61500fe03bc01588d711b634b40848efc8c2b3c2c07743678ad2345c5d3407f81de00ac03f88d48693072467e8024850315a442b40ef805603bc3f9410d8572098a077c10d094223e401580ef178e0f8c61e8281084e048446a88db022628ec1e2834911b103be47c802b01de0d9c09088db0226189c520460582260ffa1b3c0ef11f20434015836711ba114409481610952271437a8ef511be2f5c36989db0b52060c05d8eed0ace1824234846b0dd2152418989a511b10d9e46a878d0f1e24d2077c8f9005629d401588f9021a03bc46e85cb0e6e16cc18284a1138a1bdc3c6878f0d1e2fd42d0836681df00ac46e85b3005623e408680ef0b9611440948161138a322437a86f9053e2f5c365861d03061d942b58533079e02ec46c89af047103be08688f90056181430a83e100fa236c07789c511b903be08984930252058437a86f717ae1a3c0c180ef02e918560b0890d0d42242a302c10d005623541f0827b1b5224d4210c011004204721b3c3071e950436015860509362f1c0868809100e0f2c29983671022108440583dd05021b92210c5a9089a14cc1e5835d062a15a43938e8b0c76344436a88010aa6) (q (ReplayFast.packedGroup 6 0x1ed46a7848b06ba1bd43698d211b36107420d80bb00ca2ca45c084d50c260b3c5b640658f721edc6a786f90cc61bdc367848b00ca160c59686130c222c7415087350eed08fe3e083e71dc21e5c5c18bb90a661edc3da8d4f09160d7437a86f70df21b4c3678663166a34846cd841d01762cbc2c1806586ea027c078805f00f209c4727401f8f820f9c3cb82ef09e213ac2b98627170e2de42b483648033019c770879709e213ac36c87b70a6600642b986270e761f1200cc78f00ce128436c87c312461e0c25887b70a6609bc177801305e6008c00f80190c0e172c483806502be1bac24786f70df61a3c3868179047e34323c1c7c304de1dec1508bdf0f8a12bc53046d98f1e019c3cb86d90f720f1c6a786f513b639343dd86f70d1e1d846578e730e911b6636c875a847f13c400f85530ac6398c2c481ff0486159c11f87828db31e3c03386d88efb13c427587970f8e15cc313873b8ad22e2a36cc6d90f411cd65408e7308bd1b66249816309421e5c1e186eb0cd21bdc04f868f135e32bc2a985630db2090c6288e730e75179613387a10d421e52033c067095609bc2f242d585de004c01182d48bcb126c2e5861f172d0b5608e8e3c80cf13c427585731dc21e3c13787970046007c033817105aa15a42f28dcb09560bcc1f78e4f09362d7424345e5834e3a9445f877685ab1df47728ea50ea1019e3c784f109d615cc2558ee10f2e0bcc1f7849b05aa121c0af85e50b9239342b4872d034222fc39a806715711cd60d08aa280cf129417785f10bda395c72d80670f69179677087bb0a6617940d08ab48bcb1eec2998797078a3b8417785e50be217b472d82ef0342395c1b28aac8bcb1cd45a942d585aa1eec29985e50bc2177c5608735898a2a7a2f2c76f05de004c0118c9716be1d442f28e5b0f8a047c0898a5c85ab0a8c72685690e6a1ae40d08b5d157217842ef85dd16c22d9c2c182d496bb2e2c2f08b5c94c3172c5304ccf8342362a656caf71636081c5b24c519a021e0a11fc2cb01a208fa09ac3ef05e2115c09a4c4f893e10225f5c1a11e6d2f6671e8d7b1cb52efe25981ac97430b2469b4b97822e29821b9c76f0f8a0dcc3dd4ab397f6388a033c35d00ce1eda54dc5d1152b12c40b5890695170a5c2e882ef002613d401184e30c4a17fc08e8e3d0b452a160cf8e6a950312c409f8e8694fb111c6564a2788ee39424eec49f1835131e24c84c6917b126c26348b589fa0cc401c48818b262f9c7618023174521fe10b827d1d1121f629d8d7e905f172467889dd1b99206e2b48ab88d2b05a466043a9878e15a41d4465b8cb61a5232fc5cb0cbd1a565f688b28cb729f42d48ea30cb6099c4558625020e0a5c4548c6d10f5196e32d88ab0c4a09a40d58a9a8cb73a8c34a865b14fa317c40d887d117a22d240dc2b91036270443f481b8b52311c38b86d313b61fac40d80d50482159c74a887a9037270444047eb862a0f142b48dc119f51a56751881b14fa16a4636882f138222ac3128d5e8cb729f419387eb0cb63a8c0d5881b138222aa32dc3270fd6196c0d588aa8cb71a54152865a8e1f03c40fd870e8cb70c9c32d87ea8d2b29f419387eb0a7e042451387810b2e2aac32dc1a110f514fe13385a90d5502262e48419196e1bb434786a90cb604b40978c1504ea022408a853f0d2929f65ca87e894f309441474a418b923cca45fc533156522f60b0832a8f973a543e58e8c906304cc0cc8b96882f15a467d8e6f082e1cb23f5cb950fd5152e151854a8fd722f4418802b0fd621fa0e0c57103811fae45e87eb106222ac1338bbf13a622fc62f88b4917b126c5e348319062116462648318fd620c4626862508a622f40898121148129de6e28d788dff058437f4a7187e6367a536cba105251a5634a81ec94cb0abc1754a638b9a2fac6c44661995e198462844ff805e13fa530c01f004605c448346238356188a202c4930809289e08988ae87470e1466742fb8a22344a0f7c0870746354c0f740d981b20bec10682071e1608045318a8b1d5a27b206cc2fb041a081c785820101b2298c4f68f0f151d27ae24f840e935b080478740d985f6081c78580d9066227ac53181d5135927ce22b8c1a93d73c2c4f98a6513d63c2c77449f385f6081c2a98ed913e527ae2db8a6c81b30bec78580d9004e00bc103820114c626b46bc81d513e5036617d820701b2149453840d985f6081c4f580d914e127ae4f582fb040e2f6453849f3950a16dc54a49eb8a0634b434440d993d60bec1068207135a27b406c8a2693d70cc4017855719c10bee17d8a791e16298453e8a7685f73c2c5308553040227cc4f580471af22a046a485131d4d00e601c82fa82af013c1008c4e81f703ec0ab4f0f8a26352253ec1d70b0629f2785c211041629da532ca65041629e2774ca670bda29ba76cc2010a3a352475dc9f313d534b635f8d2c8087010c69d41d198320742757c9ef040a29ea753c5b714f927ce4f98213041a29da4f9ca7f040a2a424f5c9ed13e6081c4f54ea5834e00aa751c1a11cd53a7e06286f299b730540848c2708123bfc65a804319b53a760cc8e6a9d2f06844e94765826e1d9274ac2a50c19106639686730b9210644de4e799cf22aa26e3c04f1b8d07060e084850da139ae0688e6a87530ea46a74c7f82c2301c169841f0d5e1ac44ed868f18fe) (ReplayFast.packedGroup 6 0xd620e1c2c9027e3c420d9c2f70d91063623e83ed08e21b0c18783450735056602c81b1183218a426b8e0881f710bc218823304c100de0c681ac804f009c4ac803703b2009c4ac803703aa009c4ac80fb038625ea07dc3f107da35da01bc96f12d2009c4ac8037004e256407d81d712d900de4ba81b312ea0564013895912de24bc2168423193e25cc1ab833103a217dc768897b006e251a0e8c973127225a423e847112ee0e7410988ba806f24bc0138959193e25cc45a80370d7905664b4802712b230c428240fb81f625d4013895912de25a40ac8c9f0367088c2824159925e03ec4ba802712b209940d989470292108c2188159085a25cc1ab83310fe903ee497802712b206cc4a381d11272258c02a802904ca25bc0a480610c7e088407d896a84430fc41f9842f086228ec12b41d1804e2564289896f008e08845fe41b387da0fcc0d941c3838625b201cc3f905fa00e41e48874837f14a41f7411f86621dda01bc1d112c5009e4b78027023e25ea013c969004e08444bb803712dd009e013896d0a1206fc33e8c190f1625d40ed892f12c61e5602a81ca8f1725a44be896f0be214121f7c3f107de14346a14027804e258a3c1c05300c514162c18976838716dc4ba411f8bda25f201bc5f112f9009e013867d1832047c5f981cb0a4e01644bc82371281009e01b8026823f0994217843104c100de282850912ee25ec2fb896e804f070c013802d006e24bc4a3894d07da0fcc0a8811e8efb108c760477b962a27f41068ae2850b0a14722477982d634fa209c2a508251dde0178ce08ee70a845ef437580760dd23a8c0291c41105e21f841687fb11141fe436b8a060daa3a5c21113e91d261078df08c0b081c6c645d9983e21fa283c4450c0900e62838038860b1764182406f828201ba2a8ce590031026e04d85508e8f0ef468f407784d201da39dcc1d181d07ae24f81ea8cf70a5c33d4703879e1c0a038c44300e11cd62218d708e5f0f04745471f893a26ca36cc4911ab51b562238cdc8d0b01ac63043058b5e0c12086c5b5021919e6025811c8c273b34130451f8ffe044c42243f78bb22aba1bac50b0d0a06ba1b3ca9306ce15e42be8ab086cf2a442ba8a8e86cb1a2c0e542b7971a133c704415d827e3b6a00fc5711c8d006600c82b302ba00ac1fb401982ba0fdc63384f109d615cc15b815d0f2e006400f87b2803300640ae82970556319215bc15d0f2e13c427582b70ae60d941b3875f0ede189440d436780320fdc3cb8367035200aa1b3c49b0026008c16a811f15161ecc3a387ad0ad2044c51f436598ce0fda15bc15d0a3e00620aec0190c260adc0ae861f0f410ade27884eb0ae61b5430982b700320fdc3cb83670ad21f1c1ba84c51caa0fdc1778ee10f7614cc5bd8ea507c60b541b243758f2e0fdc00c82b70c261b5427884eb0ae60d9c2b487c70ede004c0118e551dc21eec1e285331d4a0b543a8811f0f8a044c52c436786ce1f1c1ba84c50db239543dd43759caa3b846d987ba86cf16a41528cdf0e6619e41b382b916e90d9e2d48627098a0dd436c815f030a32c420e83671caa1d246f587b48dab184c15b80190f2e13c427587b119a21ecc2b985690daa131436c8e550f551b6619383c50a663b845c046d59caa1eac7708db28c270fdc15b84b302fe184c5df86271b560062309c2b7003205741fb817f177e006427884eb0ae60ae400984e304da01e40ee8eb117f90ade00c879709e213ac15985730c260adc2b4829716d1184e17284f109d60064159857305de0bc47768ea101be038c1a98bcc8bcb0abc419401980321e2a26ac6d50e5e1faa20bc11319c50fde3b9801918ee1e2a1bac4ab05e60fbc24d8e4084e3111c1384057816e158c388401980321e5c02b8375078e0fdc204c6f51bf50fde4ed813505661dba1bac7970032015c224848f078e12dc37a89db026a0ade15987a88347123c63841358b92341202bc7a10f2e006402b81a9026a13c427582b70ae60dd43e286250b5215a46368ab903461dea1bac01906e706a416a42b7803209bc15b413585aa1d3a02bc0190f2e10240b1801307ea008c1ba811f003209bc3cb84f109d6189415b8573026a0dcc22c8baf1cce1d2c02b877886e73b841b981130ea2393c39d437394ba297c29985690f7504d613782b700260fd4011811f07ee0d741e081351caa0dcc3a842b7893612ac15b8a608813189420487631caa0bbc77087611bb63242204cbaf1dc21d846ed83c507c62e0a1fbc2ef0922124c3b18625175e3b846ed8a5d07ee2dea1bac1a9003108fe22b8c02826b12942e4841680cf1154032c49f05de004c011811d0811015e3b18c6f0f7d007e313881a8033006402b875b0dd61bdc347801f195e123c0b186eb0dee1a3c0bb8109196a1d0a00fc799091e058c37586f70d1e05dc08482ef003d015e00c8e550f41007e22a8c4e80331e5c3c78019093e0bbc00f84571836165c02b8449078e01940338533026a34043dd40678b7216a409a87a880cb1c5c38f89db182e393437581350edd015e00c801f00ce3b845dc81350ef9007e3c7806700321d0c24f85e48033019c00c878f003e172c650823f0f820f9c4928ee10f2e0bbc032853316ee2e04309861116da0a8402b82710e6a1de2138cdc91a463c9202bc0570f85019611f87c107ce3b843cb87b90f6e))) (q (ReplayFast.packedGroup 6 0x19e62a786008c4703ac0f145f9811e07fa1d7c3af1059173614b8e428a7b127c2e6859f0bfd07be29e81ee8bcf30bc6c845ab8b56233a2eac0e3048116de00e8e308b2b2c64508820515e913360ef8106887b0814509401b8ef6006c21e8205141910f6578801b8426081c4fc400f8036003c05c443987da397212ac4f70b5e009412a8594881f13a42da8c5c86cf22cc41688a9135221ea0dac5670ad21cdc47841b3852e077c16f840f150a0d9c1d781b503660b7c0ef843883671f844d487fd0936136431181b2875f103c1b385c9150a20740b282a70f760eba21cc26b14c90ebe1b3840f150a207415382df055e285a1b3c2b305be077c1578845036a1ffc13582ea85bf077c312862105c2054c16f884511ee06d43ff8d671966042469342df82a61884542889082a7103c542815302ca058c40e428d88ae103212ec13704b23b6c13081030871054e17085f105b618942f681df0536103c54285c906ce20744218cf3054e1cb439986a912e209d43e681e504ba0ebc16f85b7051a076454c815286cf06d420785c9150a0d9c4d486eb0dea1bdc4ed868f1a0a33ec79a888b0ace1cdc44443678c4a1ff414d82e10ba90a363c58b1e84bb1e5c3d941b39cbe06a46268bff099a1fdc3fc843d0fea0eec2ab82b3036506d60ef829b0bce17cc31085f10bc206d406c8ebb0ce6255c4aa8b8f008e352464f80b909ba137c28985d306cd06d60ef840f150a058c2f382db0c420a6c14b85f30be2178414682e10c4a17b40f2867907da06d456a8425081a252a0dac25d112223dc0948833036909760b185c90bf2223c2478dcd0dea1bdc353868f04ee3cd40bb82471112042412e8c28851b050c1fa81130242250c51b8945147a03641098211051a279435e8a348cf3223415988f5055e17e2339c0d90cf219cc54845e784d2179a35dc03d017119e606c8a7e8ce7080c53545f98b923454153867315121aa413a8205040e080c4f845e783be29922d5c88d11ea1bbc479440f852e077c20788830b561fc409982b104d633fa2d5c297106e077c20788830b56234424782b311a617e446584a11b9a1bdc34786bb119e19e42f381768d77068c33cc15f17b917e614b81df081e220c2d588d1106e123c6e686f70d1e3cd40af8d948b5720dc31281a91cce114c09087f11b1e233a207c29703be20dc15988d3081e028c46584a109b223442d5848f1b9a1bdc3478cb30bcf042413d88c90212373437c86630d9634e45468265066e318c3f845ab852e077c41b840f0146232c26c88d1119e124c0b08dcd0dee1a3c65981a302123bf43f844d98c4a362a207c2b311a6058426c88cf092605e433386d313b6103c468849b0c4a188c69a88cd0fd62322207c161081d136672f87b711a1103e24987b4881b127c16ccc9f05b10ebe5858207040a281216fcb23040a2c8c50a820718622dc216cca771835077e14d81df05660b7c16c8297075e0a6c0ef8c9f05be0b6414b825917c206ac207883711a2123c6e686f70d1e1364215813b026e04fc33c87f1110610340b081a3119d136616c82df04b2098476d85af001e33dc5fe82390a26113e06f8ea8881f0b8c16c81ab081e1ddc2d5819f1039103e16c82df04b2091c159840f11ee06943fe87c3033e223a207c1a505360a5c0ef82d905be09645f082471c96123c0b1829b03be327c15982d90d1e1aa40bb8f350dd61bd44ed840f0b9216a413b860903ca1aea207c1090a3e23b447a84a1081d0ebe64f82cd1152196c459882d1162058c4d4848f10f6066c6ac87e9093e271437b868f02ee04242078be104b1077e15982970536077c454865b116620b445889a9033e21ea0efc2df0f8a077a082c10502e1077e0ef82df05b20b8c14b829b0e4e17e42fb85e70f56113c1a5c203041e27ea104c2091589077e16c82df09b21b242fc82b30536077c0ee823904761f1428685290a8215942b983ad075e0e5c1a585388d9313642f385f905c60a5c14d87be889f3b2404a81b903be09040df844e89b30b8c59c84d905c61ee43d444d989b20b8c5628ae704161b223d9c7b31585136614b84d905b2036c12047c581ca0772227c5fb13c2151c701844e8f8717240b282a7197234523d5c2e3052e0a6c3d6872712be25843d547c1893e1c8a104cae7041228023dfc985130e27823ddc1e504ea1aa43968cf28f73085450047b7891e1ed66aa81788f672c841058ae48f5b27dc5628205157d1eae2fc85e713c11ea61718ac48f2f1e5c569820315f51e5e1038abc8f172dbc1038af88ef314746a445ab8b9205941538cf3142e1cb40f285aa8eef0acc422449184d235320d9c35d062a14cc3bb849103651dde4678e6f11e91b661ae86d88e4f2b5c108820f14410d9e2b983668d932ce41718a908d7b137c6a445b18ada16c4781461b8ba2186625087268bab069403c8d2b03ba144c0f145d386be32a2146c28d1d95025e04b81968a5f127c77845099cb627643c0450585861de2273c503006a0be20e6c061039a385a26bc4dd09cd11c6250839a849300a4124442f8a220cfc29c407f83921c6c03f4423803218642b943ef8ba617545fa861a866f0f3c19b86a08793114c5534359837208ea1abc00b1a110c960068cf885fb115446442238a1e09a40ef42218b062c6a0aac1ad154901a6034815483ab14bc19241d18a32) (q (ReplayFast.packedGroup 6 0x348c25d43b38766006244ac1b904711fae24987ea911b00646b9481b9dae206a43fc477090a3892426c0791dfd20ce025822e90370bdc5a848198942308a40bc2a518fd204e1f18f1a8ff70b146d147ed836e07723f5c93715511e6606a82388dc3296c52f857f14911b3e18a83bd0dc11a4e13a820502f1184e5a482cf1681064e16581c11b4a00640c946098b9618722aecbb50aba315a263c57100322fd21cdc2cb0735034e06989a489730f8c263422389722e5411144b9899a088c09184b9092a16ac74e88a31ce6225429688a48973088c09184b90b570ae403c876504da10a412c81dd0f323bfa25cce7302fe12542d543a78a620d36136832180f2078a0b9cc9302e5088e3fd822306423a5c19084cd044615441d38cd109360ae447a84b908b201b41f2834d05321ce45d881f110c209441298125039239fc5cc80751ad20c6c3618352869b196c121834c8973334447a82b90972196c14c873903e221841288239019a35cc73f81c51ad112e62d4826704863cac39486b31b7e2282207cf391e550e9e66880570cb6090c47a834d8e522232190c2231d461334111803f04ce2fb4190889513822412190c62f0971088e1908c7704450c863fd8223027e1334133834d074e271437c86dd0c1224142d48c4711fe0b146d180d10906059c11c82411856103c19046099b9623d21d3c9031b9624b21a6c4cd0446048c47988cf04ce271438086b91e561bec38686f90d961b7437b868f0b961b442b38495069a058c0bc809f074e238c09f85b305921e4c2e586d10962368c068806d0ae211fc00c86f300ea03c41a08c43115d088e01f8222860304fc6d180d100da0c0437944cd807e236a1d3c3cd0a663114403841b1e11066e1e08d9a80f70c040e4403f80f618240cd803f1051066e304819b052e09ac15483a705cd066e03d884d00f618240d48875099a23a41e6848d089212dc37a89db0566066a155c26b0556379a03dc07b0552182414b87ed074f0694304415397621ce40f884770c26049640d8bac80f701ec692860880f7182403d87eb0c1206a403d84cd11d212540a988a3079a06a445181a504d604920a9c07b0c1226a40d481a504d60abc75582eb0536054c460407b8566133430486cf120a06a4159892d11d20f3424a81a5074e01ec4938447096e1bdc34787e704d6230c2f2c29b1d550e9e0d281a90d260acc49588e9125a0f3445283e7124e254c22382711d72159c37a8ca30bca0e9a03dc07b19d51d9e09b8f1e8c131824248c1ab189a10ac21484908d9f05840b188948c13210430487fa8c2b09a476946098c2a39f44798615099a23a415988f505560f344e286f70d9e1bd44ed844b111a04a467385a9017608e412081f10ace22bc30480a30aae34ca240c48109060a3a30ac8cf099a23a43b3848d0c2a0acc43b86ef150a20a23f3c1631e691d9e3b38902899b1f9c26c87e70c4a13323f6c26b05cd1f9e1b48123824623ca3b4c3c5100d1d9e3b382b312591d9e54288171d66228a0cdccf310ed04962d484490b9209bc092829f04b9048e07d8840807f09ac158813303361da43b3803e81f7048c74e80fa87373694062819481f703ec09188131ce60e6a3a7c47509020e5a3a6c23501e10e6e247874d113e26a448f412381f6058c247826f11d2204c09189c50dee1c0434786b90e9e16cc16387e71b46007c23b8483090a059c0b4801918b615b446d8179013e04fc3c982671e56098c4578be70736095a3f3c0fb1026048c4e286f517ae12cc0d687e7181622323f3c02b113d1d3e09189c50dea276c07d881311d21d3c48f85c919f634142b38737122d1d3e247874d8a5a23d225cc8a51b96227a091c81301f6058c247826f096623a43a6874f101a048c2d982c7069a12e437b87010d1e1ae40bc809f0fce04fc6d184a10b96120c0b3816918b615b478f826304ca3cac5f382570fda0e6e270856301a208e462c86030736085c1f0853903c1204e07d86158566123c13784b3150a16aa091c48f101a14b440c40fb908203ec47481231066204c47d861510fe3a7444a487f891e0a942098e950db61bd445b84bb13be0f1c48048338fd6204e73989048fd70abc13581a51bce0bac14d8153116d18562b385690e6e2402063c2b904da3a8412c807904a2242430a8efe813b02c41b1816f018e027230dc2990c35048e07d88e9057209b43b282591d4210d42da825100f23bfc5e68123009a32ea3e1c26b05521f0a1dcc3b900311e66025881281f721044678c77096603ec111c1ad0056223207dc7fb11d203ec46782b1027e12842e88297153605ac4e98861051e094c3cc82e504c216d45cd89d50c0614741114799852e17442508c371ba2168a07dc8cf056623d42e884a1111a271437a89db0da62f5c1548ce901761e6413482591dda08e41288253050e03ec03b86cd11c61fac477481b979e08a23f3c4b3035a00ac3f347c7816232623e1c2971bcd11a61618c7488cf11a423347bf855e0962233c4671a211eee15a8db08f733d1426a427f84fe026c24347b789321b32067c0cf06be002a3dac3ed1b6a1bc23c5c78b15911ece75b8d790bf9002e005801501711eae1028aee8f530cc41244797963610f621e8af68f172bb41018b108ef7299c53d8203150d1c9e57b8ef716351b265848a0304262cfa35ec08f1722) (ReplayFast.packedGroup 6 0x1abc3588415025a04bc74a8e8d0d1e18cc291817909fa00c4041879f0f36136a17fcc39090d09fe0b98089111d095e12b8e7301e9095e04488f682e73a7407a41258402080c1028a671a9627ba088cd3b045d03d61668089022206b40b9802b01ea1f7c37587010d72230c795411181ea034463b87fb058a08e434a824081eb022416680f50c0e189c0b9848f0a5a04940d68c6702221f8a092c0f502e6123c2968c770fe103d609280f50fc104960b986eb0dee1a3c24787ff0b66172c2578125027e0b241ff87930ff623042b6847702be11fc0b48167003205e404f822b0312316411c826301e22f9c12b84e1049e07840e285d91812180a127c3410a7108ae4608019059216cc09f87930b96045c0ca839b046a071411385f1045505ce04487fc824b05cc14c82bd10c23c142eb85b10f0e07c42b8825314d200647918b99175a1684092417381120b3414c83d5035a1d5207ac089059a03be0bf80ee81130c6c07a82cd02e63a94111849302c20ce4152824f0112196c121827f180a39947a085670ad202ec0518805076a200a044c201049e05cc19c82a50b5203d41668ea50446124c1f4816109521fc439e87410111093e0b980f5059a3a941118339054a124c0b083df0cb6090c1278c051e820f741f1856901462052127c26f02e60ce415285a901ea088c24981610966106432d82430db6301440b8e65180e3d0435786b30ad20454087841d025e028405189db0dba1b2c0618cf10caa19642e286a50c861ab4127806105fe0f447488b0704f22c7220cc33902e60f7e15285a9059a3a940f8805705721fdc1ef8238881f197c5a14339859a05cc7528bed0ffd0c6e07a81731826088a13fc2a502c2172420c854b0d1e1aa43494173972a103c75180f504460ce42a880f504463a8c24d87e10ee2230c089827f0b2e14fc443845907ca16ec444817300eb01b415c83f705321ce45d88bad04a207245cc8e7f00ea0c6c6b4804f06a516ee2078ea30a7e221c02b8c010cb63394445453f81ea088c2078ea30a7e1cd432d805711110ce673b83390fc1167636e84d48a7f16a46238bc91e55103e20781a7187e3a74448440f9d46103c24d861f1a6a197c07a82230fc2044c5e2812114b9103e751889084ff124c13f4351853236bc4308b988673044c29f42ff888614cc67a833884ff044c13389b7083e31aa12acc790b7903d65ca80f48417174450989f70bee2884105827f13f503d616a8453092e095407a82ff1a6a1674133840f1b96176c4418771111201b415c8351021205cc0f885ba881f1674133849701ea0bfc69a861f04aa0b5422985e1112223b43d28161081e196c03682b903e20d442ddc739176236f464685e90c2d167624b80f505fe34d430f82550fc21fdc3ff8161092a16a415283e500fa0f7c078809f0b3a1fc445f81788b3b125c07a82ff1a6a09543fb861f0ffe16a43f082a507be0f94229870e87bf02ec06a859d0ff10d4615c85d1184e1c8c2f681c914f20d2217fc0f5092e056a07ac2ff04ce3a8c07a83511b96176c441435185fe3a8c07a8bed0bc103d675182ff04ce03d430385a90bb6216462387210dba1ae426a8f2b1116196c06a833b83e20ae411c40f59d460bfc12a8cd104ce22444768d9302c203d420786750cb633a40f882b91d7d0bfe12a84971d461f843fb87f5079611342998bed0ffe22dc17f87f10d6e32dc70a86c70676165c02f874685ff0a942d482b91176165c2dc87cb0e2d095616a8453092e0fb42558255175e0f7c634827b184a0bfc65e832506ae10842cf85e9072a36d4012836101fe0d4212ac45317d612b4317826711863a6c48681610b7609543f845bb8a6616a4226873f05aa17443db87f909aa1b742dc85970b7518be2298beb095a0b5446688590c5e372c2ed8883178a1dc42e880f50f6e1354445462f9122364c31780f511a61acc79588c8919b114c5f584ad0fc222dc3ff48c980ae196a1a8c4fb063614ac1a84859910e176c47347499192317c473474788a6125c60d850917f214440f043af85360eba273c02d19a513661b884e6835706ac26c43fd89260ff21b5c02f06d514062808748888300fc42c43a380920e8a219c4410e8d0d264308348826310cc09848cb94c617f220cc2a70831230e13387e0916f0a942d48e990d560b4408486b31a0e1e0245ac16d1ae609022f0c8d31dca22422edc45102c22aac15285971b022ea209dc49708a612ac1f68dbd07920fdc78a816d0276176a2ddc497079205b409d82a0867314cc226833881eb1b740a680f50b750d8e2c18b5e860f327c5ec42a1892e114c1f684ab1e2a36f445b42558542114c2a884b907c637ac24b85c908321adc79f86a90d5e090c13a82d10cb607941328563016e08b430b8399045611c42f085ed060e06dc1b183610792005c45a8255174523062d9801e917f0a84347841882e7196c05181731e551c3e15c823900fa3c9c38747b787c6125c1f6835f0f6e3be40b687c71e860722256c61f09710c7e25685b5063d185e6da8dc5045501a6099819917b601a21dcc2f105e60ee2297c5cb093e14bc3928c2687df0fbc30b48bb84ca09647508dbc896b12d479a48b787ee0ae42edc10d0bb629b427d48b5892e1e041e48dbd01fe097a457ce7f01e122962638f02914716b426348a18bb633b21dfc3bf1b3a))))) (q (q (q (ReplayFast.packedGroup 6 0x5842028177053e199c3358bd70cc633a464380bb04ca096413e8238827708040d9829d0ba2126c255801f0f1a1e3c0a187811cb60f2408482f501fe040421c835b027622140b082a111ae1254051867b0aae19b41bb413b88a605ac15d8c85152a36f409d82931bd2026a0c9c1ab03261ff40d28edd035606cc02b423f856239d20c4c201031106ae0c9825483530f5c1af8f510d99066e36f86e713b619bc685860a8327015c0c9849b035218940d981ab1c5a1fdc01f8d3510361fd20c9c19b003e221474e81928417235c17b88d4831333646c18f4d17dd054e2a185648113082c28440759af62b4202bc0570cb622c202bc08902a601d411f814f1d66234419d8057017603544758ce911e219dc36b8188847f01d40a788f680eb02240a982550252050c00f878f0f1a126c77a8299047e088c09081130dfe295451c85970986131430d8075149a235c1e588d4847f0ae439c8251003e126c3c6878f08a600ac19d80db1ae637144d341eb803e237a0a9c25d03d602240a988c50fde1f0c45c826b054e05842e48cf30e5a1aa415a827282a709740f5808902a6058413a415384ba07ac0a9826b0ff9054e12e829503d608fc15488610ffa1e8409b8152847f09740f5823f0ff909d647b88d10b5217241538cf30e5a1aa413a81e50dda02ec1578238856b091c3df42ad84d60694208425d83d6095600f88dc83d7022432d814f03373a940c9c01f0fe506262b4819a81130624044888f116209a4158829b1ce9022631280890cb506160a181848313007c46e8ea31109061e2b38e28830b00fc090811314a905ce1568e7482bb16a42b4815d062a119a0aec5a9094e14cc26a83151539053e31280898536041a018c2b5006101b6157826b04b900c6134815c803f02240188143059a03bc00f40678b6a098200fc01f0062099c03386eb0e021ae40a7806d0b961bac38086b90dee1a3c247801f0062099c16682cb18ee0a7416b85b31daa230409f87fb0f2615ac00c847702be05a40d1817702f207fc1118109013e08ac4f581eb193e0fac35088ac829f019c0a786eb0e021ae401882671e56007c01888a91b9622ca0a7c0670dd61c0435c801f0062099c63b806d9e5621ea033c01f0062099c04482cd029e0a7403385cb111e1e843ce88b111a23b5446087fb0ace15ac47884771e561ac435a868f0e1a32bc111822b0c0607ac2a9876911c9019e0a7806700620224036406782e60b3400f829d0ff611dc242824300cd05ce00f8031011223146e588b880cf00c4228826701120b3403382550b2e38920a7c08918ee223a00fc0890062050c166801f035a00ac0b986eb0dee1a3c37c848f029e172c76a85710032007c01882670ee206144418c15195e04241118d390a5e11544434173811200c40a182cd003e06b40b941858b963b542b880190ada0b1c0f882990f0e3c9c12982510b4d053e044803102860b3400f81ad08a2099c0a786eb0df21b7401588911b96351c44182b905a105ce015888e829f02240188143059a007c0d68755053200ac036c8a71b96225a033c0890b5223da00fc0310286022409f87fb18ee0b1423b815f090a05a40b3814f0dd61bdc34780670b66007c0c28793003206240368caf0326088a036c6eb0dee1a3c018826704c62f9c03681a3044501b60a186a105fa2a9a033c14f0dd61bdc34786f9091e00c40a187fb02be11dc1628c77027e099c0688895034605dc11181091a721d24033806d0e461bca0a7c2c5011204fc0188267028605cc2d983ff003e1e4c2b38019030a061c0a783510446044c657866111e2199c335841d083e1b4c36e814d188e161c4728ba7060223aa1a8c7fb031216cc00f8019027e0b143c9816702d2121423b8193832608ac553842708aa0f9c12bcc5900ba22ba115c5a10e49061e0448031028605cc0c287fb07fe159c2d9816708ee0b1463b813f04ce0b5c35886b50d1e1c340c38caf0446064c1318be7154e11544728eeb11d5064e0c485b3003e006409f82c50f26059c24184770ac602dc1ce8471061203ac74f8c8d00ba109c2974187811223420c2c13f058a16cc3c983ff00621fec0b3815f18ee099c1158193013e00f40248047008a098c0f08be70a6227ac1118cc90cd605d20b9c0890062053c6e588f6829f022463b88d0812f12c404b412f991e088a096c13902ce31ca07ac05f00e601ac0a78db1024e331a018c2570dd61be436586f70d1e1bd45eb848f01ea05cc0c289a91aca30544de818700620424096812f1ce6020c3d387a30c6218b465a834d0caa1904473853101861d4453e418582e60d4412b86eb0dea03d43c487851ce6234c1528e8d0c1e058437586f517ae0614097812d0dee1a3c2478bbb02f200c40418e5282e70d4412b86eb0dea276c0b980f511063934739889086a303d41a0c2b904da1d9460e85b500f2031c5e68e3f00310ce60e3822e8637115c42642d18b2e09fe14c887f1761095e12b827f054a181c07a8089059a0b4413287a10f3a0c6c46886b7196e29043338415048e1e4421485b500f221340f181dd0212012c2988513182a38545fe85cf0912165c3138ecd0bf50c6e07a82d104ca095c04487a10c0e0b3431387650b560ae42d785b5093e0d4403c8457081a0772168c25704fe0a940b085a90112270c1688e990d563c0423185c70b8a) (q (ReplayFast.packedGroup 6 0x1d4259821306e202b432486530af22da41f383a1075a28bc02980830185055628b8d1280eb05540b781b516b201f44e8816f064e2c6c0aa807504de16142c3857f16ca2d7c5b4850d1a3a080410f822515ee2b44016817b02fb28bc06d8aa482df05bc0aa886b10ca0f2c0da8b5882ab062403e8a1313a200a40b7886b00ea05540be4189942605bc0c88b1b031220d43cb8dd5042601046048b6483270dbc1b68b6500862d420bec8350aae1e5c0be8dd4832305bc4328a1310d601d40c888350aae2d940cd851b0a1a04320c8c9d1005205520b7c19102de01f40c9416f83222c6c03a899f1342126c2e885ff0cb6180428a85650a86151c0b786bb0879064e0c88193142606ae0728aa4832706440c4cb1b00ea06240d541918322064c0f48a12841715942a3872683d32c6c0d581b581d22a920d5cb590b0e15fc2c28b5f16d21b945b2419380ea027c0c9849b0ba217fc300865b0a2a066e5f7879683272744014815500e9064624d8d34831307c404f8155044e00d41a38b50830b07642be8b5e82fb2adc5b2417b8f0638bc6b64155840209bc0f88af7010a07a45fd80a482a708d4517414597f22d42067ca2f097a2b7a03ac075019e0684552413b85022172086cd3116bd033e03a884f154a067c0cc885b0fb632746e5887880eb033c0838155093634d40868bed027601d40a28ee510a221246ee846d065505163e787d50fba1f4c39783cb0fae0f745ac413b8f92207c415813b054617241338190827714cc411410d893634d43e88821108e0434759885c821b126c2078852820706bc56840ff90da0bdc43340cf9086126c265407594e6211c153885c80e3226444d4057803e015c10081930286022403889a1133e033c090835708420fd424f813b11ba1e8403a8c2f008a0da43e387b3191a040c5688b3d01fe0e443848b510bc600ec2c88b6a81ff08042e68b650d7a373a067c0710112064c02b801f14aa044c067849f027623dc46e80ff021a30c43938e391ab9043600f88dd040217342fe86bd0ef21c9a07fca550226033c09d84510f3a1e8429e8a13021a028c475827b173623942998b5f0a5206d45b440cf803e061446d40758402284c03a8ed11ba901d61008b650bfa085403a40718112064c0a18057003e01c447b88dd019e03fc4798121022609a40a28c310f8a28e20a2c01f11ba291c13488f70402279c05188eb0ab6083c52181b5193e3adc0398a53103215cc29481e281ff17a42ef85ef040203fc1398201003e237407f8ed10bde051426b818908aa239477985331ba5051610080ff1da20c941f685df0bde156c6c1893d13c2366412e82691c6d03fe2f485df0bde1e743d082011d7a36444f58c27193e1094214842b08aa23942998d831ba636e41f689e106120e34141842f0a5222d2067c01f11ba16a43ce87a10286033c4798121022629442ab88eb094203fc04f80b5028a165c5d688d11d66223c0cf87ba828b044c249879d0f42007c46e85070dfe066c447829f1b7503fe52889e70426291a067c01f11ba1e743d081430402127c067832506ae06ac61787c701fe05145d688d11d6630cc447414582860d5c3d0879d040230bc3e38103008a3234192801f11ba35ec0be40cf893e16a422884a70402043406788eb0aae29440a289eb184e115447282fb0a662d6a0a2c999132a127c1f684510bba1ed43788455080200f44728b4f139a14cc1948149028a18da067c451021a127c100827b016a02c4472871f04ea14cc05a849f07da16a4228879d0f42165c2ee85b90dba135447883d7019e06a436687c711a2059c759888e821b043413e88ea821b127c2d4820104f623942998cd9193e27ac2e985970f7223c2038c1430402007c255849b0c4a1e3c3c6807102420c940a983ed08a60c1c1498db5185e04746468beb01fe040c4428275025216842cf8ef5021a2282038c01f0c4a237c2d4849b0956080403885df0bd21e0446d84930226252414a8311149605ec46b86f1041600f41f283d9149a0f0446c417b9862290c04f894908a212ac1f18709149a057c0bd866b0dba291c2c3857f040616fc5298a4504ca08cc5c8828704b10a56089801f13ce028c46b83e3149a291c2c3820f040a15fc5278a43148a294c0ec874c80e3007c31288df0b521e343c7849b09560a5446d849302262524528855711ae0f8c52685810aee01c45278a530b2e14a465386030b9e2f0428885d2852b007c31288df0b5211443c6878f093612ac10084530f02165c2ee82930f6a2fac13d888511aa04a477a85330f6e16e42ce88d8852708041838cd884fb028c2ab8a0c84eb08045d686030a9e2aea139c5e7008a0e441c08c8d0efa277212ec11d191a3b1212ac0d9154105f61008e19157609540be843884ab0d845f28d99090106ce54389ef041e299a0d5c2010036336453a817d8ba2153a0a9c45307da126c25585df0bd23d3472d83c902020e340a9413b84020c1c22984970e3a05f425c80e9031102260c9814300ae080400f81b311ba0a7424d813b0112048446d84450926044c74b88851a6a058409488d502ee1fac33588d70cc61b8c1f1814b07fa0cbc52d4089840206cc14e85d1093612ac00f83ed02fa1c74229830715fa34d407484b907ba235c0518088827708040d9829d003e17b4228813b0446124c0898e97110a) (ReplayFast.packedGroup 6 0x267c4d0850d0a5200cc6ea8727046a0e041c98b9103720a142e884230bfe2ecc5ce40339636010c05280ab06d2040c57b8145142600cc056864d0c921a045f88b8d09a235fa0a2c52906d20e445a88375064e3bca081c0ab014a01d402183690206284c01980ad0c9a1a043458235145e0adc56f4103933e26841c083931722087c14281db028902ae0028b59060e2c6a002c0a500ea2c6c021836907060e2c5a88a13006a0014055843d03b22d7c56f810316d208d4517808318f63a1405340ab814a010c1c58a1307062d4401a836902aa2bdc04280ab0c9a19243458bf103da134c5f98ade82ab01d4002810316d207645af80a500860e2c509838316a200d411a8281145d040e0028075030a2c6a002c0a500860e2c1c18b511baa05540028b69014a010c1c58dd514260e0c5a8803506d218ac0558a2f010a05ea002c0a500860e2c6ea8a1307062d4401a8369020619f43418c190c9e02ac0028e0115bd029658d8b65014a0d8a0bdc23515ed054e10c82330289029603a81d9014900e6360803881c315e45b440a596ca2c6c1538b6515a202945098033163608441bf867d0d062fc4327887d0c5615e40a940a580860e1401dcb5115a200ec5b28b1b04222b7c1bf867d18322fc42bc8b69014a2bdc71180051c0d029611a8e0b145d020601480831a2e346c053407593a2010c58d80a501c201d40408b5902de284c014843d06d22b7c02a857f16d208d45178083014e0d943264081840214640db804306d20e0c1c58b51142610f4017854701022da411a8a2f00a6020c053864d0c921b0432984ff16be14a406183a10466108a040c0430716284c1c18b51005e0e1c1b4857d16be2b7c02a8e170d121a343258645014e01840408ec90ba217fc6bd8a550292075c5a04075808603844e8817b142600a41b480ad0c9a1a2c3248bf100ea2bdc6f684d31c262b7a03ac0e10086274403a817b142600a41b480ad0c9a1a2c3a682b513a105ee4e8807516b2010c0b7c36907222d44197802f15be0154031863f0c82306435f82f9099e074a03ac04306d20e0c1c58b51142600bc056864d0c921a2c5f88adf00aa385c5b4807515ee37b426981d281c3274458d8b6501c2284c109802900860da405686490c9a1a2c5f8887d15ee15e45b48075846a01d2070cb65014a2c6c0708f0f06c5051658d861305d222aa070c0b70085033e2948bca814b274458d804306d22b4401680a5019e284c6ea817b16a202b41c1864d0c922d64340868b17e237cc26784d10afe2da413d8235145e382456f40cf95a200b41b4838b07222d645a8850b065e0be4362864703d102960528b6480eb28bc0298074814b2b4458d821113a200b41bf867d18321e5456f407583962b7a021cb1b014a2d7c021858716b1010e0528b5f0086051428c8b1b019e01d4021834716a2039c50980a516be080407040a58086076403a4043963601d40218b59014a284c6ea816f16a2377c151416f95a200cc1b680ad02ab19343408102814b06ac03a404395a22c6c03a80e7142637540198043069e09cc5af404380ea0514073804303222d4203acb1b00ea2d64151807516b22c6c0a2817d13a205540c48a1300ea2d640b78b1b005205140db8201043602940cd8af70c922d440428bf105de1b0c7078b690a5214f45cc416f97f22d441b6832f10bd01d64e88189142605540a28075064e2adc3cb816e80eb27440c48a13005201d40aa40cf9a3a0a4a052c201043602940428af680eb284c0a2807509662adc1f38af70f2e0214052864917e2383c5b483ad019d06260aa8c31028905f60e7830682ab27445688155064e05f45098dd505421a0c6fb417d93a205540c4832715a2064c5af8355009205f41008cc30e4d05f6016817d09cd064e0a2850d04160c9c568802d037a05f6341864502f906261938b1b15a200b40a28189142637540c98b51068a2d7c28082150d061934141418995a200b406e8a2f0f0618fc3208c190cfe062413e8b5e83132b441d182d116a208040d7415582aa2d6403a8189079e01d20c4c3cd10bd055603a84b3028a05546ea8a1313a22b44016832b037905564e8815501ba28bc0c482fd16bd0626029815516a22b4416883e70402087c1d081af15ee19f40438e26828b2d9458d82a7028a06244e84145877606d45098b651636084c1a88145064e05be1848295145d05160da8a1316ca05bc0a24351942600a45b28b1b04262b446f0832b8d06193c3158a2f0613038c55241b596362d940da82a682fb1e0c0be43078afe2da217ecad113a200b469887830c7e306413e42d195a22c6c28683a30aca34745a8854716d2142c57b87270d2237d2105c20104150ad65b48e1715bd0a9e2c28b588547161c5af42a18052193c1414295805218ac68d878285071914052800500c5038614180e0852715f45b44283806a0a06315864d0d1609f663d8ade84f737b457b415396d2054c57b42738a021a0c327862b01c3038451742158c8607a6031805515bd066e193819b16ca00d45ac836d015a193432486c117e20be42688ded156e2bda0cdc03504260dc426c8be90159064e509803515a237540d786870d06001470e4191942600d45688dd5035e1a0c327862b145e06440708b588323064c056418981d62a920bdca1300522b446ea850b1b0a02b20b7cb590052))) (q (ReplayFast.packedGroup 6 0x262cd85990b52276c21f83e9094615a41d48d05017a18340c080bf0b8e002437483170e0903f601a863f0c7a18a412580fc83cf051c0288882828f00fc0a3806d834a01b20a3c147172626a437b851f1e9d051e0b183e900a2123c25181470b92079c5c986f513b611bc09a835b1ce2222a0f3c5a900a21f8406b888682d313ec38d8066828f014444840fb804a1a8c69440519d3a0142037c5751659014663b8a85003e07ac02888c111b10146542801f118e07ac2e586d10ace16cc164813f150a007c3f989c50dee1a3c37a86d30f1a1e3c25883c701f6235c3f3814704e22e9c45580bb11aa0c4c5cf8195032e079c035847f02d201bc090843b004a095c73f8343038a014207dca8503d6172c3688567059204fc00f87f3138a1bec38686f90d961bd4369844b0f1a1e3c25080fb126a0f1c77d88d50b120c542a4855307560cd41ad80bb05ea0e540ca80e9073903ee1b489c50dee1a3c07d42378942034c21686cc83d72a140f58a8504e60b1463b80d1138a1bd44ed801f118e172411b427381a2007c5428811091e31dc16288010b92373437a89db046f331467d411197f20442110c0531d1d0856014862a8283050402e416f807e05ba105c053194908261ac88b480d701ac66341ef894a10ca0edc2c50601051e24683be81af271437c86630d961b7437b8bb70dea112c25183cf0a66311c0a381da818b035c00c80c483db0904660823883d310fc22587d8837b0a940de41db87d2044c1fe86e90652052a0e9c76d003e1ec20e8c20906961eb20dec2d30d5e104c5eb89db08ca118c72441a38faa1f4c60087d681f703ec0b181a280b70cdc0a48c4100b5014e5f680528217007c08987f280a7042c1d780531d46126c2658845107216a40de881d1d3204a43e641bd803e358a0dac165108d06c64e088768323007c1224089810a35f2029cea300a602220bdc3e3073105be44f801f1051042e25980568207058444940ad89be36da050c0851565022631288390966187c044408781a203b2029c053003e20741668ea480a7014c30f808680a7187c02940878142007c42282671d2e021a029c0a1015a0a6432d8243003e014c40e40ad84ce007c0568cab105502b6133801f18be270440f40a1803e1f32043c01f18be20da029c01f0e522112021c05303dd00ce0bf81ac800b00140218b5905462c6a002c0330a1a010c5ac80871636041c4e88005003e2b7c2bf8b6902de22ac0bd8055000a007c019824503a61a7434c84cf09a61a045f88df51afe2b441128a128087021c58d89d100662b7c02a80a116be078429280ad00862ada056c005003e06440e940a193a22b7c02a81b1006607440438b1b020e001400f810316d2149c70b81d30d1a080432281910a8e02542b281ff07160e0c1c385d1142637545a880ad0bfe0284176863500c235ec0858a548323037421e41038a520eb411a8237037a037471d4087810e2d7c58d89d1145e014c002801f00662b7c0e885870a4a15f45ac81d316d208040218d1c810f040c58d8a2f16d200cc28689d100a6041c002801f1342267c56f8e0d0afe149c3468b5903a6191432b8201036a021c2a3856509420e2c1bc8a130482020c3a8829f050a030c0608c8913c215a42e58920810f00cc57b8191010e0e2c0f4410395be14a401985410a1a2c6c4e88a2f00a6076c0cd820b037207b427d81cf11962e745d981030ae5082e0198b1b000a007c57b8191041630c4393420b83a6134c6fc41db963614a4019850d13a2076c29c41ed800a007c0198201043e086c0e9824514262b4426788f90d3907a606183a107cd074e34b81d283b70c9c002801f00660d140da8b510c7e1904322802f18321afc34f8e09048a133c10082f906d2073a0b7cb1b0066080411a8d1d02de10f2021c3690706010a0dac327068a1e0c0178b508323001400f8af7087a06420aac155036906ae0d5876a820715c400c81b90205072e5758a4507f22bd20dec541036e146421141b596a627241988b4a835f081450441ab803e1eba09cc13918a9066e17882f30765064e1428240831f256c4c0820f127506164f38a0707f228420a9c5610ab90386074818e815b00bc0148a06807706b4550403395be00cc0c2803b16ca2c6c50980ad145e2d9458d823501c102b61098005003e0164608824480772c6c5b28363011e2c6c5b285790b0a2da45ac854d015a00ec0eb8152815b2c6c10082111b3202b456841859636001400f8b6515ee32b429d81851426021434d418596362d942c28b5903260612019cb65006608845af41939636001400f8b6515ee32b429d8df88067001400f8b651636064c509821300661a741224033800a007c58d8adf16ca064c5098213115608bc0ec89d10af22da4294805503ae00cc5e641939636001400f8b650af216145b48b590a520e8c5a8803b03b2075c4e88bcd064e061401785030f06190432286bf0d3e0be42ab824480770e8c01d4191897a0e3a0c4c5cb1b41061606e8a2e82fb11d4687415582aa2d3419989c682ab0cb419789ca828b06ec440410384660fba056c1d705d102ae66581968153011c027839c800702a400180ac814b0c9c19782fb169d01d60748aa08087047c5a84033864e190c6814005963600145ac82a30066076403a4033800a2d6458d82a315a2029405585410086) (q (ReplayFast.packedGroup 6 0xa7c09286250f3a242c1588770824b019c04d81b9036e1c9a08ac4751b59034e01880a2818b237400f884281472e544218023972a006600f811511b9004e0f18a9903b900260048013025200240188115001300240518019003e1dd402881d305aa067461f81108033028c004849f00320bc43af875315361d740698ba500461d8c0e987611d061bd44ed8e4d018a1dba051c17f09d6138c011802b0aa214e41a681ac804700240f3801880270dcc004c75b003e1e3c3ad85510026008c27c806701360024092801909e213ac27183d707b61ef42b28bd10a722ee42ab80a3143904a6018876c818b13d427c84e3098e004c01184f9018a0ee2092c1eb0335006e00d822d0135046e10f8cc2823303645508a7b024a2a1a04dc82d003e22ac159882d00ae20b400f809a81fb39cc07740c98b96328464a409b806222aa04cc5570127245400f886a80ff007c434406f893e3bba036c78d003e1d5a026c26d009a16d409b826109d2097c13c8ecf06350136026828d04da387a026c04d00ce127c0368479129d01b61f68457026e14ac1a6406580ca01b45948b310aee2cca036c06d0b0215ec59b406d80de2caa032c06516fe15fc2c28b8880cb160c2be85871709013622b83ed026e16d4290856300ca2adc112826d009a097c2f4806d0a560c82036c201127e25fc4b38085012609bc3bf831a80cb158c0338065026e115c24f83ed00da087c04c89f300fe0c3204cc06d0ac616d427684eb00ca04dc22b849f07da17a44d08cbf087630ec19181191cfd01b62b1822700da01362b18067026e115c24f83ed081627cc026807f997e11e470885fe80db019424f85e90bc6268422b83ed026e0c7c04d85b509da13ac65f843b090e30ec191809904b5019624f813704da01fa018c2690192077c08380c903be01b4004811b00620acc032806705ba09641cf812901fa2242094c247093e123c07e888302c6172437586f50dee1a9c347827702f205dc0f2809f0212360c5f08c2681fb127c24781610dd61bdc3478cb302f2042404f8c270bd22f8466c40c981be046a036c065056601b442880311056059409587dd025204d47698535019202ec06a818310e62f5c1e3840881930abc120823901fa15340648572826b046c03282b3006201b409580df03be0abc41587dd025221440b288670a661b5437a86fb17ae1c340c180bb048208e407e8567011e32540d1874b0426033c505412b8236069406f406d80da019441b406d80ca01b40958031103904ae75986ef0d6e123437a8dfb0daa04aa06fc2af01be0b9a08dc06700620acc03283668063067c01840fd80ce07b2018c0650061037e16f82ea80630ac46d28030817f127c1f68d831576257405885e90bbe0e0417f8d9080ef29bc54b820315050196159826900ce019407e803f00120194134829705520b9c430806704b209441298bcf108a02fc0fd80df1d52144c5fe801300ee033c77680bb01aa0ea441f40df81d6037c0cd8c58817f09a414b82a905ce174453480bf047208ec30180d50a82320207ecea108190196134829705520b9c0d2886100ce0b3407e8d5903ba019406f823881fb09a471a82970552174407e80090eb609640ee825100e60d2207ec269052e0aa417381a505d2218407e806584b23a840ee81fb04a2019462c40fd893e0a2c6c18abb04a217a43838d9080ff115c03f40d78896111c3e9407f82363c1a033c2b300fe019c02b40af8c42015a03fc14f1086019e03f8009053609a411f82b300ce05a424786eb0dea2f5c06b80af105e1fc47498882815f1bac37a89db053e02bc44185c9026a33ec0c3888a815f0a7c37586f517ae127c4d487f1015e33a206bc49f11a61ffc4488163196233a414f80af8176096411c839f1b7a07d42d0814480ff05a414d8269047e019c3bb87cd103a3acc41b406780ce0024134841105360aa44308d51093e02bc0b6833b01b607ac4d387110bd2371a033c29b0552218413484111aa201fc156875b00cd01fe01f8b930dea2f5c14d807f055a20743e68129015e335419d407f84d205ca033c3050ba2019c2f480d700fe036c0728141086a3032033c3050ba2127c5d68b9901fa10ac03341f781b608e20b4c1a502d107ae06a888c83cf0f6c6d441a3879e201a03fcc1d034601fc06b41a384ba02cc4194181893e3b9a0bac84500a223da0b4c2690bc9052e5218ac707f22b3a0a3c5811625035e19c80d682570f1c0d141158566015a088c05100ad01360268110821f278c4eb83f9135503f66de8713154d035e430822d045e07dc0fc81c502d102fe227823880b70f3c29986a10892016a05ec213162102be2e88d6a801302fc14b82ab017e00fc06b8d6105662e4c37c86dd087e123c089851f0b52002454685b9017a1fd2004c48f02260acc28f8b930dea1cf43a0810f022a0aa414b88610dee1a3c0b0859700120fdc3fc80d506761fa43a181791e6a027c3fb84a10e6e15bc797407f816602bc03f8e7e81af02fc3e1803f017e0acc02888910fc2035c2b385691226222a06bc48f1b9a1bdc34786f513b6044c33840bf856600fc0a381e711a616a43c28789055e02fc3f8826b034a0bac6f382df053622a205fc0d717261be433186f7176e1a3c37a8bd702c210fc0898417025233a40ba83fd0b32052c095808301fa345a05ec5310c29) (ReplayFast.packedGroup 6 0x231c04e80ab0142237a055c09d135220e2053c09d010e014441c409d813a0b3402980a7015605d462f8c77010902ae2e580a7013a007c16680e1010a089c161813f0da2045c2f685f3048620c405586fd10810386166826f03f6172c05384b1013a112400f8011027e0b242d986d1022e17b42f98e9d0f9a02ac4208b930df2198c639812d01a215b407a847f0472098c10e82171bfe03c40f084e1049d02ae3e683ed0d4220ec22a8c25154e059c04b40a7803e027404382cd0e2a2114050c05301f9027600f82670f9a3a741338265003e0b3400880870f9a02743b388450142031c0fd40a1803e021c1668053044e20dc4178d011bfa12341dd80bb107a02dc079409d854a099c00f83b70f9902260188838810f021c0298031111d021e442801f1039021641b801f118d00e647e801f109d00d601a8003059603445cf81b70942172c04280b703f207d40e281c70036131c0f9859f033a02ac0cd802501f6120c5e18038810b000c2e584a10ada06dc04286030a3a131c114826b0b2602a400d85050455021600185cb09420b2c06881b7096204dc1f88247051a0de4730806584be08e201cc003059603440db80a9072a0e74074813c806b00d463b81fa806b000c16580d1042e08e2001c0e1199e00d4070809d04c202dc0fa8065003e12841b48039010a021c5008b390142000a043c01f010e288400180a70c91021e2bc853b0b06021c51180890005021e0688087143e28c40018bfb0c09021e06884b1031a07642948239010e062c5e0408595ce2c0c2c285830af22bfc5808b0507c2033a01cc0b709620da41ce847d0906043c01c8ae71606160c2bc8b0119062c1201cc01f000619245f880850072388c5be410f890611f45008a210b0615e450f8c83144500e600186490ca218e401c80a781a22b8425e8a328073140c2ac403580ca007c04e84a1150a03841b4824302ae043c0fd85d103ce2b9c5008985164e083401a80851cc22ce405383790482091c2fb864d165e292459d8dc70071043e070809d010309d4023879680cb2a14032811110b5019604e8a8501c20da4028885d00ca118c23585c30b92211c0b58259046e055c42b83c703ce095c120824700820a544f5828305260ea4087832707c2020450d429582d617dc15d829084af014442e84a1073217ec1f08597151a214a0f3c26b186231f2032c4a1150a03840db829502ae079c05880b504ae30c40cd827509ba137c28985d30ae601920f3c0511032079a14aca8500a209840db81e78892217409d885719f60f1c39887330dae305c6a784b7088211840bc854910a5027654280d1052e079c0fd8053106205ac15f8c73086239841ad809d036e02ac096828d0776055c0ce812b0ba208dc08882951085079e07084a101a20a5c13a800d185a079a14bc0e103ea085c51387fa81c32a1407042958222035c41f883b0dea1b4c2a4856902e90a4e141885b10ae214c09d8de31a9d09fe2c7824d9bb20932070c4a101c2056c31340d781ae0932070c29304fe189a032c1fb02d6019406e80e085071104028891c84ff12840d083e3099210ac5ed827f0bbe0a543428282852b10ac241833c84ff09fc1f180530732045413581ea84ff07d413f4293861e2fac313428d808e01040784283896229c40cfc1b7004a067c027839681e703cc71580f0840326e41fd41e78402079a04dc2010bf1004e100801280df01bc04d40098012026a140c20105b109fe409809a80cf019c04d41898312026a0e7c201039d09f6100865c84f70804146427984021ed213bc27f0135054e0a9809a84eb08043d9400f8402003a139c2010b6d002e100800a84e3080426b426b84021de2130c9df0135097e10089e084bb0804764425b8402347212cce810135095e1008d4884a308042a7424b840235e2123c2011d6d09061008ed0847f0804744422f840235ea116c201185d08ae1008be4844b089404d41c5838a026a114c20117f9089e14c809a8433086404d421d843a026a10dc21b0135085e10b809a83e707cc04d40b9840202e20ffc20103fd087e117809a838f071c04d4209844e026a0fdc201053902ce059809a83f3186404d41f58ac6026a05bc0b7013507c670d8024804f009c4c0820312b507b613a808f003907ae24d860283cf3b2433c41858b2a39ec0c28205148a0fe457541e59cf606141098a51169e0fe45b141df96aa2b241088b1083b72a845338211150d074e17186728303153409a40098012060207dc00901f506a600481a88157002405540f5801203d20e8c0090455031e00480c6839300241044069801201a20a9c00902a501ee004807a834b00240ed419f80121f1a035c00900d506760048c58833700246654131801204c20c3c009121d05e6004893482e7002438d4169801207220b2c0091b6104f6004813c829f00246a241458012173a0a0c00918ad04de0048b9a826b002427d402580120092095c437085632ea094c1f10135049644d801f1049037e5128a1907f227a203bc06705be026a036c26900ce077c06f809a804306e40db8ec71b06026a00ec2291576026a008c06d001213cc010812500ee0b84008801d09ca13dc16d873a80ef09a403387ed025203940db809b037201da094c1b700ce026c0dc81d0824b06e409282b30f32361a092c12505661e92092c0d30e7e)))) (q (q (ReplayFast.packedGroup 6 0x742e58237016a05cc012855f004e12bc3848061057a3c14145816d04a604dc29481b480c301b400e85cb020a1c9c2f485ad030d009603680fd003a017c01384af0b961c240088167059202d4012823880bf01b40fa801c80b3072c0d9403b858e066a019c06d0936052a016c06d005a2d8458a8033018a15fc03a8b54806701b456e806d018628b402c8b15005a2d84706868d0c8a195c2bf81fb00da2d540ec807500da27340618a2d141a03b4041875100ce08840608143006500b60368add00da2a8403680c3145a0164702806d00be00ec01680e9018a144c50680eb139a00a40618a2d00b201840eb8b3f029209f4528405f80da00b40748a0d01d627340148b15018628b4041801b018a00ec02c806300c2050c0eb80a7167e0524528805f048a1a640ac80f90239017e036805e80c71904322864b0d3e064410a402d80da00ec061802d01e20764062402d80da2d5401d80c3145a2c5407289cd02fe02dc052802d159a086457884bd0d32004c122402d80b200b4031863f0c82306433f82b6814b01b4052417f80da2d540bf806d01ca2734566802d007614a40618a2d00b206bc0f340fb8a1e03ea0d7c06d064e0cbc5e98b4e82ff26b401dc06d154201b45ad803b139a2c5407581ae80bf0b3c1198b46807701b458a80c3145a31ec34686570c8a016402f8aa1039a283407880c50106345c3d4875101820c9c5a7814302fe2fe41f1803a839b01b40fb41af8b0e2d52061c06d035e030a02ac0550399030e03680c301b6006c5aa8b15046a09420f5c01f10bd06be0718aa0818701b4550403b80da00ec033c1af0c42019c0d781eb05ba07fc06180db01ca077464d8238818701b4061406780da019c061c1af162a07fc0f582dd141a006c0618b610afe17545aa40c380da2c5411a854d145a2b7404180591c161a3432b80c3074215cc2948b5b0b0e188c5aa406780da2c540f5806716c215fc0f6406780da2c540f5806716b607de2c381ed81d22d52033c1af03d60b7429480670ae615340fb406780da14a4033825507120f4c5ce80cf03d9095629484a106be07ac1ca851101b633bc29c42518afe2d82127c06d164908fe0368dd482ab01b40aa423780da023c046895d004e1c22116c06d0e4d04d603683f1004e06e42a3813480ef2a1403b422b80da127c21c877d05022572113c06d131908760368b58841b03a4106421b80da26b40ab8b4d18622d6c10e8b530436036c0728a2b02aa272c017836b1bde1e0a10fc06d153d087603689ad01d22a7a10dc06d135a30c45438a9f0b062a8210bc06d04a90836036877a841301b465641ff85ca07aa0edc06d03b50016036800483fb01b40fe40a98456055c054839d011e08fa0fec1bb1635032e04d80c4811715d458b40258116032c012414783fa16140a341fd96a6160c58841fb962a2d6c2be8b6083e7282c3d58b12822f045c102857d15e507ae134806d1d55079e702806283a73abc54341d195422a1c10989ee801b0974006824683672e441448708815f01b40d94031806202bc42141cb890a11ec23f8477050e097a0e3c041048d06d60ce81e0812f371c1f6813f0da2000c04b8c8d1251000e01a8c5b0005058e36286470001040e3e88051101d005e00b81630205005e0da8820802b005400b84ef03fd02ce4518088814f02cc05341bb837601b450941bb842606be0368b64834b01b4135801a833705cc788418d847a2fdc11c418b846208d43044181836e06e400e417590aa0f0442b416b90160f0440441658bd203120a5c61f1d6904f62e88250811306e40fe8088823f2c3c4df8b13023e2b6208cc54d0a82007201fc03f101a007c3ec4117941615f450740d395da06bc5884077822e17a403b40bf8bde150c6b785df0e1101de069807701fa019c08c82dd027a1c1c73480be827b045c03b85ef027902fe07e822d017e048209ec0fd1b2203f4033803f062239ec0e582030295045e03381d30039036606c89b0822304441e283cf11e1044647283c711c10176218842d07e60172063c0131071020604087268147004c02b883880f3151c6b740138026007c03c8bed108501e600f8111059a207425980ef1ce6004e00f80a3108a044440e82cd1e3a1f3408b883b196a01e413684b30c4e004403680c7069a004c04285350a6e1bbc004848b1081045e00f88450222028c40e8f1d0f9a00441e78773018e20da051c01f108a044440e80a313821f32088ce6b003e045c42282cd18ee02140d0819910861f342258cfd00221b546e48110822f0b14036811704862eac75187fb025a11dc09e411798ee007c2e586d10ace0b1409f801100da15c40688ea30ff604b441f884308ee0f1c1d2806b0472045c2a9821b1aea162209ec01f1086172c3688571107e0f1c2b383a5058a01b42c58553022f04fc7888be70c05044641e81a5107501ae039806b02c9043e1de86d8814306e4050405380a607aa07ecd83041103ee0dd8593026903d6033827681e7172c0e840e191d221bc4318f291a5d031666c821e80bb017401240ab92b6265c1088980814f071410f40a18a52060204ec3870e5502260a08f0280ff0f341e3807f079a0f1c48840879ce61f6a036c08700a601b4062408780620284044805100a6021c1a081ac810f00c404480510056021a044c09d0111028603680a7013a) (q (ReplayFast.packedGroup 6 0x14342a384b3095635bc250813d06fa08dc113824f071a05b40cf423784860f1409dc0570381047e28685471ade099c0db809504ba143411a808901aa14c42a9811f096612641cb824306b6015c41f813b078a39b208fc32704ce03dc068823501aa04760d681110286047c11b811d00520152133c09504ba143411a80890a8e35bc1f1821f81c2001210dc4a1027a095210cc0dd01d2078410c821b043d08962e582548437011c123821b0b0600b210fc0e90209086610c8225005a087c0ac814b01821994053421f8b06087a0f8c0f903e20562109c0f90426041a128c1590296092407e40798a1a01e2126c2510b0a0932128c1370af208da126c577046504e60158124826704cc09c4221865e07b2001c00301c107c61988260827304e40f841f9978e025c29982711de60a420fbc459012d068e11a8066832f065c00f8826829b1f5400f814c806321cc00f81a2802f00c400b41038062040a0c6c031031905d6018817482d700c40b540c78062031a092c031024900d6018803480ff00c403f408580620212049c031012502660188098827700c409d40ef806203ba085c031021500de018803680e300c403841ef806238420d6c031035907560188744838700c446b41c18062215a0d5c03111b1068e018891a832f00c444e4195806224620afc03110190556018891c829b00c4404413f8062203a096c0311021043e0188854820300c43f940e18062189a06bc0311109032601887e4816f00c446f408781f2079c10180bc80d704047a44065806206b40ed406381f201362bf82208073043c73c85750d9d00960aa8355012d00260188e73009a189c00440159b862a5a001cd190006025c29985cb007209bc25782c907fe159c460811100c60c5409687fb038611dc23f8be70552154c403863b0e160d743698165075607e405d80648007346400f80b7010e00c468c80b7012e00e400f806b10ea0b2c1ff85b3027e14cc2e5826f095e050c22f80d1173e065c0af847f0876230443881d503de070c0498be7000607e400a8024816f0b2c04b8533012e0f3c06480d71a9e1bec38686f90d961bd4369844d003e230473987fb0fae16cc1ff847702be0c542b381ef066a16343ea82f5048602dc18140d780d639cc01f40c9812e01ac1e7844d003e172c1338c350daa169420d86f50df21c0430e86d30dba1b2c0a686b90ace2f8c19a82d70b2e0fe412181f911820382035c09700d60b2c06b819501920f3c226824c832b0f3c24f85cb059e1b5461a86f90df6169438185c10e1a1874201856704aa154c0d140d781ae0b2c2e582751dc602b40d7824300de0504666853880d700c468c81ab093e172c09f82c907fe39cc63980f30ada01aa06bc533012d00e623481f7003e00e4460884a807300c40fb801f032a06643e78267012e346401c844d07860c5406b86f90dba1b2c2998be31a7a05320cac40703ee007c68c81950382212a0cac03103ee00e400f80970786035c37a86d3027e0b241ff8cd7032907de0188c7703ed018e018806310ad07de42380511a3200e204bc013012d062630f8188812f00c446a402b806200aa035c097055201ac77981e083d72e440748c48836f04dc07c832f04c10596018885500a2024a045c0310eb20f341e781ea808301040b2823e8103056404589fe808300c428e80210496010404081b7093a0a0421480050bd2189c2cf88a5015106de1258041000a055c04084a10a3a17a41ce80a90b4600c42c9862705820a9a040c0810bd2006a0a3c1b70372017a018c4910061028e05181f680eb01d4128406d80da051a065c06d0195045e0368116811701b404541d380da074a0e8c06d03a107ce03681f2830301b40c040ab80da02aa069c06d01a505960368164823301b408c402780da009a0c2c06d03090436036810c83bf01b40ef41e580da0792155c06d1b2d07e603681f8804301b4010406f80da01ba004c06d0011063e036818e831301b40c442a980da329a153c06d09010a8e0368796854301b4364401b80da006a14ec06d0f150a6e0368bac818b01b4062429980da218214bc06d12790a56036895c852701b470c429180da374a147c06d15950a360368d56851701b449d428980da2592143c06d14150a0e036899284ef01b44c8427580da2d12136c06d131509a60368a0684c701b4575426180da2c3a12cc06d1699095e036898884ab01b4301425180da2d52122c06d133508de0368b56846701b458b422180da273a10ac06d14a507fe0368aa283f701b44ce41f780da2b420f6c06d158d079e03689b4839b01b451c41b580da26020d9c06d130506be0368b0c833701b44c7419180da24c20c3c06d12a105fe036893282e701b4148416780da0a3a0acc06d1625052e0368ad8826f01b4588411f80da2b6a08ec06d1411041e03689a2820b01b454340fd80da27f207cc06d137d030e0368aec818301b457140bd80da26ea053c06d14510296109802c81470844016408180da0202041c06d005a29141038a4680ef01b4574820716110186036802d0aae01842c1811e80eb01b405e8a0880c301b45058213162500c6018806080cf01b407e4063803e014448c401d80da007202fc06300ce017c012862680bf08b402f406780c6009425980a280c701b403b872700bd01860368106804b01b400880fd00be) (ReplayFast.packedGroup 6 0x127c250800511d2126c244800710ea110425d86fb0e1a155c1218c210b1e002e00a85670a6217bc0404007893e05bc25088e90936122400f8161096a0552002c005093e128400385ef018a1b0c0f24007847e1b0c06f4005894217d42f58dc30146002c0dd4001801a000400280490722145c18882730172046c046809104e2051411540058002003461881e1001e001400085e90bbe00342f78007037201e41c5802b0052380c0d9819b0afe07ea015c1b5044e06fc2bf824480530e0405a8547172206e428680590e120a140d480b319020722003c0010a1a003c002800d004e0a5402f80bf039e120c106805f001e0a7400380970762009603f80930782065400f8870801f00ac0128029095600040068095001e13b41388529016a02c41c0805f172204f401780db046230f40e4877c805f01740c9400f8056000404a80250a1a00a4255800d026a3bcc22c83d91a6a322c0ad8bc706a6177c2f480bf01b60c745c78c1b0022003c02f807b1721003e006806b0002003c0e7807902e2021c14e826f005e08cc0538043018100be121857f02ea13340b58113042900ae01484ab0002003406e80e907160f941388097012a3bcc299802b03e2043412c828f048613042ef81eb04f201c2014c00d18620002003c1b7010e0a74014832f040607b2000c02d00060004126806d0a522f4c016800300da001c000c003005a06040068037007e02d4126806d0a5214dc0f7802f006a12840a2803b191604c407086110002161413581de80030c9c09b81b501f20cfc00082610c821afc1b5403b800600dc017803b01c203bc18c8047003e090c3ed87d7078e04da023c103019100ee01f800d005a000c036818102f209342948537006a116462984ad01b62ecc6d38c80806b051401a402f807e00bc0168003001a01b429b824d180226b40c0801d0232032c0508c8104a602ca017c00d005a000c01f806d049a14a405880b5030200bc2a68c01190203ec01d402f803a08bc0eb802e807f000c006803f006d00be016802f0106052403b403f807e00b404c80e1008a0c6403f4045805a04dc0ef82071936030a01fc02d030212ac22c8557049a01b4019849b0a5214dc476815b19160514092814d00a609e44e08597099a1bfc0874037800a116445e402f81f2081c05e400b99360822001c03f001a002c074802d0aae00dc00180b9064a0112001c00d0746002c1f083e3000a00bc0018064808b053405c808f003a075c06c4037801a011c0ed400b801a03a406e802d030200dc1f0845d0016003c2ab802b024a04cc0228068806f003410c800d074600bc0558293003a023c01b80b507120dec09e8487015a00d404d8bd5050a072201fc219001900de07480dd005a155c056809b189204e2017c00d000e03a4082802d0af2003400380e9019e07fa003c097005a06dc0178585000d00be0168097036e0844017822103bd00be01680cf049900a6131832f01850036017800d006e00a40be8041006b128412a4029801a00bc0fe8029000600340168557038600bc006802d0132155c014803507ce07440d680c504f623a409280970776379438086b901c600dc00f824304c20b4c0de829f1a8203fa017c035006e0034016817b0aae07f426280ed005603440924029801a00a401b800d018a00bc0eb8060805f003401685570aaa0f941f083bb006e084c15081e3064e0314289827d04521f0447481e50b2e02641008b73005e0be40a48162806f00340ab80c4806b0034014c01b005a03c411a824c801b00340338029006e38cc01b8097001a00d40f981f1013a0cc402a4037801a00a41f080670a32096c193803503e6045c12880f8806b00a40068037005200d41f28005001a063201ac029001a00d401bc0e303a500d60068067019e08f2014c00d00ce00a402782468053012c0068063012e00a407b8067094204442f48cbd006a069c0d0861f048206140b7803f099a088c0d8403580ce1464010855b01e203dc095874f03ae03840a08241177a06b401b80350c39018e06981b7013a0cbc02ac107040a02f2025c029039e003406980550096025c0db8063065e0276134820504c5012e02a8029039e003406980670a3235bc2a283b1012a04442f482290096061449488e904460f044374095893617bc0024055801a055c0334029801a07cc06985870a6603f407c824902950036014800d004a055c0f0400d8052008402a809502760e0c1f08041012e047c28c85df031600340bf811d013905fe141826d066205fa0c5c19104ae0cc413b413b956e047e01481e0812b13141f184bf156e07e202ac00507c6013655b823e805300a407c850d0a8e35bc02a83e301e2001c11a804c80ab151c014819102fe14346b784a101f2041c10781e7000a177c12f821f0a8e143401081410112062c067805501e100a62a380210052025c02a80f1012a097411880cd00f201ec155802104a6053a088cd350009015628683e11add00a62868547064e044407880ed1ade12841f180050bbe047c29c85290b6212bc12f8ba105160914144802900aa050c0d6411f8a8e14346b783e301c104760e580b301c10446193850d012a08d412e823101aa02240688267023a04dc0d7811109660f140188197054a04ea08ec11f064e099c07b80d1012a0974286823501120354066811d04ba))) (q (ReplayFast.packedGroup 5 0x57c0048085135204b40ea849f0b96006c37586fb0e1a3b540798f0d0ace228c001825500fe36f42a988070025005e011801708ae088a00bc017004a021200bc0170446127c37586f70d1e123c66d401786d2048c00480850dd61bdc347848f182a042418d400d8032271437b868f00a2123c00f8027010a005c0bb800d003201444e286f70d1e007c0138017025d009e00c814300a206b40048027022604840e64027803200960048222801b127c4e286f90cc61b2c37a848f003e042402d8013184e003400886b701e602da010c1f7000e132200ec00102a500260288008803700040374015864e0c2a009c455012d003e1e2815c8017000407a4009801612cc15c829901de00042e8806f00110036028800b803e035a003c3e5012d001600081888007000425081f504490006002800b003a08fc00080050a1a007403385471ade000c14b818f004200542ef825f000e0774132800d049e03c405d823501a208c406a80cd01120384261800f029e01ec1298166801f14c404b8edf089a0f140938197006216a42df871717ae3a340c182a502c20702006c3e307c20092003c18f004203ac03e8073049e025c0d483c5002606aa002c015000e003c04b800d0009003e03e81e1001b00ac000c001003a031400d8015012e2fe4014800d0016003a006c32d0019000603e80008037007400d80c50006009c14d80a8804f03140ab817b008100760038015804e085c013802d002a326c0ed4015805a02d401380b1002a00bc10d4015805a009c001801d034a055c12a8015022900be12581da804f00b40008027016200d412e813d005e0fcc0b681870e1100be058802f033900d6013802d1862017a013c02d000200f405c811b1862000c14a8027171e177c116402f828e09ca016c1d1015e00ae0e38000804b08fc07085b1018a025c77980058a660a42001c4730942126c00180251ce20012014c269014a0982007c159014a0a1a005c1d90001001e0728000800b025c04583cb0125000e0018005000e0004075809f03a10016001809f0009001e0038003013e01d2001c003001e002a00ac0e70001003e25080030bde0004073804480170004073821c800f17bc10e4003800a128424f849b000600b404c855702ca049408788e902c219a2002c4a10bde01341514003800a090c003800b03be039c001400b8486128464d813701d2085a003c5ef00290016002824313d9001623b87fb093600140d681510001001624d849f000a001c005801f00a20552005c0070332127c250800511d2126c43a844103d2002a006c07501d6000a005c48909761bec386855704863084005827e800f) (q (ReplayFast.packedGroup 3 0x1402b40018002000c25980070b3e168402b80110006187c01984c70039001e00184b30416015a000c01f0006126c000845b034e312c2648021016e0f7400781aa8003007c26681c30002000c24d80110242042c08080070016187c05b800d0042068406b8eb3010a0ae42e88129047208ec0b980db019a00240d1400d8a660f2c17b8a5914ae144400a400b917a1b840fb85330796296414685291bad001e001801f000e0f7401c81aa801307140b44003800639cc004400380ae000c22180090926007c0288b930df21b7406b80b70dde16a404282b9074e1c640054009801a007c0804003802e007c006813f008e) (ReplayFast.packedGroup 0 0x31c00184b30002))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok22945 : (runProg 6 (evenMask 217) (s22945,get4 s22945 0) p22945).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1.H1 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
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
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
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
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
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
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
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
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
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
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1062 := (m.upC 20 0 [28, 4, 52] (by decide))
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
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1491 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1549 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1554 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1566 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1588 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1600 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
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
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1654 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1655 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1661 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1663 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1664 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1667 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1670 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1676 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1770 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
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
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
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
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1874 := (m.upC 35 1 [33, 39, 43] (by decide))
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
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1968 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1983 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1984 := (m.upC 37 1 [39, 45, 5] (by decide))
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
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2038 := (m.upC 38 1 [36, 54, 6] (by decide))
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
  have Z2071 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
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
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2173 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2195 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2197 := (m.upC 41 1 [43, 57, 9] (by decide))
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
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2327 := (m.upC 44 1 [60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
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
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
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
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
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
  have Z2734 := (m.sepC 53 (by decide))
  have Z2747 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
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
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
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
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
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
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4069 := (m.poolC true [11, 25] [16] 0 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4137 := (m.poolC true [13, 25] [16] 0 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4338 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4425 := (m.poolC true [25, 28] [16] 0 0 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 28] [32] 0 0 (by decide))
  have Z4428 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4433 := (m.poolC true [25, 35] [16] 0 0 (by decide))
  have Z4435 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4436 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4449 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4465 := (m.poolC true [25, 62] [16] 0 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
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
  have Z5618 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 15] [40] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 15] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [15, 29] [46] 0 1 (by decide))
  have Z6269 := (m.poolC false [15, 39] [40] 0 0 (by decide))
  have Z6278 := (m.poolC false [15, 53] [40] 1 0 (by decide))
  have Z6280 := (m.poolC false [15, 53] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6400 := (m.poolC false [18, 63] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6448 := (m.poolC false [20, 63] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6576 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6580 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6584 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6585 := (m.poolC false [29, 53] [40] 0 0 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [29, 54] [40] 1 0 (by decide))
  have Z6592 := (m.poolC false [29, 54] [46] 0 1 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 30, 57] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 29, 54] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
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
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [15, 30, 53] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [20, 54, 63] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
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
  have Z7665 := (m.poolC false [23, 30, 57] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 30, 53] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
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
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [30, 51, 53] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [30, 53, 57] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [30, 53, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [30, 54, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  intro h16 h26 h30 h56 h60 h64 h72 h78 h84 h87 h90 h91 h120 h124 h126
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u83 := (R u91 (R u87 (R u84 Z967 84) 87) 91)
  have u20 := (R u84 Z989 84)
  have u23 := (R u87 Z1148 87)
  have u88 := (R u87 (R u84 (R u72 Z1233 72) 84) 87)
  have u27 := (R u91 Z1360 91)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u62 := (R u126 Z3158 126)
  have good : Claims4 f s22945 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z5002,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1095,(R (R Z6981 u64 64) u88 88),Z1095,Z1095⟩,Z2195,(R u126 Z3208 126)⟩,⟨⟨Z194,Z5215,Z194,Z194⟩,⟨Z1501,(R Z7330 u16 16),Z1501,Z1501⟩,(R u109 Z2325 109),Z3491⟩,⟨⟨(R u65 Z437 65),Z5732,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1770,(R Z7626 u64 64),Z1770,Z1770⟩,(R u49 Z2526 49),Z3764⟩,⟨⟨Z741,(R (R Z6458 u30 30) u88 88),Z741,Z741⟩,⟨Z1979,Z7834,Z1979,Z1979⟩,(R u56 Z2852 56),Z4338⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z5063 u78 78),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1138,(R Z7033 u64 64),Z1138,Z1138⟩,(R u43 Z2225 43),(R u126 Z3294 126)⟩,⟨⟨Z255,Z5279,Z255,Z255⟩,⟨Z1575,(R (R Z7366 u16 16) u30 30),Z1575,Z1575⟩,(R u126 (R u109 Z2363 109) 126),Z3553⟩,⟨⟨(R (R Z508 u78 78) u90 90),Z5782,(R (R Z508 u78 78) u90 90),(R (R Z508 u78 78) u90 90)⟩,⟨(R u107 Z1828 107),(R Z7663 u88 88),(R u107 Z1828 107),(R u107 Z1828 107)⟩,Z2575,Z3864⟩,⟨⟨(R u72 Z812 72),(R (R Z6600 u30 30) u64 64),(R u72 Z812 72),(R u72 Z812 72)⟩,Z1996,(R u126 Z2989 126),(R (R Z4452 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R (R Z5121 u26 26) u78 78) u90 90),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R (R u87 (R Z1199 u83 83) 87) u88 88),(R (R Z7187 u16 16) u64 64),(R (R u87 (R Z1199 u83 83) 87) u88 88),(R (R u87 (R Z1199 u83 83) 87) u88 88)⟩,(R u43 Z2244 43),Z3352⟩,⟨⟨(R (R Z321 u8 8) u23 23),Z5494,(R (R Z321 u8 8) u23 23),(R (R Z321 u8 8) u23 23)⟩,⟨(R u87 Z1613 87),(R (R Z7425 u30 30) u88 88),(R u87 Z1613 87),(R u87 Z1613 87)⟩,Z2478,Z3635⟩,⟨⟨(R u107 (R u91 Z558 91) 107),Z6118,(R u107 (R u91 Z558 91) 107),(R u107 (R u91 Z558 91) 107)⟩,⟨Z1869,(R (R Z7740 u30 30) u64 64),Z1869,Z1869⟩,(R u113 Z2708 113),(R (R Z4071 u26 26) u90 90)⟩,⟨⟨(R Z906 u20 20),(R Z6823 u88 88),(R Z906 u20 20),(R Z906 u20 20)⟩,(R u56 Z2052 56),(R (R u60 Z3078 60) u64 64),Z4656⟩⟩,⟨⟨⟨(R (R Z162 u8 8) u20 20),(R Z5158 u78 78),(R (R Z162 u8 8) u20 20),(R (R Z162 u8 8) u20 20)⟩,⟨(R u91 (R Z1411 u83 83) 91),(R Z7294 u16 16),(R u91 (R Z1411 u83 83) 91),(R u91 (R Z1411 u83 83) 91)⟩,(R u45 Z2299 45),Z3433⟩,⟨⟨(R u72 Z386 72),(R (R Z5618 u26 26) u90 90),(R u72 Z386 72),(R u72 Z386 72)⟩,⟨Z1664,(R (R Z7563 u64 64) u83 83),Z1664,Z1664⟩,(R u113 Z2508 113),Z3708⟩,⟨⟨(R u45 Z622 45),(R Z6348 u64 64),(R u45 Z622 45),(R u45 Z622 45)⟩,⟨(R u109 Z1924 109),(R Z7791 u30 30),(R u109 Z1924 109),(R u109 Z1924 109)⟩,(R u126 Z2778 126),(R Z4156 u78 78)⟩,⟨⟨(R (R u84 (R Z1038 u83 83) 84) u88 88),(R Z6873 u64 64),(R (R u84 (R Z1038 u83 83) 84) u88 88),(R (R u84 (R Z1038 u83 83) 84) u88 88)⟩,(R u72 Z2088 72),(R u126 Z3188 126),(R (R Z4924 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z5013,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1101,(R Z7003 u30 30),Z1101,Z1101⟩,Z2203,(R Z3232 u64 64)⟩,⟨⟨(R u1 Z207 1),(R (R Z5239 u26 26) u90 90),(R u1 Z207 1),(R u1 Z207 1)⟩,⟨Z1510,(R (R Z7335 u16 16) u88 88),Z1510,Z1510⟩,Z2329,Z3500⟩,⟨⟨Z459,Z5754,Z459,Z459⟩,⟨Z1775,(R (R Z7643 u30 30) u88 88),Z1775,Z1775⟩,(R u49 Z2531 49),Z3823⟩,⟨⟨Z752,(R Z6574 u30 30),Z752,Z752⟩,⟨Z1984,Z7843,Z1984,Z1984⟩,(R (R u56 Z2861 56) u64 64),(R (R Z4427 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z5067 u78 78),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z1143 u88 88),(R (R Z7109 u30 30) u88 88),(R Z1143 u88 88),(R Z1143 u88 88)⟩,(R u107 Z2229 107),Z3317⟩,⟨⟨(R Z271 u8 8),(R (R Z5432 u26 26) u90 90),(R Z271 u8 8),(R Z271 u8 8)⟩,⟨(R u91 Z1599 91),(R (R Z7376 u16 16) u64 64),(R u91 Z1599 91),(R u91 Z1599 91)⟩,(R u45 (R u43 Z2395 43) 45),Z3591⟩,⟨⟨(R u43 Z519 43),Z5810,(R u43 Z519 43),(R u43 Z519 43)⟩,⟨Z1841,(R Z7673 u88 88),Z1841,Z1841⟩,(R u113 Z2602 113),Z3880⟩,⟨⟨Z822,Z6758,Z822,Z822⟩,Z2020,(R u60 (R u43 Z3005 43) 60),(R (R Z4468 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z5139 u78 78),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R (R Z1275 u26 26) u27 27),(R (R Z7237 u64 64) u88 88),(R (R Z1275 u26 26) u27 27),(R (R Z1275 u26 26) u27 27)⟩,(R u60 (R u43 Z2248 43) 60),Z3372⟩,⟨⟨(R u72 Z330 72),(R (R Z5599 u26 26) u90 90),(R u72 Z330 72),(R u72 Z330 72)⟩,⟨(R u91 Z1617 91),(R Z7455 u30 30),(R u91 Z1617 91),(R u91 Z1617 91)⟩,Z2483,Z3653⟩,⟨⟨Z579,(R Z6198 u30 30),Z579,Z579⟩,⟨Z1877,(R (R Z7775 u30 30) u64 64),Z1877,Z1877⟩,(R u113 Z2718 113),Z4088⟩,⟨⟨(R Z934 u90 90),(R Z6850 u30 30),(R Z934 u90 90),(R Z934 u90 90)⟩,Z2060,(R u45 Z3121 45),(R Z4904 u78 78)⟩⟩,⟨⟨⟨(R u72 Z172 72),(R Z5165 u78 78),(R u72 Z172 72),(R u72 Z172 72)⟩,⟨(R u91 (R u84 Z1444 84) 91),(R Z7299 u16 16),(R u91 (R u84 Z1444 84) 91),(R u91 (R u84 Z1444 84) 91)⟩,(R u45 Z2307 45),Z3452⟩,⟨⟨(R u72 Z394 72),(R (R Z5626 u26 26) u90 90),(R u72 Z394 72),(R u72 Z394 72)⟩,⟨(R Z1673 u88 88),(R Z7588 u30 30),(R Z1673 u88 88),(R Z1673 u88 88)⟩,(R u113 Z2512 113),Z3716⟩,⟨⟨(R u109 Z659 109),(R Z6402 u88 88),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1943,(R (R Z7795 u30 30) u64 64),Z1943,Z1943⟩,(R u56 Z2795 56),(R Z4168 u78 78)⟩,⟨⟨(R Z1063 u23 23),(R Z6916 u64 64),(R Z1063 u23 23),(R Z1063 u23 23)⟩,(R u45 (R u43 Z2103 43) 45),(R u126 Z3195 126),(R (R Z4953 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z5020,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1108,(R Z7007 u30 30),Z1108,Z1108⟩,(R u43 Z2212 43),Z3242⟩,⟨⟨(R u65 Z227 65),(R (R Z5246 u26 26) u90 90),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1516,(R (R Z7339 u16 16) u88 88),Z1516,Z1516⟩,(R u45 Z2334 45),Z3519⟩,⟨⟨Z470,Z5761,Z470,Z470⟩,⟨Z1782,(R (R Z7654 u30 30) u88 88),Z1782,Z1782⟩,(R u113 Z2551 113),Z3831⟩,⟨⟨Z773,(R Z6582 u30 30),Z773,Z773⟩,Z1988,(R u49 Z2902 49),(R (R Z4433 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z5093 u78 78),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u87 Z1188 87),(R Z7166 u64 64),(R u87 Z1188 87),(R u87 Z1188 87)⟩,(R u107 Z2234 107),Z3321⟩,⟨⟨(R u72 Z277 72),(R (R Z5438 u26 26) u90 90),(R u72 Z277 72),(R u72 Z277 72)⟩,⟨(R u91 Z1604 91),(R Z7388 u16 16),(R u91 Z1604 91),(R u91 Z1604 91)⟩,(R u109 (R u107 Z2421 107) 109),Z3615⟩,⟨⟨(R u107 Z542 107),(R Z5994 u30 30),(R u107 Z542 107),(R u107 Z542 107)⟩,⟨Z1853,(R Z7678 u88 88),Z1853,Z1853⟩,Z2628,Z3884⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z6775 u16 16),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,Z2043,(R u107 Z3042 107),Z4572⟩⟩,⟨⟨⟨Z87,(R Z5147 u78 78),Z87,Z87⟩,⟨(R u91 Z1292 91),(R Z7261 u30 30),(R u91 Z1292 91),(R u91 Z1292 91)⟩,(R u60 (R u43 Z2252 43) 60),Z3380⟩,⟨⟨(R u87 (R u72 Z334 72) 87),(R (R Z5603 u26 26) u90 90),(R u87 (R u72 Z334 72) 87),(R u87 (R u72 Z334 72) 87)⟩,⟨(R (R (R Z1648 u16 16) u30 30) u64 64),(R (R Z7460 u30 30) u64 64),(R (R (R Z1648 u16 16) u30 30) u64 64),(R (R (R Z1648 u16 16) u30 30) u64 64)⟩,(R u49 Z2491 49),Z3675⟩,⟨⟨Z602,(R (R Z6260 u16 16) u30 30),Z602,Z602⟩,⟨Z1884,(R (R Z7781 u30 30) u64 64),Z1884,Z1884⟩,(R u113 Z2726 113),Z4120⟩,⟨⟨(R (R Z960 u20 20) u27 27),(R (R Z6855 u30 30) u64 64),(R (R Z960 u20 20) u27 27),(R (R Z960 u20 20) u27 27)⟩,(R Z2071 u8 8),(R u126 (R u109 Z3141 109) 126),(R Z4911 u78 78)⟩⟩,⟨⟨⟨(R u72 Z178 72),(R Z5173 u78 78),(R u72 Z178 72),(R u72 Z178 72)⟩,⟨Z1477,(R (R (R Z7308 u16 16) u83 83) u88 88),Z1477,Z1477⟩,(R u109 Z2314 109),Z3460⟩,⟨⟨(R (R u72 Z402 72) u88 88),(R (R Z5633 u26 26) u90 90),(R (R u72 Z402 72) u88 88),(R (R u72 Z402 72) u88 88)⟩,⟨(R u113 (R u65 Z1720 65) 113),(R Z7601 u30 30),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,(R u113 Z2516 113),Z3735⟩,⟨⟨(R Z665 u78 78),(R Z6416 u30 30),(R Z665 u78 78),(R Z665 u78 78)⟩,⟨Z1962,Z7813,Z1962,Z1962⟩,(R u87 Z2833 87),(R (R Z4202 u26 26) u90 90)⟩,⟨⟨(R u87 Z1070 87),(R Z6924 u16 16),(R u87 Z1070 87),(R u87 Z1070 87)⟩,(R u109 (R u107 Z2140 107) 109),(R u126 Z3199 126),(R (R Z4980 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z5046,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1127,(R Z7021 u64 64),Z1127,Z1127⟩,(R u43 Z2221 43),Z3261⟩,⟨⟨(R u65 Z237 65),Z5268,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u126 Z1554 126),(R Z7358 u16 16),(R u126 Z1554 126),(R u126 Z1554 126)⟩,(R u109 Z2357 109),Z3545⟩,⟨⟨Z489,Z5769,Z489,Z489⟩,⟨(R u107 Z1815 107),(R (R Z7658 u30 30) u88 88),(R u107 Z1815 107),(R u107 Z1815 107)⟩,(R u113 Z2555 113),Z3859⟩,⟨⟨(R u72 Z808 72),(R Z6588 u30 30),(R u72 Z808 72),(R u72 Z808 72)⟩,Z1992,(R u60 Z2949 60),(R (R Z4448 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R (R Z5117 u26 26) u78 78) u90 90),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R (R u87 (R Z1195 u83 83) 87) u88 88),(R (R Z7179 u16 16) u30 30),(R (R u87 (R Z1195 u83 83) 87) u88 88),(R (R u87 (R Z1195 u83 83) 87) u88 88)⟩,(R u107 Z2240 107),Z3328⟩,⟨⟨(R Z298 u78 78),Z5459,(R Z298 u78 78),(R Z298 u78 78)⟩,⟨(R u91 (R u87 Z1609 87) 91),(R (R Z7396 u16 16) u64 64),(R u91 (R u87 Z1609 87) 91),(R u91 (R u87 Z1609 87) 91)⟩,(R (R Z2458 u16 16) u64 64),Z3619⟩,⟨⟨(R u107 Z551 107),Z6050,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1861,(R (R Z7684 u64 64) u88 88),Z1861,Z1861⟩,(R (R Z2675 u120 120) u124 124),(R Z4052 u78 78)⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z6800 u83 83),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,Z2048,(R (R u60 Z3073 60) u64 64),Z4604⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z5151 u78 78),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u91 (R Z1407 u83 83) 91),Z7278,(R u91 (R Z1407 u83 83) 91),(R u91 (R Z1407 u83 83) 91)⟩,(R u107 Z2273 107),Z3390⟩,⟨⟨(R u72 Z380 72),(R (R Z5610 u26 26) u90 90),(R u72 Z380 72),(R u72 Z380 72)⟩,⟨Z1654,(R (R (R Z7503 u30 30) u83 83) u88 88),Z1654,Z1654⟩,(R u49 Z2499 49),Z3686⟩,⟨⟨Z615,Z6298,Z615,Z615⟩,⟨Z1889,(R (R Z7786 u30 30) u64 64),Z1889,Z1889⟩,(R Z2759 u62 62),(R (R (R Z4139 u26 26) u78 78) u90 90)⟩,⟨⟨(R u84 Z1031 84),Z6869,(R u84 Z1031 84),(R u84 Z1031 84)⟩,Z2080,(R u109 Z3150 109),(R Z4915 u78 78)⟩⟩,⟨⟨⟨(R u84 (R u72 Z184 72) 84),(R Z5186 u78 78),(R u84 (R u72 Z184 72) 84),(R u84 (R u72 Z184 72) 84)⟩,⟨Z1493,(R Z7322 u16 16),Z1493,Z1493⟩,(R u109 Z2320 109),Z3465⟩,⟨⟨Z406,Z5708,Z406,Z406⟩,⟨Z1754,Z7607,Z1754,Z1754⟩,(R u113 Z2520 113),Z3760⟩,⟨⟨(R (R Z695 u16 16) u30 30),Z6438,(R (R Z695 u16 16) u30 30),(R (R Z695 u16 16) u30 30)⟩,⟨Z1972,(R Z7822 u64 64),Z1972,Z1972⟩,(R u56 Z2844 56),Z4224⟩,⟨⟨Z1077,(R Z6962 u30 30),Z1077,Z1077⟩,Z2175,(R u126 Z3204 126),(R (R Z4984 u26 26) u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z5004,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1096,(R Z6992 u30 30),Z1096,Z1096⟩,Z2197,(R u126 Z3209 126)⟩,⟨⟨(R u1 Z195 1),(R (R Z5236 u26 26) u90 90),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1506,(R (R Z7331 u16 16) u64 64),Z1506,Z1506⟩,(R u109 Z2326 109),Z3495⟩,⟨⟨(R u65 Z440 65),Z5738,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1771,(R Z7629 u64 64),Z1771,Z1771⟩,(R u49 Z2528 49),Z3773⟩,⟨⟨(R Z746 u16 16),(R (R Z6460 u30 30) u88 88),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1981,(R Z7836 u64 64),Z1981,Z1981⟩,(R u56 Z2853 56),Z4368⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z5064 u78 78),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1139,(R Z7035 u64 64),Z1139,Z1139⟩,(R u107 Z2226 107),Z3300⟩,⟨⟨Z267,Z5298,Z267,Z267⟩,⟨Z1576,(R (R Z7367 u16 16) u30 30),Z1576,Z1576⟩,(R u45 (R u43 Z2383 43) 45),Z3555⟩,⟨⟨(R (R Z510 u78 78) u90 90),Z5796,(R (R Z510 u78 78) u90 90),(R (R Z510 u78 78) u90 90)⟩,⟨(R u107 Z1830 107),(R Z7665 u88 88),(R u107 Z1830 107),(R u107 Z1830 107)⟩,(R u49 Z2576 49),Z3866⟩,⟨⟨Z813,(R Z6722 u30 30),Z813,Z813⟩,Z2006,(R (R Z2996 u90 90) u124 124),(R (R Z4465 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R (R Z5122 u26 26) u78 78) u90 90),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u56 Z1216 56),(R Z7193 u30 30),(R u56 Z1216 56),(R u56 Z1216 56)⟩,(R u60 (R u43 Z2245 43) 60),Z3353⟩,⟨⟨(R (R Z323 u8 8) u23 23),Z5498,(R (R Z323 u8 8) u23 23),(R (R Z323 u8 8) u23 23)⟩,⟨Z1614,(R Z7426 u88 88),Z1614,Z1614⟩,Z2480,Z3637⟩,⟨⟨Z565,(R Z6170 u16 16),Z565,Z565⟩,⟨Z1874,Z7744,Z1874,Z1874⟩,(R u113 Z2712 113),(R (R Z4072 u26 26) u90 90)⟩,⟨⟨(R (R Z907 u20 20) u26 26),Z6833,(R (R Z907 u20 20) u26 26),(R (R Z907 u20 20) u26 26)⟩,Z2054,Z3105,Z4676⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u20 20),(R Z5159 u78 78),(R (R Z164 u8 8) u20 20),(R (R Z164 u8 8) u20 20)⟩,⟨(R u91 (R Z1412 u83 83) 91),(R (R Z7295 u16 16) u88 88),(R u91 (R Z1412 u83 83) 91),(R u91 (R Z1412 u83 83) 91)⟩,(R u45 Z2300 45),Z3434⟩,⟨⟨(R u72 Z388 72),(R (R Z5619 u26 26) u90 90),(R u72 Z388 72),(R u72 Z388 72)⟩,⟨Z1667,(R (R Z7569 u30 30) u88 88),Z1667,Z1667⟩,(R u113 Z2509 113),Z3710⟩,⟨⟨(R u45 Z628 45),(R Z6350 u83 83),(R u45 Z628 45),(R u45 Z628 45)⟩,⟨(R u109 Z1925 109),(R Z7792 u30 30),(R u109 Z1925 109),(R u109 Z1925 109)⟩,(R u126 Z2780 126),(R Z4160 u78 78)⟩,⟨⟨(R (R u84 (R Z1040 u83 83) 84) u88 88),(R Z6883 u64 64),(R (R u84 (R Z1040 u83 83) 84) u88 88),(R (R u84 (R Z1040 u83 83) 84) u88 88)⟩,(R u72 Z2090 72),(R u126 Z3189 126),Z4926⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z5014,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1102,(R Z7004 u30 30),Z1102,Z1102⟩,Z2204,(R Z3234 u64 64)⟩,⟨⟨(R u65 Z221 65),(R (R Z5240 u26 26) u90 90),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1513,(R (R Z7336 u16 16) u88 88),Z1513,Z1513⟩,(R u45 Z2330 45),Z3501⟩,⟨⟨Z460,Z5755,Z460,Z460⟩,⟨Z1778,(R Z7644 u88 88),Z1778,Z1778⟩,(R u49 Z2532 49),Z3826⟩,⟨⟨Z753,(R Z6576 u30 30),Z753,Z753⟩,⟨Z1985,(R Z7847 u64 64),Z1985,Z1985⟩,(R (R u56 Z2864 56) u64 64),(R (R Z4428 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z5072 u78 78),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z1144 u88 88),(R Z7140 u30 30),(R Z1144 u88 88),(R Z1144 u88 88)⟩,(R u107 Z2230 107),Z3318⟩,⟨⟨Z272,(R (R Z5433 u26 26) u90 90),Z272,Z272⟩,⟨(R u87 Z1600 87),(R Z7377 u16 16),(R u87 Z1600 87),(R u87 Z1600 87)⟩,(R u109 (R u107 Z2409 107) 109),Z3595⟩,⟨⟨(R u43 Z521 43),Z5842,(R u43 Z521 43),(R u43 Z521 43)⟩,⟨Z1847,(R Z7674 u88 88),Z1847,Z1847⟩,(R u113 Z2603 113),Z3881⟩,⟨⟨(R u72 Z823 72),(R Z6763 u64 64),(R u72 Z823 72),(R u72 Z823 72)⟩,Z2021,(R u60 (R u43 Z3007 43) 60),Z4556⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z5141 u78 78),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R (R Z1276 u26 26) u27 27),(R Z7258 u30 30),(R (R Z1276 u26 26) u27 27),(R (R Z1276 u26 26) u27 27)⟩,(R u43 Z2249 43),Z3373⟩,⟨⟨(R u72 Z331 72),(R (R Z5600 u26 26) u90 90),(R u72 Z331 72),(R u72 Z331 72)⟩,⟨(R u87 Z1618 87),(R Z7456 u30 30),(R u87 Z1618 87),(R u87 Z1618 87)⟩,Z2484,Z3654⟩,⟨⟨(R Z587 u16 16),(R Z6236 u16 16),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1879,(R Z7776 u30 30),Z1879,Z1879⟩,(R u113 Z2719 113),Z4092⟩,⟨⟨(R (R (R Z957 u20 20) u23 23) u27 27),(R Z6851 u30 30),(R (R (R Z957 u20 20) u23 23) u27 27),(R (R (R Z957 u20 20) u23 23) u27 27)⟩,(R u56 Z2061 56),(R u126 (R u109 Z3134 109) 126),(R Z4906 u78 78)⟩⟩,⟨⟨⟨(R u84 (R u72 Z173 72) 84),(R Z5167 u78 78),(R u84 (R u72 Z173 72) 84),(R u84 (R u72 Z173 72) 84)⟩,⟨(R u91 Z1445 91),(R Z7303 u16 16),(R u91 Z1445 91),(R u91 Z1445 91)⟩,(R u45 Z2309 45),Z3454⟩,⟨⟨(R u72 Z397 72),(R (R Z5627 u26 26) u90 90),(R u72 Z397 72),(R u72 Z397 72)⟩,⟨(R Z1676 u88 88),(R Z7598 u30 30),(R Z1676 u88 88),(R Z1676 u88 88)⟩,(R u113 Z2513 113),Z3719⟩,⟨⟨(R u109 Z660 109),Z6406,(R u109 Z660 109),(R u109 Z660 109)⟩,⟨Z1955,(R (R Z7796 u30 30) u64 64),Z1955,Z1955⟩,(R u87 Z2828 87),(R Z4170 u78 78)⟩,⟨⟨(R Z1064 u23 23),(R Z6919 u16 16),(R Z1064 u23 23),(R Z1064 u23 23)⟩,(R u45 (R u43 Z2115 43) 45),(R u126 Z3196 126),Z4957⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z5024,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1111,(R (R Z7008 u30 30) u64 64),Z1111,Z1111⟩,(R u43 Z2213 43),Z3246⟩,⟨⟨(R u65 Z231 65),Z5258,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1518,(R (R Z7340 u16 16) u88 88),Z1518,Z1518⟩,(R u45 Z2336 45),Z3521⟩,⟨⟨Z472,Z5762,Z472,Z472⟩,⟨Z1784,(R (R Z7655 u30 30) u88 88),Z1784,Z1784⟩,(R u113 Z2552 113),Z3847⟩,⟨⟨Z774,(R Z6584 u30 30),Z774,Z774⟩,Z1989,(R u113 Z2928 113),(R (R Z4435 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z5096 u78 78),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u87 Z1189 87),(R Z7169 u64 64),(R u87 Z1189 87),(R u87 Z1189 87)⟩,(R u107 Z2237 107),Z3322⟩,⟨⟨(R u72 Z285 72),(R (R Z5442 u26 26) u90 90),(R u72 Z285 72),(R u72 Z285 72)⟩,⟨(R u91 Z1605 91),(R Z7389 u16 16),(R u91 Z1605 91),(R u91 Z1605 91)⟩,Z2435,Z3616⟩,⟨⟨(R u107 Z545 107),(R Z5996 u30 30),(R u107 Z545 107),(R u107 Z545 107)⟩,⟨Z1856,(R Z7679 u88 88),Z1856,Z1856⟩,(R u60 (R u56 Z2645 56) 60),Z3885⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R Z6778 u16 16) u64 64),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,Z2044,(R u107 (R u91 Z3044 91) 107),Z4588⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z5148 u78 78),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u91 Z1293 91),(R Z7262 u30 30),(R u91 Z1293 91),(R u91 Z1293 91)⟩,(R u107 Z2269 107),Z3382⟩,⟨⟨(R u72 Z335 72),(R (R Z5607 u26 26) u90 90),(R u72 Z335 72),(R u72 Z335 72)⟩,⟨(R (R (R Z1649 u16 16) u30 30) u64 64),Z7464,(R (R (R Z1649 u16 16) u30 30) u64 64),(R (R (R Z1649 u16 16) u30 30) u64 64)⟩,(R u49 Z2495 49),Z3680⟩,⟨⟨Z612,(R Z6269 u16 16),Z612,Z612⟩,⟨Z1885,(R Z7782 u30 30),Z1885,Z1885⟩,Z2734,(R Z4124 u78 78)⟩,⟨⟨(R (R Z962 u23 23) u27 27),Z6857,(R (R Z962 u23 23) u27 27),(R (R Z962 u23 23) u27 27)⟩,Z2076,(R u109 Z3143 109),(R Z4912 u78 78)⟩⟩,⟨⟨⟨(R u84 (R u72 Z179 72) 84),(R Z5177 u78 78),(R u84 (R u72 Z179 72) 84),(R u84 (R u72 Z179 72) 84)⟩,⟨(R Z1489 u30 30),(R (R (R Z7311 u16 16) u30 30) u83 83),(R Z1489 u30 30),(R Z1489 u30 30)⟩,(R u109 Z2315 109),Z3462⟩,⟨⟨(R (R u72 Z403 72) u88 88),(R (R Z5638 u26 26) u90 90),(R (R u72 Z403 72) u88 88),(R (R u72 Z403 72) u88 88)⟩,⟨(R u113 (R u65 Z1723 65) 113),(R Z7602 u30 30),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,(R u113 Z2517 113),Z3756⟩,⟨⟨(R (R Z692 u16 16) u30 30),Z6422,(R (R Z692 u16 16) u30 30),(R (R Z692 u16 16) u30 30)⟩,⟨Z1964,(R Z7814 u64 64),Z1964,Z1964⟩,(R Z2834 u120 120),(R (R Z4204 u26 26) u90 90)⟩,⟨⟨(R u87 Z1071 87),(R Z6928 u16 16),(R u87 Z1071 87),(R u87 Z1071 87)⟩,(R u109 (R u107 Z2141 107) 109),(R u126 Z3200 126),(R (R Z4981 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z5058 u78 78),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1128,(R Z7026 u64 64),Z1128,Z1128⟩,(R u43 Z2222 43),Z3262⟩,⟨⟨(R u65 Z239 65),Z5269,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u126 Z1560 126),(R (R Z7361 u16 16) u64 64),(R u126 Z1560 126),(R u126 Z1560 126)⟩,(R u126 (R u109 Z2358 109) 126),Z3546⟩,⟨⟨Z500,Z5773,Z500,Z500⟩,⟨(R u107 Z1818 107),(R (R (R Z7659 u30 30) u64 64) u88 88),(R u107 Z1818 107),(R u107 Z1818 107)⟩,(R u113 Z2556 113),Z3860⟩,⟨⟨Z809,(R Z6590 u30 30),Z809,Z809⟩,Z1993,(R u60 Z2960 60),(R (R Z4449 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R (R Z5118 u26 26) u78 78) u90 90),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R (R u87 (R Z1196 u83 83) 87) u88 88),(R Z7182 u16 16),(R (R u87 (R Z1196 u83 83) 87) u88 88),(R (R u87 (R Z1196 u83 83) 87) u88 88)⟩,(R u107 Z2241 107),Z3337⟩,⟨⟨Z300,Z5473,Z300,Z300⟩,⟨(R u91 Z1610 91),(R Z7414 u30 30),(R u91 Z1610 91),(R u91 Z1610 91)⟩,(R (R Z2459 u16 16) u64 64),Z3620⟩,⟨⟨(R u107 (R u91 Z554 91) 107),(R Z6066 u30 30),(R u107 (R u91 Z554 91) 107),(R u107 (R u91 Z554 91) 107)⟩,⟨Z1862,(R (R Z7687 u64 64) u88 88),Z1862,Z1862⟩,(R u49 Z2688 49),Z4064⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z6809 u30 30),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,Z2049,(R (R u60 Z3074 60) u64 64),Z4620⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z5152 u78 78),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u91 (R Z1408 u83 83) 91),(R Z7282 u64 64),(R u91 (R Z1408 u83 83) 91),(R u91 (R Z1408 u83 83) 91)⟩,(R u107 Z2275 107),Z3403⟩,⟨⟨(R u72 Z381 72),(R (R Z5611 u26 26) u90 90),(R u72 Z381 72),(R u72 Z381 72)⟩,⟨Z1655,(R (R Z7533 u30 30) u83 83),Z1655,Z1655⟩,(R u49 Z2505 49),Z3688⟩,⟨⟨Z616,(R Z6314 u30 30),Z616,Z616⟩,⟨Z1890,(R Z7787 u30 30),Z1890,Z1890⟩,(R u126 Z2768 126),(R (R (R Z4140 u26 26) u78 78) u90 90)⟩,⟨⟨(R u84 Z1035 84),Z6870,(R u84 Z1035 84),(R u84 Z1035 84)⟩,(R u72 Z2082 72),(R u109 Z3151 109),(R Z4916 u78 78)⟩⟩,⟨⟨⟨(R u72 Z185 72),(R (R Z5209 u26 26) u90 90),(R u72 Z185 72),(R u72 Z185 72)⟩,⟨Z1494,(R (R Z7323 u16 16) u30 30),Z1494,Z1494⟩,(R u109 Z2321 109),Z3467⟩,⟨⟨(R u1 Z414 1),Z5711,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1755,Z7608,Z1755,Z1755⟩,(R u113 Z2521 113),Z3761⟩,⟨⟨(R Z696 u30 30),Z6442,(R Z696 u30 30),(R Z696 u30 30)⟩,⟨Z1973,(R Z7826 u64 64),Z1973,Z1973⟩,(R u56 Z2846 56),Z4232⟩,⟨⟨(R u87 Z1082 87),(R Z6970 u64 64),(R u87 Z1082 87),(R u87 Z1082 87)⟩,Z2176,(R u126 Z3205 126),(R (R Z4985 u26 26) u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z5005,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1098,Z6993,Z1098,Z1098⟩,Z2201,(R u126 Z3210 126)⟩,⟨⟨(R u1 Z200 1),(R (R Z5237 u26 26) u90 90),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1507,(R (R Z7333 u16 16) u88 88),Z1507,Z1507⟩,(R u109 Z2327 109),Z3496⟩,⟨⟨(R u65 Z449 65),Z5742,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1772,(R Z7631 u64 64),Z1772,Z1772⟩,(R u49 Z2529 49),Z3774⟩,⟨⟨(R Z747 u16 16),(R (R Z6490 u64 64) u88 88),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1982,Z7837,Z1982,Z1982⟩,(R u56 Z2856 56),(R (R Z4425 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z5065 u78 78),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1140,(R Z7036 u64 64),Z1140,Z1140⟩,(R u107 Z2227 107),(R u126 Z3306 126)⟩,⟨⟨(R Z268 u8 8),Z5302,(R Z268 u8 8),(R Z268 u8 8)⟩,⟨Z1582,(R (R (R Z7369 u16 16) u30 30) u64 64),Z1582,Z1582⟩,(R u45 (R u43 Z2393 43) 45),Z3557⟩,⟨⟨(R (R Z511 u78 78) u90 90),Z5802,(R (R Z511 u78 78) u90 90),(R (R Z511 u78 78) u90 90)⟩,⟨Z1833,(R (R Z7666 u64 64) u88 88),Z1833,Z1833⟩,(R u49 Z2579 49),Z3868⟩,⟨⟨(R u72 Z820 72),Z6725,(R u72 Z820 72),(R u72 Z820 72)⟩,Z2017,Z2999,(R (R Z4466 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R (R Z5126 u26 26) u78 78) u90 90),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R (R (R Z1222 u8 8) u20 20) u23 23),(R Z7218 u30 30),(R (R (R Z1222 u8 8) u20 20) u23 23),(R (R (R Z1222 u8 8) u20 20) u23 23)⟩,(R u43 Z2246 43),Z3357⟩,⟨⟨(R u72 Z328 72),Z5502,(R u72 Z328 72),(R u72 Z328 72)⟩,⟨(R u91 (R u87 Z1615 87) 91),(R (R Z7433 u64 64) u88 88),(R u91 (R u87 Z1615 87) 91),(R u91 (R u87 Z1615 87) 91)⟩,Z2481,Z3641⟩,⟨⟨Z567,(R Z6172 u16 16),Z567,Z567⟩,⟨Z1875,(R Z7771 u30 30),Z1875,Z1875⟩,(R u113 Z2713 113),Z4082⟩,⟨⟨(R u84 Z921 84),Z6842,(R u84 Z921 84),(R u84 Z921 84)⟩,(R u56 Z2055 56),(R u45 Z3117 45),Z4692⟩⟩,⟨⟨⟨(R (R Z166 u8 8) u20 20),(R Z5160 u78 78),(R (R Z166 u8 8) u20 20),(R (R Z166 u8 8) u20 20)⟩,⟨Z1413,(R Z7297 u16 16),Z1413,Z1413⟩,(R u45 Z2301 45),Z3439⟩,⟨⟨(R u72 Z390 72),(R (R Z5620 u26 26) u90 90),(R u72 Z390 72),(R u72 Z390 72)⟩,⟨Z1670,(R Z7570 u88 88),Z1670,Z1670⟩,(R u113 Z2510 113),Z3712⟩,⟨⟨(R u45 Z634 45),(R (R Z6366 u30 30) u83 83),(R u45 Z634 45),(R u45 Z634 45)⟩,⟨(R u109 Z1931 109),(R (R Z7793 u30 30) u64 64),(R u109 Z1931 109),(R u109 Z1931 109)⟩,(R Z2783 u120 120),(R Z4162 u78 78)⟩,⟨⟨Z1042,(R Z6901 u16 16),Z1042,Z1042⟩,(R u72 Z2093 72),(R u126 Z3191 126),Z4927⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z5015,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1105,(R Z7005 u30 30),Z1105,Z1105⟩,Z2205,(R Z3235 u64 64)⟩,⟨⟨(R u65 Z225 65),(R (R Z5241 u26 26) u90 90),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1514,(R (R Z7337 u16 16) u88 88),Z1514,Z1514⟩,(R u45 Z2331 45),Z3505⟩,⟨⟨Z463,Z5756,Z463,Z463⟩,⟨Z1780,(R (R Z7652 u30 30) u88 88),Z1780,Z1780⟩,(R u113 Z2549 113),Z3829⟩,⟨⟨Z758,(R Z6578 u30 30),Z758,Z758⟩,Z1986,(R (R u56 Z2865 56) u64 64),(R (R Z4430 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R (R Z5089 u26 26) u78 78) u90 90),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z1145 u88 88),(R Z7141 u30 30),(R Z1145 u88 88),(R Z1145 u88 88)⟩,(R u107 Z2232 107),Z3319⟩,⟨⟨(R Z273 u8 8),(R (R Z5434 u26 26) u90 90),(R Z273 u8 8),(R Z273 u8 8)⟩,⟨Z1601,(R Z7378 u16 16),Z1601,Z1601⟩,(R u109 (R u107 Z2419 107) 109),Z3613⟩,⟨⟨(R u43 Z525 43),Z5856,(R u43 Z525 43),(R u43 Z525 43)⟩,⟨Z1849,(R Z7675 u88 88),Z1849,Z1849⟩,(R u113 Z2604 113),Z3882⟩,⟨⟨(R Z826 u78 78),(R (R Z6767 u16 16) u88 88),(R Z826 u78 78),(R Z826 u78 78)⟩,Z2032,(R u107 Z3037 107),Z4568⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z5142 u78 78),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R (R Z1278 u26 26) u27 27),(R Z7259 u30 30),(R (R Z1278 u26 26) u27 27),(R (R Z1278 u26 26) u27 27)⟩,(R u60 (R u43 Z2250 43) 60),Z3375⟩,⟨⟨(R u87 (R u72 Z332 72) 87),(R (R Z5601 u26 26) u90 90),(R u87 (R u72 Z332 72) 87),(R u87 (R u72 Z332 72) 87)⟩,⟨Z1625,(R Z7457 u30 30),Z1625,Z1625⟩,Z2485,Z3656⟩,⟨⟨(R Z588 u16 16),(R Z6242 u16 16),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨Z1880,(R Z7777 u30 30),Z1880,Z1880⟩,(R u113 Z2720 113),Z4098⟩,⟨⟨(R (R (R Z958 u20 20) u23 23) u27 27),(R Z6852 u30 30),(R (R (R Z958 u20 20) u23 23) u27 27),(R (R (R Z958 u20 20) u23 23) u27 27)⟩,(R u56 Z2063 56),(R u126 (R u109 Z3137 109) 126),(R (R (R Z4908 u26 26) u78 78) u90 90)⟩⟩,⟨⟨⟨(R u72 Z174 72),(R Z5171 u78 78),(R u72 Z174 72),(R u72 Z174 72)⟩,⟨(R u91 (R u84 Z1447 84) 91),(R Z7305 u16 16),(R u91 (R u84 Z1447 84) 91),(R u91 (R u84 Z1447 84) 91)⟩,(R u45 Z2311 45),Z3455⟩,⟨⟨(R (R u72 Z400 72) u88 88),(R (R Z5631 u26 26) u90 90),(R (R u72 Z400 72) u88 88),(R (R u72 Z400 72) u88 88)⟩,⟨(R u49 (R u1 Z1688 1) 49),(R Z7599 u30 30),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,(R u113 Z2514 113),Z3722⟩,⟨⟨(R u109 Z663 109),Z6410,(R u109 Z663 109),(R u109 Z663 109)⟩,⟨Z1956,Z7803,Z1956,Z1956⟩,(R u87 Z2831 87),(R Z4172 u78 78)⟩,⟨⟨(R Z1065 u23 23),(R (R Z6920 u16 16) u88 88),(R Z1065 u23 23),(R Z1065 u23 23)⟩,(R u109 (R u107 Z2129 107) 109),(R u126 Z3197 126),Z4960⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z5029,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1114,Z7014,Z1114,Z1114⟩,(R u43 Z2214 43),Z3258⟩,⟨⟨(R u65 Z232 65),Z5262,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1547,(R (R Z7341 u16 16) u88 88),Z1547,Z1547⟩,(R u45 Z2338 45),Z3524⟩,⟨⟨Z477,Z5763,Z477,Z477⟩,⟨(R u43 Z1789 43),(R (R Z7656 u30 30) u88 88),(R u43 Z1789 43),(R u43 Z1789 43)⟩,(R u113 Z2553 113),Z3854⟩,⟨⟨Z775,(R Z6585 u30 30),Z775,Z775⟩,Z1990,Z2942,(R (R Z4436 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z5097 u78 78),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u87 Z1190 87),(R Z7173 u16 16),(R u87 Z1190 87),(R u87 Z1190 87)⟩,(R u107 Z2238 107),Z3325⟩,⟨⟨(R u72 Z286 72),Z5455,(R u72 Z286 72),(R u72 Z286 72)⟩,⟨(R u87 Z1606 87),(R (R Z7391 u16 16) u64 64),(R u87 Z1606 87),(R u87 Z1606 87)⟩,(R Z2456 u64 64),Z3617⟩,⟨⟨(R u107 Z547 107),Z6006,(R u107 Z547 107),(R u107 Z547 107)⟩,⟨Z1858,(R (R Z7681 u64 64) u88 88),Z1858,Z1858⟩,(R u84 Z2664 84),Z3886⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z6784 u30 30),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,Z2046,(R u107 (R u91 Z3045 91) 107),Z4592⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z5149 u78 78),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u91 Z1296 91),(R (R Z7264 u30 30) u64 64),(R u91 Z1296 91),(R u91 Z1296 91)⟩,(R u107 Z2270 107),Z3385⟩,⟨⟨(R u87 (R u72 Z336 72) 87),(R (R Z5608 u26 26) u90 90),(R u87 (R u72 Z336 72) 87),(R u87 (R u72 Z336 72) 87)⟩,⟨(R (R Z1650 u16 16) u64 64),(R Z7467 u64 64),(R (R Z1650 u16 16) u64 64),(R (R Z1650 u16 16) u64 64)⟩,(R u49 Z2496 49),Z3683⟩,⟨⟨Z613,(R Z6278 u16 16),Z613,Z613⟩,⟨Z1886,(R Z7783 u30 30),Z1886,Z1886⟩,(R u56 Z2747 56),(R (R (R Z4137 u26 26) u78 78) u90 90)⟩,⟨⟨(R u84 Z1029 84),Z6863,(R u84 Z1029 84),(R u84 Z1029 84)⟩,Z2077,(R u109 Z3145 109),(R Z4913 u78 78)⟩⟩,⟨⟨⟨(R u72 Z180 72),(R Z5178 u78 78),(R u72 Z180 72),(R u72 Z180 72)⟩,⟨(R Z1490 u30 30),(R (R (R Z7319 u16 16) u64 64) u83 83),(R Z1490 u30 30),(R Z1490 u30 30)⟩,(R u109 Z2316 109),Z3463⟩,⟨⟨(R (R u72 Z404 72) u88 88),(R (R Z5642 u26 26) u90 90),(R (R u72 Z404 72) u88 88),(R (R u72 Z404 72) u88 88)⟩,⟨Z1731,(R Z7603 u30 30),Z1731,Z1731⟩,(R u113 Z2518 113),Z3758⟩,⟨⟨(R Z693 u16 16),Z6430,(R Z693 u16 16),(R Z693 u16 16)⟩,⟨Z1967,(R Z7816 u64 64),Z1967,Z1967⟩,(R u56 Z2841 56),Z4216⟩,⟨⟨(R u87 Z1072 87),(R Z6937 u30 30),(R u87 Z1072 87),(R u87 Z1072 87)⟩,Z2155,(R u126 Z3201 126),(R (R Z4982 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R (R Z5060 u26 26) u78 78) u90 90),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1129,Z7027,Z1129,Z1129⟩,(R u43 Z2223 43),Z3263⟩,⟨⟨Z244,Z5270,Z244,Z244⟩,⟨(R (R Z1566 u78 78) u90 90),(R (R Z7363 u16 16) u30 30),(R (R Z1566 u78 78) u90 90),(R (R Z1566 u78 78) u90 90)⟩,(R u109 Z2360 109),Z3547⟩,⟨⟨(R (R Z506 u78 78) u90 90),Z5774,(R (R Z506 u78 78) u90 90),(R (R Z506 u78 78) u90 90)⟩,⟨(R u107 Z1819 107),(R Z7661 u88 88),(R u107 Z1819 107),(R u107 Z1819 107)⟩,(R u113 Z2557 113),Z3861⟩,⟨⟨Z810,(R Z6592 u30 30),Z810,Z810⟩,Z1994,(R (R Z2971 u26 26) u62 62),(R (R Z4450 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R (R Z5119 u26 26) u78 78) u90 90),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R (R u87 (R Z1197 u83 83) 87) u88 88),(R Z7184 u16 16),(R (R u87 (R Z1197 u83 83) 87) u88 88),(R (R u87 (R Z1197 u83 83) 87) u88 88)⟩,Z2242,Z3339⟩,⟨⟨Z315,Z5475,Z315,Z315⟩,⟨(R u91 Z1611 91),Z7415,(R u91 Z1611 91),(R u91 Z1611 91)⟩,(R (R Z2460 u16 16) u64 64),Z3632⟩,⟨⟨(R u107 Z556 107),(R Z6068 u30 30),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1863,(R (R Z7704 u30 30) u64 64),Z1863,Z1863⟩,(R u49 Z2694 49),(R (R Z4069 u26 26) u90 90)⟩,⟨⟨(R (R Z904 u20 20) u26 26),Z6812,(R (R Z904 u20 20) u26 26),(R (R Z904 u20 20) u26 26)⟩,Z2050,(R (R u60 Z3075 60) u64 64),Z4632⟩⟩,⟨⟨⟨(R Z139 u83 83),(R Z5156 u78 78),(R Z139 u83 83),(R Z139 u83 83)⟩,⟨(R u91 Z1409 91),(R Z7286 u64 64),(R u91 Z1409 91),(R u91 Z1409 91)⟩,(R u107 Z2277 107),Z3412⟩,⟨⟨(R u72 Z383 72),(R (R Z5612 u26 26) u90 90),(R u72 Z383 72),(R u72 Z383 72)⟩,⟨Z1661,(R (R Z7535 u30 30) u83 83),Z1661,Z1661⟩,(R u113 Z2506 113),Z3696⟩,⟨⟨Z617,(R Z6316 u30 30),Z617,Z617⟩,⟨(R u45 Z1892 45),(R Z7788 u30 30),(R u45 Z1892 45),(R u45 Z1892 45)⟩,(R u126 Z2769 126),(R Z4148 u78 78)⟩,⟨⟨(R (R u84 (R Z1036 u83 83) 84) u88 88),Z6871,(R (R u84 (R Z1036 u83 83) 84) u88 88),(R (R u84 (R Z1036 u83 83) 84) u88 88)⟩,(R u72 Z2084 72),(R u126 Z3185 126),(R Z4920 u78 78)⟩⟩,⟨⟨⟨(R u84 (R u72 Z186 72) 84),Z5211,(R u84 (R u72 Z186 72) 84),(R u84 (R u72 Z186 72) 84)⟩,⟨Z1497,(R Z7327 u16 16),Z1497,Z1497⟩,(R u109 Z2322 109),Z3488⟩,⟨⟨Z429,Z5712,Z429,Z429⟩,⟨Z1756,(R Z7611 u64 64),Z1756,Z1756⟩,(R u49 Z2524 49),Z3762⟩,⟨⟨(R (R Z697 u16 16) u30 30),(R Z6446 u64 64),(R (R Z697 u16 16) u30 30),(R (R Z697 u16 16) u30 30)⟩,⟨Z1975,(R Z7829 u64 64),Z1975,Z1975⟩,(R u56 Z2847 56),Z4252⟩,⟨⟨(R u87 Z1083 87),(R (R Z6973 u30 30) u88 88),(R u87 Z1083 87),(R u87 Z1083 87)⟩,Z2177,(R u126 Z3206 126),(R (R Z4986 u26 26) u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z5012,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1099,(R Z7002 u30 30),Z1099,Z1099⟩,Z2202,Z3211⟩,⟨⟨(R u1 Z206 1),(R (R Z5238 u26 26) u90 90),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1509,(R (R (R Z7334 u16 16) u30 30) u88 88),Z1509,Z1509⟩,(R u109 Z2328 109),Z3498⟩,⟨⟨Z455,Z5753,Z455,Z455⟩,⟨Z1774,(R Z7637 u88 88),Z1774,Z1774⟩,(R u49 Z2530 49),Z3817⟩,⟨⟨(R Z748 u16 16),(R (R Z6492 u64 64) u88 88),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1983,(R Z7841 u64 64),Z1983,Z1983⟩,(R u56 Z2859 56),(R (R Z4426 u26 26) u90 90)⟩⟩,⟨⟨⟨Z35,(R Z5066 u78 78),Z35,Z35⟩,⟨(R Z1142 u88 88),(R (R Z7056 u16 16) u88 88),(R Z1142 u88 88),(R Z1142 u88 88)⟩,(R u107 Z2228 107),(R (R Z3315 u120 120) u124 124)⟩,⟨⟨(R Z269 u8 8),Z5306,(R Z269 u8 8),(R Z269 u8 8)⟩,⟨Z1588,(R Z7373 u16 16),Z1588,Z1588⟩,(R u45 (R u43 Z2394 43) 45),Z3589⟩,⟨⟨Z512,Z5806,Z512,Z512⟩,⟨Z1837,(R (R Z7672 u64 64) u88 88),Z1837,Z1837⟩,(R u49 Z2588 49),Z3875⟩,⟨⟨(R u72 Z821 72),Z6742,(R u72 Z821 72),(R u72 Z821 72)⟩,Z2018,(R u60 (R u43 Z3002 43) 60),(R (R Z4467 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z5138 u78 78),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1254,(R (R Z7229 u30 30) u88 88),Z1254,Z1254⟩,(R u43 Z2247 43),Z3359⟩,⟨⟨(R u87 (R u72 Z329 72) 87),(R (R Z5598 u26 26) u90 90),(R u87 (R u72 Z329 72) 87),(R u87 (R u72 Z329 72) 87)⟩,⟨(R u91 (R u87 Z1616 87) 91),(R Z7454 u30 30),(R u91 (R u87 Z1616 87) 91),(R u91 (R u87 Z1616 87) 91)⟩,Z2482,Z3652⟩,⟨⟨Z573,Z6182,Z573,Z573⟩,⟨Z1876,(R Z7772 u30 30),Z1876,Z1876⟩,(R u113 Z2714 113),Z4084⟩,⟨⟨(R u84 Z922 84),(R Z6849 u30 30),(R u84 Z922 84),(R u84 Z922 84)⟩,(R u56 Z2057 56),(R u45 Z3119 45),Z4708⟩⟩,⟨⟨⟨(R (R Z167 u8 8) u20 20),(R Z5164 u78 78),(R (R Z167 u8 8) u20 20),(R (R Z167 u8 8) u20 20)⟩,⟨(R u60 Z1432 60),(R (R Z7298 u16 16) u30 30),(R u60 Z1432 60),(R u60 Z1432 60)⟩,(R u45 Z2306 45),Z3451⟩,⟨⟨(R u72 Z392 72),(R (R Z5624 u26 26) u90 90),(R u72 Z392 72),(R u72 Z392 72)⟩,⟨(R Z1672 u88 88),(R (R Z7577 u64 64) u88 88),(R Z1672 u88 88),(R Z1672 u88 88)⟩,(R u113 Z2511 113),Z3715⟩,⟨⟨(R u109 Z657 109),(R (R Z6400 u64 64) u83 83),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1939,(R Z7794 u30 30),Z1939,Z1939⟩,Z2787,(R Z4166 u78 78)⟩,⟨⟨Z1062,(R Z6908 u30 30),Z1062,Z1062⟩,(R Z2096 u120 120),(R u126 Z3193 126),Z4931⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z5016,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1107,(R Z7006 u30 30),Z1107,Z1107⟩,Z2206,(R Z3236 u64 64)⟩,⟨⟨(R u65 Z226 65),(R (R Z5242 u26 26) u90 90),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1515,(R (R Z7338 u16 16) u88 88),Z1515,Z1515⟩,(R u45 Z2333 45),Z3517⟩,⟨⟨Z466,Z5760,Z466,Z466⟩,⟨Z1781,(R (R Z7653 u30 30) u88 88),Z1781,Z1781⟩,(R u113 Z2550 113),Z3830⟩,⟨⟨Z772,(R Z6580 u30 30),Z772,Z772⟩,Z1987,(R (R u56 Z2866 56) u64 64),(R (R Z4432 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z5091 u78 78),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z1147 u88 88),(R (R Z7144 u30 30) u64 64),(R Z1147 u88 88),(R Z1147 u88 88)⟩,(R u107 Z2233 107),Z3320⟩,⟨⟨(R u72 Z276 72),(R (R Z5437 u26 26) u90 90),(R u72 Z276 72),(R u72 Z276 72)⟩,⟨(R u91 (R u87 Z1603 87) 91),(R Z7383 u16 16),(R u91 (R u87 Z1603 87) 91),(R u91 (R u87 Z1603 87) 91)⟩,(R u109 (R u107 Z2420 107) 109),Z3614⟩,⟨⟨(R u43 Z530 43),Z5978,(R u43 Z530 43),(R u43 Z530 43)⟩,⟨Z1850,(R (R Z7677 u64 64) u88 88),Z1850,Z1850⟩,(R u113 Z2613 113),Z3883⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z6770 u16 16) u30 30),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,Z2038,(R u107 (R u91 Z3041 91) 107),Z4570⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z5143 u78 78),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z1279 u26 26),(R Z7260 u30 30),(R Z1279 u26 26),(R Z1279 u26 26)⟩,(R u43 Z2251 43),Z3378⟩,⟨⟨(R u72 Z333 72),(R (R Z5602 u26 26) u90 90),(R u72 Z333 72),(R u72 Z333 72)⟩,⟨Z1630,(R Z7459 u30 30),Z1630,Z1630⟩,(R u49 Z2490 49),Z3672⟩,⟨⟨(R Z590 u16 16),(R (R Z6248 u16 16) u88 88),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨Z1882,(R Z7778 u30 30),Z1882,Z1882⟩,(R u113 Z2725 113),Z4100⟩,⟨⟨(R (R Z959 u20 20) u23 23),(R Z6853 u30 30),(R (R Z959 u20 20) u23 23),(R (R Z959 u20 20) u23 23)⟩,(R u56 Z2066 56),(R u126 (R u109 Z3139 109) 126),(R Z4910 u78 78)⟩⟩,⟨⟨⟨(R u84 Z177 84),(R Z5172 u78 78),(R u84 Z177 84),(R u84 Z177 84)⟩,⟨Z1466,(R (R Z7306 u16 16) u64 64),Z1466,Z1466⟩,(R u45 Z2312 45),Z3458⟩,⟨⟨(R u72 Z401 72),(R (R Z5632 u26 26) u90 90),(R u72 Z401 72),(R u72 Z401 72)⟩,⟨(R u113 (R u65 Z1714 65) 113),(R Z7600 u30 30),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,(R u113 Z2515 113),Z3733⟩,⟨⟨(R u109 Z664 109),(R Z6414 u30 30),(R u109 Z664 109),(R u109 Z664 109)⟩,⟨Z1959,Z7808,Z1959,Z1959⟩,(R u87 Z2832 87),(R Z4188 u78 78)⟩,⟨⟨(R Z1068 u23 23),(R (R Z6923 u16 16) u30 30),(R Z1068 u23 23),(R Z1068 u23 23)⟩,(R u109 (R u107 Z2139 107) 109),(R u126 Z3198 126),Z4961⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z5042,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1126,(R Z7015 u64 64),Z1126,Z1126⟩,(R u43 Z2216 43),Z3260⟩,⟨⟨(R u65 Z233 65),Z5263,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u126 Z1549 126),(R (R (R Z7342 u16 16) u64 64) u88 88),(R u126 Z1549 126),(R u126 Z1549 126)⟩,(R u109 Z2356 109),Z3525⟩,⟨⟨(R Z484 u26 26),Z5768,(R Z484 u26 26),(R Z484 u26 26)⟩,⟨(R u43 Z1801 43),(R (R Z7657 u30 30) u88 88),(R u43 Z1801 43),(R u43 Z1801 43)⟩,(R u113 Z2554 113),Z3858⟩,⟨⟨Z776,(R Z6586 u30 30),Z776,Z776⟩,Z1991,Z2946,(R (R Z4444 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R (R Z5116 u26 26) u78 78) u90 90),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u87 Z1194 87),(R (R Z7176 u16 16) u88 88),(R u87 Z1194 87),(R u87 Z1194 87)⟩,(R u107 Z2239 107),Z3327⟩,⟨⟨(R u72 Z289 72),Z5458,(R u72 Z289 72),(R u72 Z289 72)⟩,⟨Z1608,(R Z7392 u16 16),Z1608,Z1608⟩,(R Z2457 u16 16),Z3618⟩,⟨⟨(R u107 (R u91 Z548 91) 107),Z6008,(R u107 (R u91 Z548 91) 107),(R u107 (R u91 Z548 91) 107)⟩,⟨Z1859,(R Z7682 u88 88),Z1859,Z1859⟩,(R u84 Z2670 84),(R Z4050 u78 78)⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z6787,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,Z2047,(R u60 Z3067 60),Z4600⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z5150 u78 78),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R Z1305 u90 90),Z7272,(R Z1305 u90 90),(R Z1305 u90 90)⟩,(R u107 Z2272 107),Z3388⟩,⟨⟨(R u87 Z346 87),(R (R Z5609 u26 26) u90 90),(R u87 Z346 87),(R u87 Z346 87)⟩,⟨(R (R (R Z1651 u16 16) u30 30) u64 64),(R Z7485 u64 64),(R (R (R Z1651 u16 16) u30 30) u64 64),(R (R (R Z1651 u16 16) u30 30) u64 64)⟩,(R u49 Z2497 49),Z3684⟩,⟨⟨Z614,(R Z6280 u16 16),Z614,Z614⟩,⟨Z1887,(R Z7784 u30 30),Z1887,Z1887⟩,(R u56 Z2750 56),(R (R (R Z4138 u26 26) u78 78) u90 90)⟩,⟨⟨(R u84 Z1030 84),(R Z6868 u64 64),(R u84 Z1030 84),(R u84 Z1030 84)⟩,(R u72 Z2079 72),(R u109 Z3147 109),(R Z4914 u78 78)⟩⟩,⟨⟨⟨(R u84 Z183 84),(R Z5182 u78 78),(R u84 Z183 84),(R u84 Z183 84)⟩,⟨(R Z1491 u30 30),(R (R Z7320 u16 16) u88 88),(R Z1491 u30 30),(R Z1491 u30 30)⟩,(R u109 Z2317 109),Z3464⟩,⟨⟨(R (R u72 Z405 72) u88 88),(R (R Z5646 u26 26) u90 90),(R (R u72 Z405 72) u88 88),(R (R u72 Z405 72) u88 88)⟩,⟨Z1742,(R (R Z7604 u30 30) u64 64),Z1742,Z1742⟩,(R u113 Z2519 113),Z3759⟩,⟨⟨(R (R Z694 u16 16) u30 30),Z6434,(R (R Z694 u16 16) u30 30),(R (R Z694 u16 16) u30 30)⟩,⟨Z1968,Z7818,Z1968,Z1968⟩,(R u56 Z2843 56),Z4220⟩,⟨⟨Z1076,(R Z6945 u64 64),Z1076,Z1076⟩,Z2173,(R u126 Z3202 126),(R (R Z4983 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z5062 u78 78),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1131,(R Z7030 u64 64),Z1131,Z1131⟩,(R u43 Z2224 43),(R u126 Z3293 126)⟩,⟨⟨Z247,Z5271,Z247,Z247⟩,⟨Z1572,(R (R Z7365 u16 16) u30 30),Z1572,Z1572⟩,(R u126 (R u109 Z2361 109) 126),Z3550⟩,⟨⟨(R Z507 u78 78),Z5778,(R Z507 u78 78),(R Z507 u78 78)⟩,⟨(R u107 Z1827 107),(R Z7662 u88 88),(R u107 Z1827 107),(R u107 Z1827 107)⟩,(R u113 Z2558 113),Z3863⟩,⟨⟨(R u72 Z811 72),(R (R Z6598 u30 30) u64 64),(R u72 Z811 72),(R u72 Z811 72)⟩,Z1995,(R u126 Z2978 126),(R (R Z4451 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R (R Z5120 u26 26) u78 78) u90 90),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R (R u87 Z1198 87) u88 88),(R Z7185 u16 16),(R (R u87 Z1198 87) u88 88),(R (R u87 Z1198 87) u88 88)⟩,(R u43 Z2243 43),Z3351⟩,⟨⟨Z318,Z5480,Z318,Z318⟩,⟨(R u87 Z1612 87),(R Z7422 u64 64),(R u87 Z1612 87),(R u87 Z1612 87)⟩,Z2475,Z3633⟩,⟨⟨(R u107 (R u91 Z557 91) 107),(R Z6100 u64 64),(R u107 (R u91 Z557 91) 107),(R u107 (R u91 Z557 91) 107)⟩,⟨Z1866,(R Z7737 u30 30),Z1866,Z1866⟩,(R u49 Z2700 49),(R (R Z4070 u26 26) u90 90)⟩,⟨⟨(R (R Z905 u20 20) u26 26),(R (R Z6820 u30 30) u88 88),(R (R Z905 u20 20) u26 26),(R (R Z905 u20 20) u26 26)⟩,Z2051,(R (R u60 Z3077 60) u64 64),Z4648⟩⟩,⟨⟨⟨Z141,(R Z5157 u78 78),Z141,Z141⟩,⟨(R u91 (R Z1410 u83 83) 91),(R Z7291 u64 64),(R u91 (R Z1410 u83 83) 91),(R u91 (R Z1410 u83 83) 91)⟩,(R Z2294 u124 124),Z3432⟩,⟨⟨(R u72 Z384 72),(R (R Z5616 u26 26) u90 90),(R u72 Z384 72),(R u72 Z384 72)⟩,⟨Z1663,(R (R (R Z7538 u30 30) u64 64) u83 83),Z1663,Z1663⟩,(R u113 Z2507 113),Z3707⟩,⟨⟨Z618,(R Z6346 u64 64),Z618,Z618⟩,⟨(R u109 Z1918 109),(R (R Z7790 u30 30) u64 64),(R u109 Z1918 109),(R u109 Z1918 109)⟩,(R u126 Z2777 126),(R Z4152 u78 78)⟩,⟨⟨(R (R u84 (R Z1037 u83 83) 84) u88 88),Z6872,(R (R u84 (R Z1037 u83 83) 84) u88 88),(R (R u84 (R Z1037 u83 83) 84) u88 88)⟩,Z2086,(R u126 Z3186 126),Z4922⟩⟩,⟨⟨⟨(R u84 Z187 84),Z5213,(R u84 Z187 84),(R u84 Z187 84)⟩,⟨Z1500,(R Z7328 u16 16),Z1500,Z1500⟩,(R u109 Z2324 109),Z3489⟩,⟨⟨(R u65 Z434 65),Z5719,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1768,(R Z7622 u64 64),Z1768,Z1768⟩,(R u49 Z2525 49),Z3763⟩,⟨⟨Z724,(R Z6448 u64 64),Z724,Z724⟩,⟨Z1976,Z7833,Z1976,Z1976⟩,(R u56 Z2850 56),(R (R Z4319 u26 26) u90 90)⟩,⟨⟨Z1093,(R Z6978 u88 88),Z1093,Z1093⟩,Z2178,(R u126 Z3207 126),(R (R Z4990 u26 26) u90 90)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p22945 ok22945)
