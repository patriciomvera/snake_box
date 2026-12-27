import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1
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
private def s18221 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 9298023791147809767454) (lf 57349) (lf 57349)) (node (lf 3288686607) (lf 6493992585651732906004) (lf 3288686607) (lf 3288686607)) (lf 1663131) (lf 3408159)) (node (node (lf 13624254603) (lf 9298023803242437673012) (lf 13624254603) (lf 13624254603)) (node (lf 4362543157) (lf 11946688562) (lf 4362543157) (lf 4362543157)) (lf 16577781927) (lf 3424633)) (node (node (lf 1237127) (lf 9150666041026793046100) (lf 1237127) (lf 1237127)) (node (lf 15503843527) (lf 129753378816036) (lf 15503843527) (lf 15503843527)) (lf 8523751535) (lf 864790095440904244)) (node (node (lf 31338833174565) (lf 6493920523659648335884) (lf 31338833174565) (lf 31338833174565)) (node (lf 132506252353743) (lf 104466222546992) (lf 132506252353743) (lf 132506252353743)) (lf 991351) (lf 900814488306286620))) (node (node (node (lf 1089541) (lf 9150359772062875484200) (lf 1089541) (lf 1089541)) (node (lf 7583703081) (lf 96766955749396) (lf 7583703081) (lf 7583703081)) (lf 1826975) (lf 3359035)) (node (node (lf 1171471) (lf 9371846814931498893376) (lf 1171471) (lf 1171471)) (node (lf 139101174472877) (lf 1071984265401319528) (lf 139101174472877) (lf 139101174472877)) (lf 132506789388457) (lf 107212987154460)) (node (node (lf 10671579275) (lf 950349691261059092) (lf 10671579275) (lf 10671579275)) (node (lf 8560262138234951729288) (lf 1098981674312433702) (lf 8560262138234951729288) (lf 8560262138234951729288)) (lf 62129856946225) (lf 1135017070347386952)) (node (node (lf 57727649128457) (lf 846766899294666764) (lf 57727649128457) (lf 57727649128457)) (node (lf 64327135043605) (lf 12617924658) (lf 64327135043605) (lf 64327135043605)) (lf 136905775554793) (lf 1116991671687872540))) (node (node (node (lf 13221601413) (lf 7379508371979579588652) (lf 13221601413) (lf 13221601413)) (node (lf 98968060313746) (lf 747687708834709540) (lf 98968060313746) (lf 98968060313746)) (lf 1892515) (lf 3375433)) (node (node (lf 14027202703) (lf 9371954901322555981888) (lf 14027202703) (lf 14027202703)) (node (lf 21475369008) (lf 8707628904894762926116) (lf 21475369008) (lf 21475369008)) (lf 16040960235) (lf 131952334995484)) (node (node (lf 123708011454623) (lf 950373882396278832) (lf 123708011454623) (lf 123708011454623)) (node (lf 936861435992506508) (lf 846774597889441834) (lf 936861435992506508) (lf 936861435992506508)) (lf 16443662515) (lf 1117015865977405536)) (node (node (lf 1400875) (lf 8707655913298387664908) (lf 1400875) (lf 1400875)) (node (lf 2023641) (lf 130854635929710) (lf 2023641) (lf 2023641)) (lf 139104664527037) (lf 1008918473160097820))) (node (node (node (lf 1122439) (lf 8265069181109560524844) (lf 1122439) (lf 1122439)) (node (lf 103915996995749) (lf 11141382182) (lf 103915996995749) (lf 103915996995749)) (lf 15906709733) (lf 3309929)) (node (node (lf 10403094675) (lf 8265069198701746569292) (lf 10403094675) (lf 10403094675)) (node (lf 97926681079912863791333380) (lf 104464610951204) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 139104396091627) (lf 954855490918711336)) (node (node (lf 125905692598437) (lf 10738532360) (lf 125905692598437) (lf 125905692598437)) (node (lf 8781650092016033906830) (lf 127554758180906) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 139104933028053) (lf 954849988058529820)) (node (node (lf 59926672416805) (lf 91268994875406) (lf 59926672416805) (lf 59926672416805)) (node (lf 8120901705) (lf 134156257230956) (lf 8120901705) (lf 8120901705)) (lf 3162371) (lf 1144046255204073500)))) (node (node (node (node (lf 1204357) (lf 9150512888952648220702) (lf 1204357) (lf 1204357)) (node (lf 7449485327) (lf 8707601874500905631764) (lf 7449485327) (lf 7449485327)) (lf 794701) (lf 3227941)) (node (node (lf 11476885643) (lf 9298077846437966217268) (lf 11476885643) (lf 11476885643)) (node (lf 8120705081) (lf 129753110380600) (lf 8120705081) (lf 8120705081)) (lf 66528037642281) (lf 3539321)) (node (node (lf 10134659209) (lf 9150666047623862812768) (lf 10134659209) (lf 10134659209)) (node (lf 44535120453641) (lf 93469628776486) (lf 44535120453641) (lf 44535120453641)) (lf 140203907735783) (lf 1144013272338382900)) (node (node (lf 26940786663433) (lf 747685508469276684) (lf 26940786663433) (lf 26940786663433)) (node (lf 15101206733) (lf 127555160834096) (lf 15101206733) (lf 15101206733)) (lf 16712130791) (lf 1008900880973791260))) (node (node (node (lf 4630585349) (lf 8264952085320225423400) (lf 4630585349) (lf 4630585349)) (node (lf 62126769446957) (lf 9002812830075578630164) (lf 62126769446957) (lf 62126769446957)) (lf 123709958062240) (lf 3522875)) (node (node (lf 10671480967) (lf 8855355995265201438784) (lf 10671480967) (lf 10671480967)) (node (lf 138551351550124) (lf 15973220462) (lf 138551351550124) (lf 138551351550124)) (lf 136905372803241) (lf 107213926793244)) (node (node (lf 157232243326990) (lf 950357388916310052) (lf 157232243326990) (lf 157232243326990)) (node (lf 15772262603) (lf 8707800042780114944038) (lf 15772262603) (lf 15772262603)) (lf 132507192107241) (lf 1144026468625399884)) (node (node (lf 128104447402149) (lf 7674593209172499939340) (lf 128104447402149) (lf 128104447402149)) (node (lf 972894631594852500) (lf 134152364916786) (lf 972894631594852500) (lf 972894631594852500)) (lf 1121531563521933528) (lf 918839882200645660))) (node (node (node (lf 7231862348606289805445) (lf 8855247897879028072492) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 1482805) (lf 90170691354660) (lf 1482805) (lf 1482805)) (lf 1990851) (lf 3440975)) (node (node (lf 11879587981) (lf 9372062987713613070400) (lf 11879587981) (lf 11879587981)) (node (lf 106115691421857) (lf 792723698129174564) (lf 106115691421857) (lf 106115691421857)) (lf 16040943819) (lf 138549404860444)) (node (node (lf 303139) (lf 14161428530) (lf 303139) (lf 303139)) (node (lf 61028331806735) (lf 103365501976618) (lf 61028331806735) (lf 61028331806735)) (lf 2007157) (lf 1144037463741677664)) (node (node (lf 128654404575394) (lf 1062926485121597452) (lf 128654404575394) (lf 128654404575394)) (node (lf 1728663) (lf 15973449838) (lf 1728663) (lf 1728663)) (lf 139104597409980) (lf 1135020364117164060))) (node (node (node (lf 1122437) (lf 9298113870836938735660) (lf 1122437) (lf 1122437)) (node (lf 134702322573461) (lf 103365502828586) (lf 134702322573461) (lf 134702322573461)) (lf 16443613413) (lf 3309933)) (node (node (lf 10182981059645083369476) (lf 8855446073854818779212) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 112713432342661) (lf 1098968476816965668) (lf 112713432342661) (lf 112713432342661)) (lf 139104396091597) (lf 878300894926897196)) (node (node (lf 8412526037914533249156) (lf 8560027915313891016712) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 62127843434573) (lf 134151828045866) (lf 62127843434573) (lf 62127843434573)) (lf 136905641074869) (lf 1134993975837704220)) (node (node (lf 103915460059301) (lf 1044913185855307790) (lf 103915460059301) (lf 103915460059301)) (lf 1777877) (lf 3178761) (lf 8264898036627138740254)))) (node (node (node (node (lf 1204359) (lf 9298167906335885885470) (lf 1204359) (lf 1204359)) (node (lf 7449403407) (lf 6494019607249497178132) (lf 7449403407) (lf 7449403407)) (lf 1024085) (lf 3211569)) (node (node (lf 9887797121270128132100) (lf 9150593965840568942644) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 66524279119913) (lf 129754989854828) (lf 66524279119913) (lf 66524279119913)) (lf 108807751456828358694338600) (lf 3416479)) (node (node (lf 14563942537) (lf 9372063005305799114848) (lf 14563942537) (lf 14563942537)) (node (lf 99135754527523827993837576) (lf 96768163708966) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (lf 1144046262788374758) (lf 954870336271843392)) (node (node (lf 31339370061861) (lf 882793497290637324) (lf 31339370061861) (lf 31339370061861)) (node (lf 16174948553) (lf 134152230699056) (lf 16174948553) (lf 16174948553)) (lf 2039929) (lf 1144008871808172060))) (node (node (node (lf 4630683653) (lf 8265006128515753967656) (lf 4630683653) (lf 4630683653)) (node (lf 12953460909) (lf 1062930883168108564) (lf 12953460909) (lf 12953460909)) (lf 1892581) (lf 3473729)) (node (node (lf 9597722761) (lf 8265069192104676802624) (lf 9597722761) (lf 9597722761)) (node (lf 17047224511) (lf 7674593222366639472676) (lf 17047224511) (lf 17047224511)) (lf 9150666052579048063144) (lf 107215269134364)) (node (node (lf 8191210140627843104918) (lf 950373881590972452) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 15772246155) (lf 130853024677926) (lf 15772246155) (lf 15772246155)) (lf 132507191877809) (lf 1080980471888609364)) (node (node (lf 97318121808009) (lf 765688906225369100) (lf 97318121808009) (lf 97318121808009)) (node (lf 974937) (lf 1556536) (lf 974937) (lf 974937)) (lf 16980599027) (lf 1080969471201902620))) (node (node (node (lf 11208351879) (lf 7600959372857044434988) (lf 11208351879) (lf 11208351879)) (node (lf 29140480991253) (lf 1062939682751217700) (lf 29140480991253) (lf 29140480991253)) (lf 7315726437) (lf 3424599)) (node (node (lf 14027202721) (lf 8855355999663247949896) (lf 14027202721) (lf 14027202721)) (node (lf 106115624206496) (lf 8707655926492527198244) (lf 106115624206496) (lf 106115624206496)) (lf 9224444023324234301610) (lf 878307491057238046)) (node (node (lf 1400995) (lf 1826872) (lf 1400995) (lf 1400995)) (node (lf 12322920481182758518798) (lf 11408965674) (lf 12322920481182758518798) (lf 12322920481182758518798)) (lf 68727329169461) (lf 1144050657881211000)) (node (node (lf 1417261) (lf 12617613324) (lf 1417261) (lf 1417261)) (node (lf 2023623) (lf 127556503011396) (lf 2023623) (lf 2023623)) (lf 210015244697710) (lf 1135023662652096540))) (node (node (node (lf 1646729) (lf 9371954890327439704108) (lf 1646729) (lf 1646729)) (node (lf 134702322458773) (lf 1062942981286101034) (lf 134702322458773) (lf 134702322458773)) (lf 16443547813) (lf 3457393)) (node (node (lf 12147925125) (lf 8855392031758801862734) (lf 12147925125) (lf 12147925125)) (node (lf 7822338331541218279556) (lf 1071960076413943844) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 139104127393965) (lf 1008900885470511148)) (node (node (lf 127004935774343) (lf 91268592222216) (lf 127004935774343) (lf 127004935774343)) (node (lf 53331750395977) (lf 9002812845468741419056) (lf 53331750395977) (lf 53331750395977)) (lf 9298276040563618513108) (lf 954855485616750620)) (node (node (lf 103915728511117) (lf 129751902421006) (lf 103915728511117) (lf 103915728511117)) (lf 16711885001) (lf 3244301) (lf 7084360459103108497438)))) (node (node (node (node (lf 1597579) (lf 6641602578033813061672) (lf 1597579) (lf 1597579)) (node (lf 3288703017) (lf 6567833605142233874452) (lf 3288703017) (lf 3288703017)) (lf 1024029) (lf 3408183)) (node (node (lf 11610988677) (lf 7600959383852160712768) (lf 11610988677) (lf 11610988677)) (node (lf 2572338) (lf 1062957274937262148) (lf 2572338) (lf 2572338)) (lf 136904835915945) (lf 3441023)) (node (node (lf 118757323341960) (lf 1004392886252634124) (lf 118757323341960) (lf 118757323341960)) (node (lf 128106595131529) (lf 104464745168934) (lf 128106595131529) (lf 128106595131529)) (lf 1144045712696983758) (lf 1116999922857476160)) (node (node (lf 57728185999397) (lf 6272631652368769122316) (lf 57728185999397) (lf 57728185999397)) (node (lf 1728707) (lf 1098976173398360114) (lf 1728707) (lf 1728707)) (lf 13872496543863466033208) (lf 927840484519739420))) (node (node (node (lf 11074084997) (lf 9150593959243499175976) (lf 11074084997) (lf 11074084997)) (node (lf 16174686377) (lf 107762072190996) (lf 16174686377) (lf 16174686377)) (lf 1876131) (lf 3195205)) (node (node (lf 11879440521) (lf 9371900858127027437632) (lf 11879440521) (lf 11879440521)) (node (lf 1581121) (lf 6567806592340562624548) (lf 1581121) (lf 1581121)) (lf 9150666052578913616040) (lf 116559171977244)) (node (node (lf 12953329823) (lf 14966620196) (lf 12953329823) (lf 12953329823)) (node (lf 59928551661581) (lf 8707655929791062081578) (lf 59928551661581) (lf 59928551661581)) (lf 1085498367919390896) (lf 1144030866671910996)) (node (node (lf 792726454291169416) (lf 93467883945996) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 1540295949652901910) (lf 15570108472) (lf 1540295949652901910) (lf 1540295949652901910)) (lf 2072701) (lf 954873077803057180))) (node (node (node (lf 9740205152082650513412) (lf 9371846803936382615596) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 64325255864357) (lf 91270202982438) (lf 64325255864357) (lf 64325255864357)) (lf 7315693637) (lf 3490145)) (node (node (lf 936845490254889100) (lf 8855392028460266979400) (lf 936845490254889100) (lf 936845490254889100)) (node (lf 1630403) (lf 7674647265562168016932) (lf 1630403) (lf 1630403)) (lf 68726792233005) (lf 1134996726899245086)) (node (node (lf 88253503491431971867082756) (lf 1827006) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 8781650092566125297862) (lf 12617859114) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 136905641320629) (lf 774706000279355420)) (node (node (lf 24741897609229) (lf 129751768203276) (lf 24741897609229) (lf 24741897609229)) (node (lf 1777753) (lf 129757942218856) (lf 1777753) (lf 1777753)) (lf 1148555360443678942) (lf 1135030259721961500))) (node (node (node (lf 2885787659) (lf 7600923348458071916596) (lf 2885787659) (lf 2885787659)) (node (lf 1396146674166186006) (lf 11812470832) (lf 1396146674166186006) (lf 1396146674166186006)) (lf 16577798375) (lf 3342709)) (node (node (lf 1237015) (lf 8855446078252865290324) (lf 1237015) (lf 1237015)) (node (lf 1630279) (lf 8707800041680603316260) (lf 1630279) (lf 1630279)) (lf 9298226494919463764140) (lf 1116987276527599660)) (node (node (lf 1035920284480454790) (lf 9127264264) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 114912858317001) (lf 936845484885475376) (lf 114912858317001) (lf 114912858317001)) (lf 9298262528114529304756) (lf 1134999473395925020)) (node (node (lf 8707709976289488486564) (lf 1062937482922655764) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 1728715) (lf 3293461) (lf 9150395795362336374814))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 9371810767442782191646) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 7449485355) (lf 6567779561946705330196) (lf 7449485355) (lf 7449485355)) (lf 2056347) (lf 3440927)) (node (node (lf 10403045515) (lf 9371810779537410097204) (lf 10403045515) (lf 10403045515)) (node (lf 3825639465) (lf 12617777208) (lf 3825639465) (lf 3825639465)) (lf 15503777959) (lf 3449251)) (node (node (lf 10671546515) (lf 9372026969911710318676) (lf 10671546515) (lf 10671546515)) (node (lf 13893165191) (lf 130852890460196) (lf 13893165191) (lf 13893165191)) (lf 7584211023) (lf 1008905283517022260)) (node (node (lf 22542605918217) (lf 8707529812508821061644) (lf 22542605918217) (lf 22542605918217)) (node (lf 15101206735) (lf 1062952877964492848) (lf 15101206735) (lf 15101206735)) (lf 1040503) (lf 918828887084204060))) (node (node (node (lf 872488965) (lf 9297933724652820332584) (lf 872488965) (lf 872488965)) (node (lf 7583834161) (lf 801722101290909716) (lf 7583834161) (lf 7583834161)) (lf 193520556769360) (lf 3391803)) (node (node (lf 5301854223) (lf 7600977398250670227520) (lf 5301854223) (lf 5301854223)) (node (lf 139100905971885) (lf 15570567272) (lf 139100905971885) (lf 139100905971885)) (lf 136904835899561) (lf 92369915805724)) (node (node (lf 86871821664394) (lf 14161510560) (lf 86871821664394) (lf 86871821664394)) (node (lf 8560262142083443769480) (lf 12617826342) (lf 8560262142083443769480) (lf 8560262142083443769480)) (lf 62129856913457) (lf 1144024269602144328)) (node (node (lf 57728185999369) (lf 7674584201973245181964) (lf 57728185999369) (lf 57728185999369)) (node (lf 134704738771093) (lf 12752142386) (lf 134704738771093) (lf 134704738771093)) (lf 1121531563521933528) (lf 1135006070465789980))) (node (node (node (lf 11074183301) (lf 7527082324569524437036) (lf 11074183301) (lf 11074183301)) (node (lf 133052988022946) (lf 765702107344224292) (lf 133052988022946) (lf 133052988022946)) (lf 1990891) (lf 3424585)) (node (node (lf 10805682313) (lf 9298239982621621616704) (lf 10805682313) (lf 10805682313)) (node (lf 175926222979120) (lf 9002776810074652622884) (lf 175926222979120) (lf 175926222979120)) (lf 16846266603) (lf 131954482479132)) (node (node (lf 1581217) (lf 14966718512) (lf 1581217) (lf 1581217)) (node (lf 1062963875027697804) (lf 8707664936990316838954) (lf 1062963875027697804) (lf 1062963875027697804)) (lf 16577880243) (lf 1135030262339436640)) (node (node (lf 368683) (lf 96766418878476) (lf 368683) (lf 368683)) (node (lf 1777815) (lf 1556668) (lf 1777815) (lf 1777815)) (lf 139105000128748) (lf 1135019264605519900))) (node (node (node (lf 11342520455) (lf 9150512896649229615148) (lf 11342520455) (lf 11342520455)) (node (lf 103915996995733) (lf 792727003643379754) (lf 103915996995733) (lf 103915996995733)) (lf 16443580645) (lf 3342697)) (node (node (lf 12013707411) (lf 8855365009061525962828) (lf 12013707411) (lf 12013707411)) (node (lf 97926681115941660810297348) (lf 936838887815708708) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 139104127639757) (lf 1008898686447255592)) (node (node (lf 6641602578041397330052) (lf 6125057697579801018376) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 1712209) (lf 9003074050948594499626) (lf 1712209) (lf 1712209)) (lf 139104933028021) (lf 1008893184392282140)) (node (node (lf 59926672416781) (lf 93468018163726) (lf 59926672416781) (lf 59926672416781)) (lf 15101272277) (lf 3285391) (lf 1135043453861691420)))) (node (node (node (node (lf 1335429) (lf 8265096195010743402526) (lf 1335429) (lf 1335429)) (node (lf 2886000655) (lf 9002749779680795328532) (lf 2886000655) (lf 2886000655)) (lf 1024097) (lf 3260709)) (node (node (lf 13624500363) (lf 8265069185507607035956) (lf 13624500363) (lf 13624500363)) (node (lf 8120639529) (lf 1310776) (lf 8120639529) (lf 8120639529)) (lf 62129453998121) (lf 3187075)) (node (node (lf 10805747849) (lf 9298240000213807661152) (lf 10805747849) (lf 10805747849)) (node (lf 57729796874309) (lf 792724797640802342) (lf 57729796874309) (lf 57729796874309)) (lf 132507192058063) (lf 1144021519816441908)) (node (node (lf 57727649128487) (lf 765699906978791436) (lf 57727649128487) (lf 57727649128487)) (node (lf 16174948557) (lf 9003074054247129382960) (lf 16174948557) (lf 16174948557)) (lf 17114783987) (lf 1080958476085461020))) (node (node (node (lf 2483134469) (lf 9297969753449839362088) (lf 2483134469) (lf 2483134469)) (node (lf 62126769446953) (lf 97866467393556) (lf 62126769446953) (lf 62126769446953)) (lf 123709957996704) (lf 3350935)) (node (node (lf 13892706439) (lf 9298077853035035983936) (lf 13892706439) (lf 13892706439)) (node (lf 138551150149804) (lf 6494001601647080685604) (lf 138551150149804) (lf 138551150149804)) (lf 132506789159081) (lf 98966985670684)) (node (node (lf 19193389078) (lf 116009483042852) (lf 19193389078) (lf 19193389078)) (node (lf 13758980235) (lf 8781695105466144456742) (lf 13758980235) (lf 13758980235)) (lf 132507192107185) (lf 1008919579315667022)) (node (node (lf 97318121824393) (lf 91268860657676) (lf 97318121824393) (lf 97318121824393)) (node (lf 1098997070630109332) (lf 12752224312) (lf 1098997070630109332) (lf 1098997070630109332)) (lf 136905708339416) (lf 927847081589604380))) (node (node (node (lf 2617319431) (lf 9150395803058917769260) (lf 2617319431) (lf 2617319431)) (node (lf 31339638579237) (lf 103365100175396) (lf 31339638579237) (lf 31339638579237)) (lf 1990819) (lf 3457359)) (node (node (lf 14027071629) (lf 9372081002112122585152) (lf 14027071629) (lf 14027071629)) (node (lf 106115691323553) (lf 846773497975144484) (lf 106115691323553) (lf 106115691323553)) (lf 16040943787) (lf 138551552344092)) (node (node (lf 352291) (lf 14966734898) (lf 352291) (lf 352291)) (node (lf 1504262754050629702) (lf 104465013604394) (lf 1504262754050629702) (lf 1504262754050629702)) (lf 68727597867093) (lf 1117024662070427760)) (node (node (lf 1053936882281627786) (lf 9395699724) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 1827015) (lf 16376103028) (lf 1827015) (lf 1827015)) (lf 2089087) (lf 1008922871206674460))) (node (node (node (lf 11342520453) (lf 8855446056262632734764) (lf 11342520453) (lf 11342520453)) (node (lf 103915996881045) (lf 882798996190953514) (lf 103915996881045) (lf 103915996881045)) (lf 15906676933) (lf 3342701)) (node (node (lf 10182981059645553156100) (lf 9298167931624653324364) (lf 10182981059645553156100) (lf 10182981059645553156100)) (node (lf 117111478853765) (lf 11006312484) (lf 117111478853765) (lf 117111478853765)) (lf 139104396091565) (lf 900827139401121836)) (node (node (lf 8412526040113556504708) (lf 90169080578056) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 53331750412361) (lf 801737494453698608) (lf 53331750412361) (lf 53331750412361)) (lf 139104664461525) (lf 774711497837576220)) (node (node (lf 103915460059277) (lf 104466222268430) (lf 103915460059277) (lf 103915460059277)) (lf 15101272265) (lf 3211529) (lf 9297915704756752678942)))) (node (node (node (node (lf 1335431) (lf 9371954882630858309662) (lf 1335431) (lf 1335431)) (node (lf 1360147563826987046) (lf 6567806583544469602324) (lf 1360147563826987046) (lf 1360147563826987046)) (lf 696349) (lf 3244337)) (node (node (lf 81000834017453136196747268) (lf 9298167918430513791028) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 66524816023593) (lf 134153036365940) (lf 66524816023593) (lf 66524816023593)) (lf 108807751488355205487591464) (lf 3359103)) (node (node (lf 87970997764232) (lf 9372081019704308629600) (lf 87970997764232) (lf 87970997764232)) (node (lf 99135754527527676485877768) (lf 801731996895559718) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (lf 1080995317913796814) (lf 1008911880586788928)) (node (node (lf 26940786647049) (lf 1044923083876270092) (lf 26940786647049) (lf 26940786647049)) (node (lf 16175079633) (lf 103366038847538) (lf 16175079633) (lf 16175079633)) (lf 66528306077753) (lf 864790088797028380))) (node (node (node (lf 4630814725) (lf 8855301938875533361192) (lf 4630814725) (lf 4630814725)) (node (lf 132504104607917) (lf 1098959680723943444) (lf 132504104607917) (lf 132504104607917)) (lf 1925349) (lf 3506497)) (node (node (lf 10805698701) (lf 9298086860234290741312) (lf 10805698701) (lf 10805698701)) (node (lf 139650863194270) (lf 8560036937906308562980) (lf 139650863194270) (lf 139650863194270)) (lf 8855486620552901755048) (lf 109964249595932)) (node (node (lf 8191210140627843104910) (lf 1004417077119418404) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 8634004080183119200394) (lf 6567833617236861780010) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 132506789224625) (lf 1117009268907638868)) (node (node (lf 128104984289445) (lf 846770197829599244) (lf 128104984289445) (lf 128104984289445)) (node (lf 729111) (lf 13153894456) (lf 729111) (lf 729111)) (lf 16980599019) (lf 1116998268757737500))) (node (node (node (lf 11208417415) (lf 8265042159511796252716) (lf 11208417415) (lf 11208417415)) (node (lf 64324987412517) (lf 1098968479770247204) (lf 64324987412517) (lf 64324987412517)) (lf 7852597349) (lf 3490135)) (node (node (lf 792721504878035080) (lf 8265069196502723313736) (lf 792721504878035080) (lf 792721504878035080)) (node (lf 106115489988768) (lf 9002803831672416895012) (lf 106115489988768) (lf 106115489988768)) (lf 1941613) (lf 900827138461597726)) (node (node (lf 1466531) (lf 129757338894444) (lf 1466531) (lf 1466531)) (node (lf 131405666967695) (lf 104466222497834) (lf 131405666967695) (lf 131405666967695)) (lf 112434528969722038816768052) (lf 1144052854756982908)) (node (node (lf 26941055131685) (lf 8707800028486463782924) (lf 26941055131685) (lf 26941055131685)) (node (lf 1630359) (lf 129755526299716) (lf 1630359) (lf 1630359)) (lf 210015244697710) (lf 1144030862041055260))) (node (node (node (lf 13490266249) (lf 9150666019036560490540) (lf 13490266249) (lf 13490266249)) (node (lf 846776247694688404) (lf 1098971778305130538) (lf 846776247694688404) (lf 846776247694688404)) (lf 15369543845) (lf 3482023)) (node (node (lf 14295408773) (lf 9371900865823608832078) (lf 14295408773) (lf 14295408773)) (node (lf 8412634141899923931268) (lf 12617809956) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 9298240007368016167116) (lf 1008913530458210348)) (node (node (lf 92370185240710) (lf 8560081958509419560968) (lf 92370185240710) (lf 92370185240710)) (node (lf 62127843418185) (lf 97868346441776) (lf 62127843418185) (lf 62127843418185)) (lf 9298276040563618513076) (lf 1008898681950502940)) (node (node (lf 103915460010125) (lf 130851414065166) (lf 103915460010125) (lf 103915460010125)) (lf 1777865) (lf 3293453) (lf 7527082316872943042590)))) (node (node (node (node (lf 1335443) (lf 7084324435803647606824) (lf 1335443) (lf 1335443)) (node (lf 4362477613) (lf 792714902036152340) (lf 4362477613) (lf 4362477613)) (lf 1843423) (lf 3424567)) (node (node (lf 13758472325) (lf 7822320312737077985344) (lf 13758472325) (lf 13758472325)) (node (lf 2572330) (lf 13154648132) (lf 2572330) (lf 2572330)) (lf 128108608430249) (lf 3473791)) (node (node (lf 118757994446984) (lf 122608164110348) (lf 118757994446984) (lf 118757994446984)) (node (lf 8560262142083443769540) (lf 936839987327336486) (lf 8560262142083443769540) (lf 8560262142083443769540)) (lf 1974385) (lf 954873085252239432)) (node (node (lf 57727112224777) (lf 6493992581253686394892) (lf 57727112224777) (lf 57727112224777)) (node (lf 1990867) (lf 11945836594) (lf 1990867) (lf 1990867)) (lf 113643491687329514818043960) (lf 954862082686615580))) (node (node (node (lf 13221568645) (lf 9298167911833444024360) (lf 13221568645) (lf 13221568645)) (node (lf 16174817457) (lf 127553281785876) (lf 16174817457) (lf 16174817457)) (lf 1925351) (lf 3260741)) (node (node (lf 14026924169) (lf 8855446067257749012544) (lf 14026924169) (lf 14026924169)) (node (lf 175926222979120) (lf 765702100364902436) (lf 175926222979120) (lf 175926222979120)) (lf 1925227) (lf 116561319460892)) (node (node (lf 15100813471) (lf 1004400585250062384) (lf 15100813471) (lf 15100813471)) (node (lf 112713566560397) (lf 9002803834970951778346) (lf 112713566560397) (lf 112713566560397)) (lf 1085497268139327664) (lf 1080987066810892384)) (node (node (lf 1044931881915957412) (lf 6567833600744187363340) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 1777875) (lf 15838576696) (lf 1777875) (lf 1777875)) (lf 208915598835820) (lf 1008916274136809500))) (node (node (node (lf 9740205152082650513412) (lf 8265060173910305767468) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 64325255864341) (lf 104464746020902) (lf 64325255864341) (lf 64325255864341)) (lf 7315693605) (lf 3514795)) (node (node (lf 936845490254889096) (lf 8855446071655795523656) (lf 936845490254889096) (lf 936845490254889096)) (node (lf 1663171) (lf 8707664933691781955620) (lf 1663171) (lf 1663171)) (lf 110016824881924623630630956) (lf 1135014319085289502)) (node (node (lf 88255274378863047984037892) (lf 720652915320127496) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 8191291231262545068174) (lf 12752076842) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 139104664576213) (lf 810734797835190300)) (node (node (lf 59926403964965) (lf 134149814779916) (lf 59926403964965) (lf 59926403964965)) (node (lf 8120901717) (lf 130857453863016) (lf 8120901717) (lf 8120901717)) (lf 1148555360443547838) (lf 1144037459110920220))) (node (node (node (lf 9597722763) (lf 8265006135112823734324) (lf 9597722763) (lf 9597722763)) (node (lf 1396180759429398566) (lf 103366039699506) (lf 1396180759429398566) (lf 1396180759429398566)) (lf 15638257863) (lf 3252619)) (node (node (lf 253975) (lf 9150593983432754987092) (lf 253975) (lf 253975)) (node (lf 5302198343) (lf 114360215797796) (lf 5302198343) (lf 5302198343)) (lf 9298240007367613317292) (lf 1116999921515298860)) (node (node (lf 126455045701766) (lf 107761266884616) (lf 126455045701766) (lf 126455045701766)) (node (lf 132505178595533) (lf 1044931877552980016) (lf 132505178595533) (lf 132505178595533)) (lf 9298276040562678857908) (lf 1144006672784883740)) (node (node (lf 8707655931444491223180) (lf 1098966279941685268) (lf 8707655931444491223180) (lf 8707655931444491223180)) (lf 2056403) (lf 3326229) (lf 7527136360068471586846))))) (node (node (node (node (node (lf 1106053) (lf 7822338308443889827870) (lf 1106053) (lf 1106053)) (node (lf 3288653839) (lf 738671706507608084) (lf 3288653839) (lf 3288653839)) (lf 1126021966727823514) (lf 3473695)) (node (node (lf 11476787339) (lf 8265042163909842763828) (lf 11476787339) (lf 11476787339)) (node (lf 8120639541) (lf 12751994936) (lf 8120639541) (lf 8120639541)) (lf 1908841) (lf 3473785)) (node (node (lf 10671546503) (lf 9298276022413756923988) (lf 10671546503) (lf 10671546503)) (node (lf 8486430125394151096454) (lf 134151425392676) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 8523735119) (lf 1008913530995081268)) (node (node (lf 57727112241189) (lf 81373255860236) (lf 57727112241189) (lf 57727112241189)) (node (lf 16174948559) (lf 1071961176730878000) (lf 16174948559) (lf 16174948559)) (lf 16712130803) (lf 927836086473162780))) (node (node (node (lf 1409359877) (lf 9371720700947792756776) (lf 1409359877) (lf 1409359877)) (node (lf 35737416605737) (lf 7674647256766074994708) (lf 35737416605737) (lf 35737416605737)) (lf 123709958062288) (lf 3440955)) (node (node (lf 10671480971) (lf 7822338327135587500096) (lf 10671480971) (lf 10671480971)) (node (lf 105565801316524) (lf 1099008062188847212) (lf 105565801316524) (lf 105565801316524)) (lf 128108474212521) (lf 107213658325020)) (node (node (lf 156132597465100) (lf 950356289404665892) (lf 156132597465100) (lf 156132597465100)) (node (lf 8560262142083443753096) (lf 12752044070) (lf 8560262142083443753096) (lf 8560262142083443753096)) (lf 62129722695729) (lf 1008918479804039244)) (node (node (lf 97318121824421) (lf 8707601870102859120652) (lf 97318121824421) (lf 97318121824421)) (node (lf 134704470204565) (lf 127555295051826) (lf 134704470204565) (lf 134704470204565)) (lf 136905708437736) (lf 1144013269854748700))) (node (node (node (lf 13221666949) (lf 7822230229749414133804) (lf 13221666949) (lf 13221666949)) (node (lf 1089970077883973778) (lf 792723705108496420) (lf 1089970077883973778) (lf 1089970077883973778)) (lf 1925315) (lf 3457353)) (node (node (lf 11879424137) (lf 9372026958916594040896) (lf 11879424137) (lf 11879424137)) (node (lf 175926222979120) (lf 93469494558756) (lf 175926222979120) (lf 175926222979120)) (lf 15906726059) (lf 136350381572124)) (node (node (lf 1843361) (lf 950373882530496562) (lf 1843361) (lf 1843361)) (node (lf 1062962225558880396) (lf 9002812842170206535722) (lf 1062962225558880396) (lf 1062962225558880396)) (lf 16846315699) (lf 1135030264486920288)) (node (node (lf 129204227498123) (lf 8707664920497642422284) (lf 129204227498123) (lf 129204227498123)) (node (lf 1728711) (lf 1062977068025610344) (lf 1728711) (lf 1728711)) (lf 139105000128700) (lf 954876376337989660))) (node (node (node (lf 11342520455) (lf 8265096202707324796972) (lf 11342520455) (lf 11342520455)) (node (lf 99517816152213) (lf 801734202898137130) (lf 99517816152213) (lf 99517816152213)) (lf 15638241477) (lf 3195245)) (node (node (lf 7748434236364146507923) (lf 8265096220299510841420) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 97926681115943859833552900) (lf 1044925280483213348) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (lf 139104396091621) (lf 1144006675268616232)) (node (node (lf 8412526040113757855906) (lf 6493992579054663139336) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 44535523156041) (lf 129753781469226) (lf 44535523156041) (lf 44535523156041)) (lf 136905641205973) (lf 1080950779503951900)) (node (node (lf 59926403915789) (lf 96766553096206) (lf 59926403915789) (lf 59926403915789)) (lf 14564368585) (lf 3318163) (lf 1144052852273938460)))) (node (node (node (node (lf 1597573) (lf 8855392005370522796062) (lf 1597573) (lf 1597573)) (node (lf 7449436199) (lf 90169885884436) (lf 7449436199) (lf 7449436199)) (lf 794653) (lf 3326245)) (node (node (lf 1155085) (lf 8265096207105371308084) (lf 1155085) (lf 1155085)) (node (lf 35737953542185) (lf 12752224416) (lf 35737953542185) (lf 35737953542185)) (lf 66527500509225) (lf 3219847)) (node (node (lf 14563942549) (lf 9372026976508780085344) (lf 14563942549) (lf 14563942549)) (node (lf 57729259970569) (lf 7674638259462424887334) (lf 57729259970569) (lf 57729259970569)) (lf 140203907735759) (lf 918841539252813888)) (node (node (lf 57728185999399) (lf 792721504743063564) (lf 57728185999399) (lf 57728185999399)) (node (lf 132506252353737) (lf 129754184122416) (lf 132506252353737) (lf 132506252353737)) (lf 17114783975) (lf 1116987273641295900))) (node (node (node (lf 4630618117) (lf 9371756729744811786280) (lf 4630618117) (lf 4630618117)) (node (lf 11216124835161333661736) (lf 104463537209364) (lf 11216124835161333661736) (lf 11216124835161333661736)) (lf 1013431976446263456) (lf 3375425)) (node (node (lf 13892837519) (lf 9371864829330008408128) (lf 13892837519) (lf 13892837519)) (node (lf 140200686117023) (lf 747687701855387684) (lf 140200686117023) (lf 140200686117023)) (lf 136904835670185) (lf 107214463729692)) (node (node (lf 19193389070) (lf 122608164306980) (lf 19193389070) (lf 19193389070)) (node (lf 15772278987) (lf 127554489745446) (lf 15772278987) (lf 15772278987)) (lf 132507192074449) (lf 1008922875703066708)) (node (node (lf 128104984289447) (lf 6494019602851450667020) (lf 128104984289447) (lf 128104984289447)) (node (lf 9002984002601856041108) (lf 130854501072952) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 136905574121688) (lf 954868679756480540))) (node (node (node (lf 9597689991) (lf 9371756731943835041836) (lf 9597689991) (lf 9597689991)) (node (lf 31339638579221) (lf 104464611803172) (lf 31339638579221) (lf 31339638579221)) (lf 8929278100447367282850) (lf 3539279)) (node (node (lf 11879587977) (lf 7600977402648716738632) (lf 11879587977) (lf 11879587977)) (node (lf 106115557105825) (lf 7674638258362913259556) (lf 106115557105825) (lf 106115557105825)) (lf 16846250155) (lf 139648916504604)) (node (node (lf 1351843) (lf 116012436029496) (lf 1351843) (lf 1351843)) (node (lf 1504246261309030414) (lf 1044928579018096682) (lf 1504246261309030414) (lf 1504246261309030414)) (lf 68727597867061) (lf 1135039060579942512)) (node (node (lf 1053936882281627786) (lf 1044938477039058956) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 2023647) (lf 13960200272) (lf 2023647) (lf 2023647)) (lf 25636626550) (lf 1080980466318344220))) (node (node (node (lf 11342520453) (lf 9150593961442522431532) (lf 11342520453) (lf 11342520453)) (node (lf 134702859460773) (lf 936842191719497770) (lf 134702859460773) (lf 134702859460773)) (lf 15906676901) (lf 3285391)) (node (node (lf 12147925139) (lf 9371954907919625748556) (lf 12147925139) (lf 12147925139)) (node (lf 125908377247941) (lf 1044938478649671716) (lf 125908377247941) (lf 125908377247941)) (lf 132507057627309) (lf 918828892922937388)) (node (node (lf 1368103) (lf 6494001586253917896712) (lf 1368103) (lf 1368103)) (node (lf 62127843434569) (lf 855781797546836016) (lf 62127843434569) (lf 62127843434569)) (lf 139104664461493) (lf 810740295393411100)) (node (node (lf 103915728511141) (lf 12617629710) (lf 103915728511141) (lf 103915728511141)) (lf 16711950553) (lf 3293449) (lf 6641602572536254922782)))) (node (node (node (node (lf 1597575) (lf 9150666011339979096094) (lf 1597575) (lf 1597575)) (node (lf 1360147563826954254) (lf 8707628896098669903892) (lf 1360147563826954254) (lf 1360147563826954254)) (lf 1024077) (lf 3391797)) (node (node (lf 11610988683) (lf 9371954894725486215220) (lf 11610988683) (lf 11610988683)) (node (lf 21072592938) (lf 1540256) (lf 21072592938) (lf 21072592938)) (lf 108807751488355205353373736) (lf 3383707)) (node (node (lf 972865490509791368) (lf 9372081032898448162936) (lf 972865490509791368) (lf 972865490509791368)) (node (lf 128106595147973) (lf 846774597621006374) (lf 128106595147973) (lf 128106595147973)) (lf 1144046262788374734) (lf 1008913531800387648)) (node (node (lf 57727649128485) (lf 1062937482385784844) (lf 57727649128485) (lf 57727649128485)) (node (lf 8855446076609906966728) (lf 936846584397103154) (lf 8855446076609906966728) (lf 8855446076609906966728)) (lf 13872496543863466164312) (lf 900818886352863260))) (node (node (node (lf 9463472261) (lf 9150449844055423057960) (lf 9463472261) (lf 9463472261)) (node (lf 16174686381) (lf 9932570644) (lf 16174686381) (lf 16174686381)) (lf 1990885) (lf 3522881)) (node (node (lf 11879440525) (lf 8265096213702441074752) (lf 11879440525) (lf 11879440525)) (node (lf 139650863194270) (lf 91270471270436) (lf 139650863194270) (lf 139650863194270)) (lf 9150634525732254580904) (lf 112163272884252)) (node (node (lf 8191210140627843072142) (lf 1062965521542905892) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 1679437) (lf 792726996664057898) (lf 1679437) (lf 1679437)) (lf 1085498367919587504) (lf 1135023667417153620)) (node (node (lf 128104447385737) (lf 7674611223571009454092) (lf 128104447385737) (lf 128104447385737)) (node (lf 974919) (lf 1044949469739221048) (lf 974919) (lf 974919)) (lf 17114816755) (lf 1135012667535654940))) (node (node (node (lf 13356032135) (lf 8855337969871575646252) (lf 13356032135) (lf 13356032135)) (node (lf 64324987412501) (lf 11007164452) (lf 64324987412501) (lf 64324987412501)) (lf 7047258181) (lf 3318163)) (node (node (lf 936836692953890952) (lf 8855365006862502707272) (lf 936836692953890952) (lf 936836692953890952)) (node (lf 565315) (lf 96768029491236) (lf 565315) (lf 565315)) (lf 68727060930605) (lf 1008895937332641822)) (node (node (lf 1351717) (lf 129757338910828) (lf 1351717) (lf 1351717)) (node (lf 131405532717255) (lf 936852087995236394) (lf 131405532717255) (lf 131405532717255)) (lf 112434676543674628493180980) (lf 1144052856904466556)) (node (node (lf 26941055131661) (lf 114358605185036) (lf 26941055131661) (lf 26941055131661)) (node (lf 2023575) (lf 134153572876356) (lf 2023575) (lf 2023575)) (lf 140204578889919) (lf 1080987063388209180))) (node (node (node (lf 13490266249) (lf 9372026947921477763116) (lf 13490266249) (lf 13490266249)) (node (lf 3825623079) (lf 11409817642) (lf 3825623079) (lf 3825623079)) (lf 7047274535) (lf 3277173)) (node (node (lf 14295670933) (lf 8855446074954330406990) (lf 14295670933) (lf 14295670933)) (node (lf 8412670170696942895236) (lf 12752027684) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 8855504637150434525356) (lf 1080958479508570156)) (node (node (lf 126455112851618) (lf 96766150443016) (lf 126455112851618) (lf 126455112851618)) (node (lf 62128917192781) (lf 103365904629808) (lf 62128917192781) (lf 62128917192781)) (lf 9298276040563618382004) (lf 1080956277062172700)) (node (node (lf 130304812884133) (lf 738678309751390228) (lf 130304812884133) (lf 130304812884133)) (lf 2040025) (lf 3326221) (lf 7600869293167915466782)))) (node (node (node (node (lf 1597587) (lf 7822194198753371848744) (lf 1597587) (lf 1597587)) (node (lf 7583703085) (lf 855780696156143636) (lf 7583703085) (lf 7583703085)) (lf 1827023) (lf 3506487)) (node (node (lf 13758734477) (lf 8265042170506912530496) (lf 13758734477) (lf 13758734477)) (node (lf 106115557138605) (lf 13959954512) (lf 106115557138605) (lf 106115557138605)) (lf 136905372803301) (lf 3506559)) (node (node (lf 118757994430600) (lf 116011228561420) (lf 118757994430600) (lf 118757994430600)) (node (lf 7969930299079227113608) (lf 1044926379994841126) (lf 7969930299079227113608) (lf 7969930299079227113608)) (lf 62129856946281) (lf 1008916280780783688)) (node (node (lf 31339370061833) (lf 6567779557548658819084) (lf 31339370061833) (lf 31339370061833)) (node (lf 1728659) (lf 104466222563378) (lf 1728659) (lf 1728659)) (lf 13872496543862660726840) (lf 1008905279020367900))) (node (node (node (lf 10000375941) (lf 9371954888128416448552) (lf 10000375941) (lf 10000375941)) (node (lf 1080969475564863656) (lf 129752305074196) (lf 1080969475564863656) (lf 1080969475564863656)) (lf 1990887) (lf 3293509)) (node (node (lf 11879587983) (lf 9150593972437638709312) (lf 11879587983) (lf 11879587983)) (node (lf 175926222979120) (lf 846770199440212004) (lf 175926222979120) (lf 175926222979120)) (lf 7449976939) (lf 123156241842204)) (node (node (lf 12953329823) (lf 122607358115888) (lf 12953329823) (lf 12953329823)) (node (lf 130306155323589) (lf 96768432144426) (lf 130306155323589) (lf 130306155323589)) (lf 7852679219) (lf 1080987068958376032)) (node (node (lf 1044931881915957384) (lf 792710503989641228) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 1827033) (lf 16375513144) (lf 1827033) (lf 1827033)) (lf 139105067245757) (lf 1135017065582231580))) (node (node (node (lf 1188989886728839174) (lf 9150503889449974857772) (lf 1188989886728839174) (lf 1188989886728839174)) (node (lf 64324987297813) (lf 1044926383753330726) (lf 64324987297813) (lf 64324987297813)) (lf 7852564549) (lf 3539297)) (node (node (lf 936845490254872712) (lf 9298167929425630068808) (lf 936845490254872712) (lf 936845490254872712)) (node (lf 1613893) (lf 9002812838871671652388) (lf 1613893) (lf 1613893)) (lf 110016382146554406048989228) (lf 1144021518340046878)) (node (node (lf 99517413531813) (lf 765699906710355976) (lf 99517413531813) (lf 99517413531813)) (node (lf 8781650092566125297806) (lf 8707800044979138199594) (lf 8781650092566125297806) (lf 8781650092566125297806)) (lf 139104664576181) (lf 864777994168942620)) (node (node (lf 59926403964941) (lf 765699907113009166) (lf 59926403964941) (lf 59926403964941)) (node (lf 6510288969) (lf 134155988795496) (lf 6510288969) (lf 6510288969)) (lf 1148555359906676926) (lf 1117024657037197340))) (node (node (node (lf 10403029131) (lf 8855301945472603127860) (lf 10403029131) (lf 10403029131)) (node (lf 1396180759429398550) (lf 104465551327282) (lf 1396180759429398550) (lf 1396180759429398550)) (lf 15638257831) (lf 3375481)) (node (node (lf 1237139) (lf 9298167936022699835476) (lf 1237139) (lf 1237139)) (node (lf 13893181639) (lf 127554355527716) (lf 13893181639) (lf 13893181639)) (lf 1957999) (lf 1144008874291871788)) (node (node (lf 1384489) (lf 127552476479496) (lf 1384489) (lf 1384489)) (node (lf 14027448525) (lf 1062946276330897456) (lf 14027448525) (lf 14027448525)) (lf 2023543) (lf 810742494416699420)) (node (node (lf 8707709974640019669132) (lf 10738630676) (lf 8707709974640019669132) (lf 8707709974640019669132)) (lf 1728667) (lf 3375389) (lf 8265006123018195828766))))) (node (node (node (node (node (lf 1138821) (lf 9150503881753393463326) (lf 1138821) (lf 1138821)) (node (lf 7449485351) (lf 7674584206371291693076) (lf 7449485351) (lf 7449485351)) (lf 794709) (lf 3490079)) (node (node (lf 13624270987) (lf 8265060178308352278580) (lf 13624270987) (lf 13624270987)) (node (lf 4362543145) (lf 127554087092280) (lf 4362543145) (lf 4362543145)) (lf 66528037642313) (lf 3506553)) (node (node (lf 10805764245) (lf 9372062998708729348180) (lf 10805764245) (lf 10805764245)) (node (lf 1646665) (lf 6494019617145101828134) (lf 1646665) (lf 1646665)) (lf 140203907735787) (lf 1116991674574110772)) (node (node (lf 31339370061863) (lf 738678309214519308) (lf 31339370061863) (lf 31339370061863)) (node (lf 14027432137) (lf 1098982774495150128) (lf 14027432137) (lf 14027432137)) (lf 17114800375) (lf 954857684640038940))) (node (node (node (lf 2483101701) (lf 7084360464600666636328) (lf 2483101701) (lf 2483101701)) (node (lf 62125695672361) (lf 8707664924895688933396) (lf 62125695672361) (lf 62125695672361)) (lf 1013431976446263456) (lf 3506491)) (node (node (lf 13892706443) (lf 8265060184905422045248) (lf 13892706443) (lf 13892706443)) (node (lf 138551351550132) (lf 15839002732) (lf 138551351550132) (lf 138551351550132)) (lf 136905372803273) (lf 94568939094044)) (node (node (lf 1302559) (lf 1004399484933111844) (lf 1302559) (lf 1302559)) (node (lf 13893214411) (lf 8560226090190170095654) (lf 13893214411) (lf 13893214411)) (lf 13577312605488242360368) (lf 1080976073842098252)) (node (node (lf 92919941079177) (lf 90169349013516) (lf 92919941079177) (lf 92919941079177)) (node (lf 1098997070630109380) (lf 129754318340146) (lf 1098997070630109380) (lf 1098997070630109380)) (lf 136905708437720) (lf 900825483422728220))) (node (node (node (lf 13221798021) (lf 8264952087519248678956) (lf 13221798021) (lf 13221798021)) (node (lf 1089970077883973778) (lf 801730904363253796) (lf 1089970077883973778) (lf 1089970077883973778)) (lf 1925283) (lf 3359055)) (node (node (lf 14026907785) (lf 9298276011418640646208) (lf 14026907785) (lf 14026907785)) (node (lf 106115691421873) (lf 6567833613938326896676) (lf 106115691421873) (lf 106115691421873)) (lf 16846282987) (lf 136352529055772)) (node (node (lf 15101075617) (lf 1062972119552196658) (lf 15101075617) (lf 15101075617)) (node (lf 1062963875027648652) (lf 97867943788586) (lf 1062963875027648652) (lf 1062963875027648652)) (lf 9224480056519836713138) (lf 1144037461594194016)) (node (node (lf 94569476931722) (lf 97865930522636) (lf 94569476931722) (lf 94569476931722)) (node (lf 2023635) (lf 15839232108) (lf 2023635) (lf 2023635)) (lf 139105000063164) (lf 1008919572671741980))) (node (node (node (lf 13490004103) (lf 9150539918246993887276) (lf 13490004103) (lf 13490004103)) (node (lf 134702322573477) (lf 93469226237994) (lf 134702322573477) (lf 134702322573477)) (lf 15638241445) (lf 3244397)) (node (node (lf 1220629) (lf 8855392030659290234956) (lf 1220629) (lf 1220629)) (node (lf 117111747322053) (lf 1062939679261130788) (lf 117111747322053) (lf 117111747322053)) (lf 132507057823949) (lf 810742501865848876)) (node (node (lf 8412490009117514285188) (lf 738665109437841416) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 53331750412365) (lf 130853293113386) (lf 53331750412365) (lf 53331750412365)) (lf 136905641205941) (lf 1116979577059786780)) (node (node (lf 103915728511147) (lf 846774596010393614) (lf 103915728511147) (lf 103915728511147)) (lf 16711885013) (lf 3350935) (lf 6346436652957855711262)))) (node (node (node (node (lf 1138823) (lf 9150593953745941037086) (lf 1138823) (lf 1138823)) (node (lf 7449436175) (lf 846767999343181844) (lf 7449436175) (lf 7449436175)) (lf 696397) (lf 3457327)) (node (node (lf 42334217805837) (lf 8855446060660679245876) (lf 42334217805837) (lf 42334217805837)) (node (lf 66524816023605) (lf 127555966599272) (lf 66524816023605) (lf 66524816023605)) (lf 108807456308923179341512744) (lf 3391869)) (node (node (lf 14563844233) (lf 9298276029010826690656) (lf 14563844233) (lf 14563844233)) (node (lf 99135754527527676485877828) (lf 8560081975002093977638) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (lf 9372026984762366017742) (lf 927847087293972544)) (node (node (lf 57727112241161) (lf 103364831576076) (lf 57727112241161) (lf 57727112241161)) (node (lf 15101206729) (lf 130853695766576) (lf 15101206729) (lf 15101206729)) (lf 1144050661371822310) (lf 1135001672419213340))) (node (node (node (lf 2483200005) (lf 7822284270745919422504) (lf 2483200005) (lf 2483200005)) (node (lf 11879686313) (lf 936830091722686484) (lf 11879686313) (lf 11879686313)) (lf 843877) (lf 3440961)) (node (node (lf 927828394254614662) (lf 7822347334334842257472) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 12886466718) (lf 846768000416923684) (lf 12886466718) (lf 12886466718)) (lf 9150666052579048063176) (lf 105564055535644)) (node (node (lf 8191075032088930599054) (lf 122608298524708) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 13893197963) (lf 129753513033766) (lf 13893197963) (lf 13893197963)) (lf 132507192074417) (lf 1008922877850550356)) (node (node (lf 128104447402121) (lf 6567806579146423091212) (lf 128104447402121) (lf 128104447402121)) (node (lf 1098995421161226388) (lf 1540152) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 17114833147) (lf 1008911876090232860))) (node (node (node (lf 11208302727) (lf 8265006130714777223212) (lf 11208302727) (lf 11208302727)) (node (lf 64325255864371) (lf 1044925284241702948) (lf 64325255864371) (lf 64325255864371)) (lf 1876069) (lf 3359063)) (node (node (lf 14027202697) (lf 8265060189303468556360) (lf 14027202697) (lf 14027202697)) (node (lf 106115624304800) (lf 8560081973902582349860) (lf 106115624304800) (lf 106115624304800)) (lf 15772246187) (lf 139651063988252)) (node (node (lf 1368227) (lf 129757338239032) (lf 1368227) (lf 1368227)) (node (lf 1504262754050629646) (lf 1062942977796014122) (lf 1504262754050629646) (lf 1504262754050629646)) (lf 66528305913909) (lf 1144046259834699888)) (node (node (lf 128654337392778) (lf 1062952875548573708) (lf 128654337392778) (lf 128654337392778)) (node (lf 1826967) (lf 15973466222) (lf 1826967) (lf 1826967)) (lf 25636626542) (lf 1117009263874179100))) (node (node (node (lf 1384585) (lf 9298167914032467279916) (lf 1384585) (lf 1384585)) (node (lf 134702859460757) (lf 1044928582776586282) (lf 134702859460757) (lf 134702859460757)) (lf 16443547845) (lf 3441009)) (node (node (lf 14295408787) (lf 8265096221399022469198) (lf 14295408787) (lf 14295408787)) (node (lf 8412670172896167502018) (lf 1062952877159186468) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 139104127590605) (lf 927848737165393964)) (node (node (lf 335911) (lf 8560036922513145774088) (lf 335911) (lf 335911)) (node (lf 62128917192783) (lf 8707664940288851722288) (lf 62128917192783) (lf 62128917192783)) (lf 139104664330421) (lf 864783491727163420)) (node (node (lf 130304007577765) (lf 127552879132686) (lf 130304007577765) (lf 130304007577765)) (lf 1843417) (lf 3326217) (lf 8264916051025648255006)))) (node (node (node (node (lf 1204363) (lf 9298275992726942973982) (lf 1204363) (lf 1204363)) (node (lf 1450033) (lf 93468420816916) (lf 1450033) (lf 1450033)) (lf 630813) (lf 3359031)) (node (node (lf 13758472331) (lf 7527172407557188288576) (lf 13758472331) (lf 13758472331)) (node (lf 21072592938) (lf 1556640) (lf 21072592938) (lf 21072592938)) (lf 136905372803303) (lf 3408255)) (node (node (lf 118757994446996) (lf 950349690724188172) (lf 118757994446996) (lf 118757994446996)) (node (lf 128107668906181) (lf 97867675353126) (lf 128107668906181) (lf 128107668906181)) (lf 1144046262788341966) (lf 1080969474624847936)) (node (node (lf 31338833158153) (lf 10738565132) (lf 31338833158153) (lf 31338833158153)) (node (lf 1745107) (lf 1062947375842525234) (lf 1745107) (lf 1745107)) (lf 13872496543863466164280) (lf 918833285130780700))) (node (node (node (lf 10000343173) (lf 8265096200508301541416) (lf 10000343173) (lf 10000343173)) (node (lf 12953460905) (lf 12751896596) (lf 12953460905) (lf 12953460905)) (lf 1876163) (lf 3547567)) (node (node (lf 10805698697) (lf 9150539929242110165056) (lf 10805698697) (lf 10805698697)) (node (lf 17047216286) (lf 6494019616045590200356) (lf 17047216286) (lf 17047216286)) (lf 9150666052579047833768) (lf 113262784528412)) (node (node (lf 1319071) (lf 1062972118612672548) (lf 1319071) (lf 1319071)) (node (lf 59928820162573) (lf 855780697632538666) (lf 59928820162573) (lf 59928820162573)) (lf 8892402629997261095088) (lf 1144030864524427348)) (node (node (lf 128104984289417) (lf 8707628891700623392780) (lf 128104984289417) (lf 128104984289417)) (node (lf 974871) (lf 1071984262045827128) (lf 974871) (lf 974871)) (lf 17114816747) (lf 1144019866924613660))) (node (node (node (lf 1122313) (lf 9150485875051465343020) (lf 1122313) (lf 1122313)) (node (lf 31339638464533) (lf 765703206855852070) (lf 31339638464533) (lf 31339638464533)) (lf 7852630117) (lf 3375457)) (node (node (lf 936845489046913160) (lf 8265096218100487585864) (lf 936845489046913160) (lf 936845489046913160)) (node (lf 1614019) (lf 801730897383931940) (lf 1614019) (lf 1614019)) (lf 62129722466349) (lf 1008913529518686238)) (node (node (lf 29140078370853) (lf 1728702) (lf 29140078370853) (lf 29140078370853)) (node (lf 131405532717199) (lf 1062952877561839658) (lf 131405532717199) (lf 131405532717199)) (lf 139104933028083) (lf 756691601501437980)) (node (node (lf 59926672416811) (lf 8707908114877520871436) (lf 59926672416811) (lf 59926672416811)) (node (lf 9076798002143725928598) (lf 129756331606096) (lf 9076798002143725928598) (lf 9076798002143725928598)) (lf 140204578824383) (lf 1117015860944044060))) (node (node (node (lf 1006739467) (lf 7379562419573154644020) (lf 1006739467) (lf 1006739467)) (node (lf 7986421811) (lf 1062946279820984368) (lf 7986421811) (lf 7986421811)) (lf 16040927463) (lf 3309941)) (node (node (lf 954862087049461892) (lf 9298167932724164952142) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 8412670172895966150788) (lf 107763145932836) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 9298240007368015970476) (lf 1080971124496269356)) (node (node (lf 1035920284480454790) (lf 801715504221143048) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 62128917192777) (lf 104465416257584) (lf 62128917192777) (lf 62128917192777)) (lf 9150688575524852891828) (lf 1116985074618007580)) (node (node (lf 130303739076749) (lf 765699907515662356) (lf 130303739076749) (lf 130303739076749)) (lf 1827019) (lf 3277077) (lf 8264952079822667284510)))) (node (node (node (node (lf 7158066364012550996100) (lf 8264916056523206393896) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 4362477609) (lf 8707655917696434176020) (lf 4362477609) (lf 4362477609)) (lf 2089183) (lf 3522871)) (node (node (lf 918828891447050372) (lf 8855337980866691924032) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 139101174472885) (lf 1062977066146562152) (lf 139101174472885) (lf 139101174472885)) (lf 132506789388489) (lf 3539327)) (node (node (lf 10671579283) (lf 122608298328076) (lf 10671579283) (lf 10671579283)) (node (lf 8560226109437932765320) (lf 11140530214) (lf 8560226109437932765320) (lf 8560226109437932765320)) (lf 62129856946257) (lf 1080973874818842696)) (node (node (lf 57728186064937) (lf 738667308461096972) (lf 57728186064937) (lf 57728186064937)) (node (lf 1744981) (lf 1071960077353467954) (lf 1744981) (lf 1744981)) (lf 13872496542763149099064) (lf 1080962874132037660))) (node (node (node (lf 11074117765) (lf 9372080988917983051816) (lf 11074117765) (lf 11074117765)) (node (lf 434227) (lf 134150351650836) (lf 434227) (lf 434227)) (lf 1892547) (lf 3342661)) (node (node (lf 14027071631) (lf 9298167925027583557696) (lf 14027071631) (lf 14027071631)) (node (lf 21475369016) (lf 7674611236765148987428) (lf 21475369016) (lf 21475369016)) (lf 7315742763) (lf 123158389325852)) (node (node (lf 15100813471) (lf 116011094638640) (lf 15100813471) (lf 15100813471)) (node (lf 1062963875027697860) (lf 801734195918815274) (lf 1062963875027697860) (lf 1062963875027697860)) (lf 16577896691) (lf 1117015863829921888)) (node (node (lf 1044931881915941000) (lf 846773496364531724) (lf 1044931881915941000) (lf 1044931881915941000)) (node (lf 1777863) (lf 114361961513040) (lf 1777863) (lf 1777863)) (lf 139105067180221) (lf 954875276826345500))) (node (node (node (lf 1188989886728839172) (lf 9298077842039919706156) (lf 1188989886728839172) (lf 1188989886728839172)) (node (lf 11363716797751741530132) (lf 1062940782262845478) (lf 11363716797751741530132) (lf 11363716797751741530132)) (lf 6778560549) (lf 3211625)) (node (node (lf 3422724115) (lf 9371954905720602493000) (lf 3422724115) (lf 3422724115)) (node (lf 46734412161093) (lf 97867541135396) (lf 46734412161093) (lf 46734412161093)) (lf 110016824868412175078228012) (lf 864783498371137576)) (node (node (lf 95119098552453) (lf 1062937482117349384) (lf 95119098552453) (lf 95119098552453)) (node (lf 8781650092566125265038) (lf 114360618450986) (lf 8781650092566125265038) (lf 8781650092566125265038)) (lf 139104933028069) (lf 918821190502694940)) (node (node (lf 26941055082509) (lf 90169483231246) (lf 26941055082509) (lf 26941055082509)) (node (lf 8120967257) (lf 130857722298476) (lf 8120967257) (lf 8120967257)) (lf 1148553160883421374) (lf 1135039055815114780))) (node (node (node (lf 11476770955) (lf 9150449850652492824628) (lf 11476770955) (lf 11476770955)) (node (lf 1396180759429300246) (lf 1062947379332612146) (lf 1396180759429300246) (lf 1396180759429300246)) (lf 16040911015) (lf 3408249)) (node (node (lf 1302679) (lf 9371954912317672259668) (lf 1302679) (lf 1302679)) (node (lf 13490512007) (lf 9003074047650059616292) (lf 13490512007) (lf 13490512007)) (lf 69826572574799) (lf 1144021519279570988)) (node (node (lf 26940786663461) (lf 6272559594774731063308) (lf 26940786663461) (lf 26940786663461)) (node (lf 14027448521) (lf 11811618864) (lf 14027448521) (lf 14027448521)) (lf 8523817079) (lf 864785690750451740)) (node (node (lf 3288686631) (lf 6272631656766815633428) (lf 3288686631) (lf 3288686631)) (lf 2056395) (lf 3359007) (lf 9150449838557864919070))))))
set_option maxRecDepth 524288 in
private def p18221 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x4bc08f812119662fd2664c57f0b3a332433e4cf5881a213c679c41b07de33c60a2842899df107c2868ced855e1772675c28b0b021672674ccb30235339e1f48cda99cb05d40b78b1a8c8f108428680ad0bb20f441af46418c8e1902671c09b003d3206161862d0c5e1a5434185ff0d0204ac1db859c90ab122424688548577320415d4ce1828a12e21d5c3e70755337e143822b058533762c385a699b715bc64e4c0f82a2303a66cc0710722036a0d1c1a312d501ee1f9807101ba036c03d809f008200f418e83d30229191e34a8646997b106c09d8cbc98db05bc665827f194218b21d5c397075530d61d983b104fd0e9e1cb83a697db0e5c61a467398da2fb2338c6730ce131161e18c4499af13a42e14cd5880a170c41284e90665334e2c484970b450eae2b083aa99a303fc2108137025e046c08b80a501da32ca667c293199533360b7827e9997087c1614215842a1a6c307c6730c1d32761cb8c9c99931a5434985cc998f156c2264bf397e604aa662c3e9022d206620f8818998715fc62f4cc1825630f41614cbf883632f61f78428997730ec1604cb987d2321265bc069022532d60388492993f106c64f4cb380d2018400f4cb184760b4a657c27d195b0a64655c61919531a443114ca18d2a185a648c5990bc3178430b4c4398d219f2327c6950c9e0ee2410c58b0b1a113240fc41b071a0fac21246358c6e18d240dc69b0c9719cc32547e789d20e2c1a1476b8ed632843f3840d028e207a40cc5af0bb51f9e40c882110360a246218c410fcd310e6508c431921329e14482be99431dac6508c431946207a5f5c581050a2faa652c29f05a5328e20d8428994310341f7881e993f0e4c2154c9d81ea0eaa64dc3e11933121c2ce4c97815a2fea64ac07d003d0d7e1c2835e991f1274226882589c216cc2e1481d88ce059240cc81902861dac40e83f50b4e0f3418b840d103d109e1c484269033310c40f8819191e209409d811d0fcd310e206876a90331dac40d8a8b050220646218a948c371a0c30d4c938b121614226411d810204746314c3f987e04aa648c13b103d317662e8c62987730ec3494c8f903a32362c38c8b87ea169a644c41f055a04c420185da990f16dc2da844c8a8f0e6c2da8546990b0e5c1d543a785ce0e9a641c37d064e0d02640c6330c0e04b263fc397074d196632d865898fb038c1204c49893a312263dc5ff0d2a31e631682c098ef08fc5d04c7584460b0a639c587083e155c2af85af18e52e7611f8b9c98e71764638c5070a121132411c3f5022d20763b5881d0ac210644114c6188363182637c121014a04ba30fc6370c3d31b632c865b0c6531ae1f884a70b5531a634a869298cf129c29d4c6589d2171a631c5830b9931861f3842898bf173462ec6930d2a18b415f4c5b8a02173a62cc0fb047e0a6431186910c0204aa62bc2230581315617e83228d1f1a443474c53847e0a62626c3f51899314615485630549313e3488696989b04e407f8116989711dc2ec4c498b0e107c24b844d0b6e141c2ec4c478aae157c22646078cb6181a621cc43188e03d440ec4131039311e1fa8117188b0f542d34c438ac60aa2620c081187f0afc61ec5ff18771a543164c39883e161c2ed44fb883613ea61bc5870ad20f9c2d3415b824204c2019c03302b530d617383a8890701fc6074481890612041eb4179829e120c0bc4c33807a027a618c3d3063930a623184b0839b054403f81eb039919b623e8c2889f3170423484f88c17022420244c5898a0722134c15301c609a412345f78bee19b430542e585aa0ce4172463d8caa18f226fc4bf09bd30be17f801e985b01e40494c2b85aa0e841714bfd88c612ca33cc045074a03da0bcc05502f1179e0228bfc8b5b179c33c45a58b4a0f042d64c2980a205ea2f0c6950cf9000e2f0800288bb0b5422e83a105c9309e0a6804304d605aa33bc3ff068517962f2867685ef0b5c17b4c2580aa0f5a33ac477096518ee31d866d0ce9178e06f863b0bc617dc0744c23829a00fc0f98162984301440bb4c1f82e605d4007843b039d307600880f6981b0534606466b8bce19aa60dc14d008e11cc0b44c11829a304260cc2d7008e11cc17945f985ae011c23982f48bcb17942fc4c1786560d0a60ac4df0cd3024c2f9c6690caa17ca33dc14d008e11cc0b346678cce182633d86089827133c04581cc848f15041234c1188e21504123800902d5303e26581ca981b09041218009086a05aa27dc3e3084d13de27b843309f5302e34a85fe981311ac2e14c078772180c3418650980b20842458856980706f40dc8467095d300604584048d0b1a04341862e8c8b1a1433986448973106c1f5838f084d12de25c8431096d25a60c5817f12d12ffe20d831787da10a218ac317062a0f5a48fc4cb0a25247648e891f07ad0c96090801e863f0c941df831e97fb0b5c1d2846f05ed132626484c7080912561f9811889270fcc08d442f892a10bc2494bfb883a0bf4193837906b52fe6193833e97ef151412345178996073a28ac517087614525fac3f502352fce2e6811d8c0e196c34e4113823a0f0c0894bf1897e136a5f7c463095d2fb614782be89c7138c277844c97d708fc13e4be987a20f0403a832084bf08fc12f408181f604aa03ec07d010210125f3c4470866010c0b54be581c609125f1c14902b5) (ReplayFast.packedGroup 6 0x156627285589a2313a41c5853a9a1f0f5408b4d0d895233e240fc3f5103d342e17d834a9a130fd425485aa9a0f01440bd4a898b262a22682c48d19d5340e67783d50b552fe61bd8bf899f701bc0894cf78b5e33d62c385d899e3128c2264cef87ea0462676c3d50235339607f811a99b70f8c651438d87d60e342164ccb85ba152463f4c8f8696206c2e94c7d89521692636c57f18d931be325860498db13fc2e94c5189c60ca419f4c0f810a303a625c5050ba10d5e26483570665312666982bb0b89310e1958340987300ec1784c1f81c204ba4b4c103003d1a562bf85cc8af70ac409a45758af610d42ba40e582060392348c47f02f510961f184248d1b011c239816a8d1716bc2ec46838bfe1762340c04505e51996193835a8cc700dc01d83a88cb70bb463f4647892e323a298c3e90a610b161fa82c48bc7191c677445f849e178a12fc28104bd0d7e20e835e8067117c019465582a2307a262c15109890b9622c82e48c6f06244b442e185aa0b82171c2d505c505660a481588c5318dc31446178cb6185a31cc68d0c71194e346866487731a0c1dc46518d061a0230ac6910c29188634a86208c5718ac331463f8c5618fa2f6c6550bd9000e3458002877319441dc46178ca60ee21d3c3e5074d109e20f86168837106c2134c2187e633920adc42102b5304e0a98c7c8853107c214445d80621172336c14f0cd930460a78c2089070544241424782a6091a5fbc26718212f960a98bf68a2f054428b416b829a05aa0b4c14d02d10bbe16b82ee85eb0b5c17a40e5873a03920b2c14d02c9059e0a6816682c705340b1417b829e05ea0e3c151038d10ae20d842a884b106c2124177829e05da0bac14f02e905ce0a78172875f0e5c1d743a9872e0ea21d6c39707590cce16d833285e30b5c17842f385ae0bca1adc41d06b510b620d842c860b0b6418241cf82a2073a0e4c1510391072e0a881ca86bb10741ae4359883a0d621b0c41d06c1176620f85d88bbb107c2ee424582a60912120c1530481090e0a9824296eb054c5f24135884204d2097c421025d04c621081308267108409945db883e176a2efc41f0bbd2c9e2d78c388a8f162c2a3493f82a2304a42dc0fd0229207e2d385a519a61614647481d87e2190e25385a28c83310c2cc46178b1a312a2ffc56b0ab631c22acc4e1104114c608b811b01de32ca297c42118dd0f660388112876705bc59142c58b0e169c2d585591891029605280a9003d0a4e18f831d08c611ec258422b8d2a17fc040421f8b02166210ac21519ea1dac10f83d907ea0fbc1f984b7081a21b44358293091208ac162862d0c5e1a5434185ff0d0216741db812b150e04dc3f7423d829a207210fccf50ed6085429783b30b0e14c410f8287047a2dd21d9c52f083e33d43b5840d07660a4c678886c876733d410a852f081a107c3208cf10ed608ac4368489058a18bc34186810c5a1a542ff886d0766185c3f743b3876604aa30bc0ff026e32d430b4641842a14bc206841f19e221aa30bc86d0ed621ac244885307c233aa297ccf50ed6103430b83f507de0fcc297461799ea1dac143840d0c2e190443846178ed633d410a840d0c2e19060a28ca28c2f21ac11582bd0d2618b21d9c3b3190116ce61d82bc857716cc2d8844c842b0aec1fa82148a571a0c321421585760854295881f081a185a295c76b19ea0aec29582148c2f1bc43798cfa8a5716bc2c3841f0bb230e42988617055e03fc1eb85c70a56087c49f46178b5e161c20f85d90a1a142416c8305002633ea298cc510b4d085667a876b050e103410a8d0510e1085667a840d042a1dac68287ef0b0603ec636421599ea0aec2068cbd026e1bcc3788cf710c221c407f876b043e14144388421056204d42c1816f014208542e942bb85760fcc3b58cf5057614c420685af07820ef42ec850d09fa0f641f783e910a621b437886f310ca218424682fb0c2e216c1b282df0696190418746178b5e2c9a298c3f307de1034297cd0310a50aee67a876b0a5e14c430b840d103e0aec149886c8577207c3f785af083e0aec676461799ea1dac65e840d10da0a4c2c0816f199618b434a861704f608fc4238cdb08262192672c0ff026e01c408a45318ed6207c298857d881a21b2298c293081a330c438452f881a341c20f852f19e2214a297cd07083e33c468385af083e1dac67a840d10da0a4c1f0852f0fde0aec2ec857d010203ec30186830ca233bc43082fb07710aee2868861043e028c15d452f8ed621b424685af01fe14bc2c681370c8e14c4684886106ca216a298c76b10da0a4c20f81370a62087c672452f8b5e03fc20f876b0bb2143410f81370a5d34262d784e918ca170c1528ce984de045a672c0ff0de61bc43b5817502de3394097811f024233a2672c0c1161514c63788ce50ed514be65188610b5e1bcc378841f0ed61764284817502de14c4297836510b62c9e2748c650b860a944a0c55d0ada31c2298c52d0a622c3a297c9410a5e2c9a683c76b19ea1034683885710b20a4c6614d078ed633d46818d0588360e4c2124d0390da21c424683e105263322680c28719951a4e34a869318b533fe2b185a692832504586817907ad313e2c18c530b9a188e627862299fb0ecc1d88bf2862f106c0a2831699f70fd42c38c730b4d33e62b185a499ef04dc07f8421015a)) (q (ReplayFast.packedGroup 6 0x107c6c5492f853e1722237c46f125d35be07f8d6e91c7014c4714b9980722e620a4c085038d00ce0a4803285cb00b417243e387c60ea2651c3ef194535260a08d489a8709c46a14d99851231026cbc4ff0b9d360e3138ca90c0e1a5c6c14d95828e336a2c5c58d0b16321c63885dc86af0dac6854087880a021c1ab4d93826e03fc08d852f1965362e1cc82d907ea161c1eb49b186fe26c21f2c2d705b210fc21b83e51b1517262b185c89b2310fc21b84b5031e12c26c7c06f096536361e6840494170b6c22282d9087e0e0c50543eb85ae0b6421f843707d60e3c6c5c31b063a01cc2584d898a962f72377c6ef0dfe13fc37b4d8784620a741694d858b0e09ea6b8c387136128ce16b8449086e0fa41d48c7f01ea15ca505c51106b125be5018a330496282a31bc51106c106c60d88166832735c439e418f872226c20c1c18f030618dc559819312dd0c8616b82d907e60c826abcd570925360e2e683b7025536061508d7f84620b4a69dc38b15e134ae1258cf1975a2d3c0f08b34975b074c0ed8b7c95e30b5c16d8d3a93630b5c16c807107e60c724aac38512a925ce4de89c903ae26c24aac2db05b234aa0c1c18f12e62b3c0c18b0e8e53158c64644f3973e2eb41258af089871ca439182df0e710cbe053832f06b5130626084f309861762497c3a505e924b624c8cf0898f11dc263844c88530fbc214491d838e0724003891c923724b448d443b8876072a48ec43302cd0f2e03f81c6877b24bc1e583cd079e0ef44aa891c9afb24f40f1894e9af711f40ba4b9788ce06d401c816692a706bc5cb492d925a07944a94d79887613d24aac1e512a911fe23f81749aef01440b94d75897a1372602c04f02ed2f8e0278172972f013c5cac47d02ed1a963528cb2835706ac5c1c04f15b311fc0bb4a2f891208841458b7a84f70fd42d5427984f60edc13c4027804e2f8a503c02b17c5106e1f7814508350d3617d836b0699238e1ea86910bb123565038a2f15c609445ca48d191aa23441b588e2944b095c1268ac6940f281c512825715b1281e125824d140d2b2e5658257049a2b6a565cae704a22e5a466c3751199233e1b4836d119d23361b78377119923561b3837111a9130626084f293fb27f452a82571515142e1f3856118fd0c06285830106b100ee18c846500760bd2234c46108d2168a041c0e10106007a4b6c3dd0845166e2c0848d0b3504561f4806901e604524b2c9bf159607945c149638d86121c359487388d611bc2e4418f831e06540c581a112c5063e0c7819b030a25b20c7c18f12c921563b58855180a21ca5abcbed0bb9206640c8143059d2af65ab8abd1366076c4d04abd83ba2af25abc9cf15de07645ab4d738032003404f4d718e82121c38e4d6f827204c2651c147194535b62388164957b079455e4d6b89960732604cb7316fe093c126824b172228846a18ad495ff15ac6048c7e9033050c40c4add829a05445624ad383862b72561cac315fe075c5694d6995aa269c0f18b009033206415085af0bba2fb46b3c1c314e935961258a549ac7087459b4bed8996072256bc16f163d063e0c78aaa90332b5c150881917da0f541e082d1151609d41458a5b0ed606ac08d4b27847e212a56ec219156d2b5e593829f17da20641e08ca3150b2b7456b4a4d950a092c5264b998362058a56ec23f081a1e823fcc23f0ff12b5e11f8890852b0a546a34a2394462b5c5b781d315b52b5e0eb81db158d28a600b80f694472d0c59981e11571280e5118a2915ba096c5014a2984b2095c5144a239732288c12e8ad697db0a7c5f68a809ac311b40b24619807a03da14ac61919520a52683c47f1a0d357e0e18b589abb13942b585c29ab70ab40524bf38086011c1d445ff81f616045f943258bfe0c9429c4889881610244444bed848615142a185da820b0f4c082835b065e007a341c3e517d9010601e80410751156628282fb191d02966a880a4864b16bc2ac8682814b02946a8813502660414192406380d6018c00f41f7807e07da6acc0850a2d355e1e183d306410c0e19f83ff19ad02ae18180ab06b5355622185769aa703ec30fcc630c3e2faa6a8c11f020604c26a7c39101b9039608f80e48c3b03ec6a3861d0c0e04a26a6c0170395016602c85ed0cc125a608289689a9708fc6568d4691e7140c4794d4999460f041e18c889a3f347c2ce4389871210aa6a3c0fb17d5351622184f48be318242f84d4380863506238816a88f711ec23c83d69a6b118c69a4a7b94f62a4a0fbc46d03ee05aa69fc421083e0ada69ec54d0c8132ae00381ca94f729ec1298a4a8c3f187c34f427d847e160c6298cab04f919063208c6297f313a45fc4d3b89d20cfa69cc47d02f534de04086070d3a316a69ac4610b9134ce1bb88589a6305b40de4d2f80760bda696c2db080934ae28683589a53321c2ec422b8456195a693c03f02d5129624d84a50899349625685aa9a47064c5bf4d21990a31fc2e180f305e711ac179434b890e0f842bf82fb09fe0d2c18986489a3b0c141eb477f9a3a32fc3bf4d178c920d2a189c52b07720c4c07c8d169a3f185c3434d1d828a1dfa1a8c1290c0a140c32583509a370cac1a24d198ac2207a427c06f02311dfe427840d0efd345e02b811a9a2b14bc29844e389c60aec2e1421f850a087a032c065020233ba689c50d0bb1) (ReplayFast.packedGroup 6 0x36fc45a84130f5d03560948dbf0836187c053887b0e261c541ed80fb050a0354192827d118103566df81290836029c14985951061029e6df8dcd06860c2430f8293025236fc42d8cfb01e6103435886af01aa0df419380ab003e025c05340d587c21ec43c987ab01f61604243828505f6347a053c0a701a911be2c88dc9060e12dc1f08d050f621e4c2c082850d0e0ddc5da861706fa0bec3d543439b7e0a4c24d8309881a0c246df8129071608e406d80a10c3e18743c9430987b604a41c58af109d2187c14983071b7e044c18483470686011423783f907ee0ffc200832706563352184c3e1013a026c20687931a0a1dbc3bf816302ae0a4433e80fb0b02259c57183090c9d187e6df83db0252106c6fa87af09f7339c18f431386b622c2174cde90d2d0a4e189812909f60e1c14982e8862704a4149841b1b7e0c4c6fa831f882622d2189c3db0252106c6df8c51080e1eba174c3f300e2044c65a83d301fa0c7417480f6852704a420d8dbf07b616441f4831309f601c46b88387074e0b9c149831f0e26174620686ae86270fa4094838b062613ee6df812908361e9c44e431380e20b9c6188cb4825336fc3d484fb07c204a445383ef0852327c21688ad11520d8c1c1857f11460bec27f83131a2d04a609483ef09f610a430f842c82531ea40948dbf1be113ee6df8d5307de327c25c842d113e225c1c1889901f631ba187c3c902023252094c7a91b7e0f6c1f48dcb0ba204a44538429193e13ec14288ad11520d8c1c1830f11461a646cb41298ba20fa4094842909f6187e1b18383082e1eda293c285193504a630f87a90ba20f6c6df8dcb07d222ec1b98285061e180c337858107c2121c2ce867d194203ec094827f040a0844293461f8f520f6c6df8dcb193e03ec450861f118122866df87a907b617441f083071b960fa42d78d210a9232422e8cdbf1aa610a464f84b909f6228444f83630706174444c47b79b7e379c3db834b0f55372e1f48ce710f610a464f84b909f6220c43e887706c60e0c1a588789aa736fc3d48dd11182372c6a9887a8f4f10343d34dd19b7e1ea444e81271ba20f6a3d4c4091b7e1ea26fbc54718e137d61ed8ce71be736fc6e647a9881a1ea26e6c40d1b9933b61e08cec9a0b34143b74dcb87b6339c6df8dcb081a229c6f8c40f116937be2448cea999b16041458ccc9b970f6c6df8c51081e1ea2628cce70f5925062d78c648bc716bc45589410bb112962d785e289370c1c6e5407380e608bc6db431f870e01cc1d382e70ab60c7c24d8c510949162e2c585da9bdb0c9c0554deb86ee0dd444b4de999520a6a192c5af04720c926f3cdbf193e1ec26f2ca5502fe29826f1c0e3008603da6f0c09901a517866a385e11935377e022846e9bbb079453b432587160c9466b4ddb88e60bd26eac21b0f21174605185d09ba7034c06e837f015d01061f980f30081374666583d5196936de1c38db6915716bc66b45958b02165468243db9b320f6c6e8841b1156105c3da4dd19b320f6c45f8dcf881a1ed21edc41907b6106c6e745958cfa0a2c6ea43db9b3237446e98415114a0fbc2a583db0972225c64f88a9090e03ec2c085950cfa193c17d88a3070610b26ecc15d1b79375e14584890b0233ac33e8dd5994233326e9ccdb1ba1333607d8ccc9ba310646e7c40b1b9d0d461b682fb01460d426e7cd990f5d19961be86649b9b101c3d64dcb8b2212dc5518dc9890e12344194dc780de08e406e4dc589a625cc0ee81e31669370e1c8831c9a0b0f846824dc1871603726dfc289151536f6037822f023636ee0df81b9020234e26dcc06d01e2044a660c0fb19811f1e030809901b1198e0b78a60875f036c1c287c685d70bb41d7404987160362020c2eb0cc601045f9804898f731ec0954d0b86ca342a6dbc09d01b91a163428c9a876b0e3c27d430f890e0f84328830f076a326a235c2b9054e2a52177c46b05dd332e2d78c2f855e176a2cbc2351a9d0bf617e837f0b2d10961c084248b3f0a3c661452b85b230ba187c6510a56167c665830e8b33160414485988a4f121c1b9852698df0da4051812918de0d3a1a9c0dd06a6034a5c5c43f0892163c5c54db5886e10fc2574db3837219b40df4637887e0b6422282db0c6d36c621c8441029e053425781ba9a9f01c46a74daf808605a26d6c0431b4936ae25b8a869b5305cc0ba805309011a4e349867c8117022c0e74d45886a35125f7c1bf037211f45f7423384660b4a027c1bb009e06fa513c24b144d369e1ed83e111ad34f61428d3c9b4b11b40b54da388e205a269ec57f1a7936862d785c69b3f10c40bd4d9d85fa0cba027c04f02f532461428c909aab10cc6aa4273829a09ca338c1c3053518c61118503057a149c33886308627121c189434f8a060d3a6cdc2fb1b3536460e5843302d52e2e16c839907ad026604a8099003d216e1f480ef10b52cee5d98bbb0672272a561cac3167607840e98b6296772e2c0ed8b3a9a1f0f04687481b85be12345e8432180e23644190459786460c7423282f680bf1ae435d801e80bb03d467d400180ba000402f43b18b2e0ec42cf45d18afe13fc2e8881b069d32462c08c911a8d366e2bf84ff191d0f0e11482bc877f0e0c21683bf07860d6c64cc401025d166e145859a852b08fc14a43dd87ba3262468c8cd11a1233e1b788ce9b17))) (q (q (ReplayFast.packedGroup 6 0x317634b8ca90ce131461fa807100de32cc2d585a7073a118c23d84b2822f04dc08940bb81fe04dc29780bb196503e607c811696330ac4546468795c22c640bf8b7684e311c4138445588aa1a1a249c075092503b607e80ed1045310e1448c5c987f30fc5224ab783ba2ada61fca6303b2263261dc0ff055d0c3e07e830e9863317c1db8c3e816b032405a812e983f03fc08d8d930172307a604c1b304792ed613d846319192bbe1408c4095cb0fd46924453804a114c18683a105c6029e0538490950b07b45cc4a7b88b607945034a53835a2e5201bc2ad027203fc6b78037026928fe4ab8da9164928ae5d882c716fd192614082be8b9313ac2e443b9877219224d8c28918e923ae62d88158d3e18d462b48098c6a31d223cc5c50b4a169c23c82ba8acb30ec631422b84561592403c1c30ff308fc5a343db87b631e23f9c281198111862b384610b49177e2c385de8f57119417a463b874230ac31d85528d4707440e3468384a20954529434789da0d1a0bcc17902ee014c1eb451f8a3e35d2326ca95152e0b1c53c45e5827e12e2295c4650969019e1f9852b003e019c18e4597855a20622b9c0ad070a23522aac0ff0236364c05dc0bb05cf047c097404180e20fcc1738683070e010418e80ef0a56025c62144df83b6137a291c0df074214f407485e50aa9112e225825704a22e6a225ca35049628aa1b0c32d06c10c86291852517bd07e60708122830708c40a18071092603f40fc810108960c8404c87ab0226060c6e980071b0e03da225c14300e2044c24980fd03060fcc6ec8dbd02be03da1dac407069f102417bc40d0f7d07e60c1814300e208c46db84390882002c31482f700e20fcc2498d5707a6370c25841838462050c038834f0306336405083b502261eac07a8597089607e4150861d08161b62225c40d0d5507e62258151029a10e40a981f909d615cc53d4597881a1b121dac2310286060c66c80a100e20d3c1da873f02261eac07a86d50c3a1c0a0c1c07104620d3c3148143076a165c0c14629829a053c0dc4183829a053c22084390dc612c40c14597869e01c4118814d029e110421c81b90962060c20686a2869f050c1da8071046236dc1a7818f064226c402e84930f5603e4314840d0b2d18a63a087051a961b5a2cbc6a10d6a1b0c63786b6869f050c038885b069e026420ac10119690e3e20b841911d50d3e4e78071028608c406e837f071e034c05085971b6e124c08987ab01f203d41a78629082a18743cf879718de1e6220ac40d0c9a352c20a88868c9b242c47b8c6f11d518a6096860119522a1414c434f8fe6201c40488150ff20d3c14c86290c991fce5728a3f082a1fca572c811081a1da251fc2850b0208fc6574a05856e0b424e7c1431b010f660a183d887830ab409c8a96809b04e407f8587191100de64483c10236045c0268037010526fe01c89a188ce05a24b3ccfb00de309c0dc4965873a0e5c07b494999f601bc61381be920b150412148d581fe14bc09780db023e32ca458cd5d198e170a138c2711b5d1ede04281ce86871edc1a148ad87d23272454c23f05062c4a453c28302de08fc5894325864a2522451c3df08450c4e2c48585089a311c18948a18a1a33da44fc26103d21abc12280171b2122760f481c691332b24572818b1559225e502825515d11ede3db896503be273a3dbc1e503c226fa1a1caef0686259213fc58304fd133626681c88f5703fc09c84928b930a8c2e447a999761a523d3c5af0b851c3e51f8bbd04ae2c121dfc0ad077d1b7e1e9812e8d5f002400381e90396110c12246a58046114419c8687861a0b82337c2410486004421e817a8cb703ec63d464f99a2047c6c946458b0e342230fcc731155159667e842286d315941f3865a869f0da41a743bf827e0efa2cdc3e10b35185e1ef8da68117133c04545cf86d20d2a2cac6a30d4915661248c0889cf0d942ac41058206041224ec32909a1126e2b083a688df139c29d43db98d2173a1ccc28118b90d0e0f189a0867716242d5432b88ce0c9e021816a85d73504175816a864b0e741cd824485870a1c161431f8816101c4824313893a1692188c37f1b390c261cc8d2c85f3086c1604293958a2c040ee89a684e70e6c2bb412982a609ca053c6390cbd015e2c883db1b7e04a420d8293060e187c053805700de0c4438a871310f620c4246829105f20c2408487af063e01bc298832b0fce36aa184c41b10620a443d7831f083620c424683e9190a0ea42a482dd06120bec45883270fce126a17cc06f083620c4148848d0e261c5402b8097018e02c43d78cb3082622d41f480ef190a0ea42a482dd06760c2417c82fb06250c466f980a700de187c14983db025236fc188834302120c9420680fb08dd0d0e6df812907b60a4c30f80a700de0c441f48069022e32141d480f901fa368c12382d706861034237434387161f9c193832b06850c462ca810906211656034806f013a058c05880c7012e0fa408b8c8507520f4c07e824705ae0cec1ad834399661c04387836b11a90c961838591071613a43f38af1068e0c9c195853105da110438086df0e1e12d4246829106d62ed2188c097081a1ac4357853086130f841d88645062103560ab8afc814f0a4c094841b1b7e029c06a88bb0c3e21ec2c082850bc109f61be8dec81ab029c06a81290836) (ReplayFast.packedGroup 6 0x19442c180ff073e1df413e882318421e34293878084fb03fc297827d022a117a13ecc5b0d36192c28086a70d5225a413e8cb50f0109f635386a90812101c3c1878706ae03bc3c2827d003d115637884090dd90e7e673845e816b115467980290f121e2c07f852f0d4e1aa405a85310f0d02d635386a9071611943be84570f1a1e4407f84e9073e11bc3bf823b11aa14ec05a8cd70a7202b423184770aee110c28c446f8a9e15fc1ef828f0c81119607f84e90d4e1aa405a85c30ade117e2038786816b0e2c27483ff080616c43f3833f016a14ec29c8465098d115e07f838b09d21a9c35484570ac6335c1ff84030b621f9c32380b51a21115e3be84570ed60a0c0b783f5035205d458f4457847212a429d445599e61e24204878288a70514214445182762ffa217c18116f50f6e222850f0dd21bbc27943d5890e2a82191c50107b50b7e003816a80530b7c0a28028860f0a24660402986160c1c20d802910bd0b7e437840d0f1d00a666d886905be00a454d430b89720c2a18dca4d14f90c3607f82b102610c2e214885919461dfc5ff8c4310ad0c262c184e6805300a461c811285eb0e0c21542f1969a2dec0ff8201163a341c4f442e597e63502171cd3509650b7625382dc85c3026c3d542dd87ea09ec1e885a506360c8c2b0855f1a5d0b562c18c530c46174a133ca5d033229020d4c589092e16aa0d2c1a516f22c6c0bf8ae2834b06945668187156106960c081911619052e1ea8be900ea179c24a4123847603a609e82d081bf34cc43a40b1828632c2053c49f08dd016e58e81951615012e0b78283047e00fc5894047807a307201fc41f08fe36a41fd8cf4806308fc58a8243182630342a08a0f155e09745904029808a0bc2012c50b0ac221cc6244023964e008665682788007006400e8123061100060e18a67000229ac22c8023060e008452181d1000629a4012816302ca00e42338d56800729a40be800114d6116401183070042290c26981d1004a00a40018c09150a06945398a6f12ba295c2c98475014e1244229898b0cbe27dc01f80e880530084521800114d611640118307004a05f426981d11976298c659803f198e29cc693846714de14942c9842f0cbe18e401489f700b601d44ae4029806230aa012c0b104d600c44fb40018042290c0e88473008e19ec0b58a67000225740d3802514ad000653380211486011c0e8800114e6331c53440018042290c0e8867b02fa008c183802914ae06940d48a6314de14942c9842f0cc217b400040298042290c02381d108e605ac012c27514ca098453440238042290c01280df034a295c533802314d6011c0e8847302d600a445682f48053099c13a8a64804700940108a4301be06cc53781a514ae11d4025845102fa134c534895d061a00a416e8a6703a202c40018a730226164c02180230922262c32f80e98c72016a058c26b04da27dc53980b11855037e0108a4303a2037c021816304d629a206fc04b022502c61368a7307420984532845f14cd009602580211486134c0e88cbb196600fc534802502c609ac089402583a2008452184d3197632cc01f8a6314d2331c5398457009625740be8025184e09ac233847314de29ac186852500b618f43308aa5085d016e014830d05c611541cf833501ee005c619402583a2008452184d3197632cc01f8a69198e29cc22b804b12ba27dc012805b14d630646ed839f05d609241308a6514ce037c29e80e90bf609d42d68a570aa606a466a405b804a05f40e880211486134c65d8cb3007e29a46638a730742016c31f85ef14ce117c0008a65061a098453784671a4d016e01281d10042290c2698cbb196600fc5348cc714e6115c615845d061a1364537846702d60924130852314c9012e0108a4309a607445cb8a6f08a2012c65d8a63196629a402d81a714ae081405889dc80b7074401c8cc714e632ec6598b9714de19ec0b18a6b049209841358a6513ee299c29e80310b2618ec18580c714d9012e0108a4303a2134c5cc81b108e211cc5398a6b018a2a0c4c5826104d60b92010c1db14e9000e0e88d6d1a8611c46a08d2702fa0084023803905c232ec4af8c09034a123c53889f915322a2452f814b00f20b54025805b0bd2000c06f8bf714fd123e0ee8a6b14de295c18686a5009618fc2f7805a85c305f40e88cb3132a26444ad8c09034a11644c98989061a11d4025805b0bd617bc31c862b05c2135c2474a839a0a263a172c9f714ca299c1d0802d08be0b924afc95f03ba25720d8c0390361016653481d91495008e0e88d43184e09ac227846d03a2302401180431506058c0be81a5014e077454f8a8914be11d402580590921029e5388a6f14d6295c352830d08ea029a544ca9f061a2a62541c1d1008633f45448d0508da059c0d98a83151e164c5494a89984e119c2368a8899fb07440ee8cfd14e6309c2338a6f154b164c5334a89954a2a2454f4d05952233f60ee8a6899ab164c5374cd199a2262c0e9898699a3077c0ea8a4297cb09845f24cc784da350265dccbb03c607745314cbb94e2075453b4cb3931a26540eb898a97eb01bc5fa4caf828a015a64ec13b19b5325611b806f01a50fb61a6864b0d361a520a0c3ed028210b2648c13708d532260a28cda990b0fd4327442b828a10aa2b4c569115931ee1fa8d9298f300e40894c6f8b9a)) (q (ReplayFast.packedGroup 6 0xf565568aab033e2aca1e0c17f030a10ba1dcc16502c610cc655402788b6009a1c6c121038d0d364ea8bd703ca2bea17dc16f0ed9097e1fa813919c904fe07b801f020214c2091c3db02461b1c1ed812305f610343a04123827e0e34091825f069a1b0c1dc840b0d950ee61b783b90cae228a1dccc0b18d231b4367859701021a820c7c41f031d0d36206825f84be0bee651813e84bf1afc2398123027e0bec3a4825f0e5e339c627870485f71cf41c68445003210fc00a85970dae144c0578503014627ca12fc4130d7d063e2cb83c0824704fc1c6818f04be0f5435982fb06d6048c367857f0a0a323a091c18f0d660f7c2c081230d42028c07d82fb07720d321eac40d04bf04fc0c7825f071a1afc38e82fb07c20f5436b80fb0b020e340518c0702590fae0a182d087ab08ec0a183d5055a0b421eac581031e1c7416b87491896139c34b8725195234ec1a384190ce200a21d8c2ad1add097e09f8147193d04fe09f818f027e097c2068d7108121ad212fc3db091a04fc1f5825f1b321b5c1d4c137071303fc65a425f827e0f6c18f8ce10e8104fe1ed813f04be1d0418fc40d0d8d097e246831f07120b5c1f48ce7075231fc073854907620f7c2cc867f0c2a103412f86ac87630c7c1c482d707d231fc2a483a901ce339c1ed848d08ea04fc0c98705051e0ec433f861504bd0e2609f83890e5e003400e8019002a11ba1c4c413080e04fc35f431f827e0f6c1b68389063e1d021c4c449086e04fc1ed847506da15c46da838903261d146c4872e87130db420584070e690db61ed8a32827f0f6c23a848d071a04fc1c4848f14660db436384130e650db6247836d0e42104438d436d890e0db414486308713123c519874d08221cc209fc3db08ea0e3409f871f0e9e1d2c2bf841b097104fe24683db071a04fc3a888151b2d04fe2228475087e143c1ed8db5071a04fc1c484ff028a32bc1ea86d2871332bc36e413f888a11d421f850f07b636d41c682d7097a1c8c2438bd1027e0e2466d84c2898f03fc5c544bd89fe04fc55444b989ce1c9a24fcb0113b207645b2447588ea0e4e1c9842a88eb11d4359840d0e3911d623a8409071a11d41b5840b093e103435a449f888a00640e782d71a760e2c1a382a90052070c5aa4475893e11d43924347871602741a3449f882e1afa246ccf3091a1c5224ac13719c912462bf84e6891f107c2d78cbd0005123620686b082470ab4091430b8616280c1278253112d0f6e18b83db0d7e106420984548917161c61744758d7e0e2c578847388321d121cfc137073d0f6e205840d080e0f6a237c40d00bd119607f8d8a88bf0b5c39c850b0ea9115616b87450a161cba1edc2d7001a007400c801500be142c365438d871a1cac0a2838d197e1caa1e0c5af00050e3620686b68617280c4b7824d04a22ba2178c1b5137d0b8e25e845b09b6199c01342d5808609ac0b1427d83d209846c841a581ea3312012c02505ae142a0a0c23f150100961f3802481bf13b429c4031829a2bca011cacb146100863b5813d01fe09f42dc80df047600841fa811b05a601a45f18023034a00c40a68140834b1dac21b8167028305bc55a80a983222c42018cc850555008e56b876a8043037c11d827d027a1dac0d2816f00420e340c78c2119b2353c0548d77007a104417180ff0a5e01c42dc801f0556216c0188844804304f413e81a50ed605040b78023061605bc16a823f00410b5642083e119920f0442641a581be08ec13e80ff027a14bc0e3876b196a05bc16a81a505e20c2e246830b0816214a178c0ff196a1bec37c88570c9e15cc1f7886310da0dac204885d07162c6c6bb88d485ab0a2c20c878c834b06945a68b7b05e2080c5db41a59af62c7a06fc0ff027a14bc0e380df196a12dc42a876b034a35dc23f8b6117b6083c4f741a582de2cb20a0c28b0506212a06fc27d0b7204f407f852f08420fd406f8431087a10fc22085890c9e31ec298839d0af211ec2d440df81fe04f41fa811b17c632d4026882304fa1dac0a08b97096610dc21c864f01bd050607f813d07ea046c5f18069196a0134411827d0ed611540b182d5086e10e406fc555183e05040d283db01be21c222ac0ff027a32d402683f508aa117c32784450dee1bac288850102de122c595445f888e1bd4288850102de2cc222ac6fd0dfe193a16ac0ff027a208c2dc8c1305a90f6e205835685c7102c37842d5827a03fc1fa811b196a0134411852f04f616941e885851bbe15e463082ab05a6033c06280b9025e10041ad834107b61154298427d81fe04f4297876b084200a46798597016a09f416a845f07ea208c65a811b00d22f8c171835708de304c0b1847308ca12cc23a848b189e210223acba5177209d4596446581fe32d421b84390aaa307c23281a5015a0ddc1b7885088e710fc220858918a10b8e1fa829f19fe33e42c482e288bf1dac22f8ce7196a215463186990ca215f430b8cea88bf0d5c22f83df08de1a4c6f7446f989e2122232c555183e235222fcc4f1095115e0dc8d39037d0e7e07f8bf485ab00a416a823b04fa02d46798ca5081a0d5e627884685ab09f405a8cf3005208541ab86f10de603fc22b82d50a0a0e7c2bd42d585aa211a22bcdb9056202921cfc0ad10c10d5e20680b484fb02d4679840d10e102d63c880b519e600a43c48c5b0d32) (ReplayFast.packedGroup 6 0x1034447405188ea014422185cb05420adc1c44475858e050c54b41c18886014414f875b08ea07046c1829a88eb110c028829f03860a6c3138ca90c0e1a5c3ad85cb056e160c09685d30a0208243cf823b166d011e40c85af083e050c150829f19f601bc3188ced11c61a2c2f78d070d220fa40238502888711d4031c5e300c50f56008800501ed0e26356821d0a022fb45c242df8cc22b2216ac6d703f109de0b182d50c85081e64985a682630004103813114ed081e0008a708263074c528406382860a8414f8063098a0b7c08fc3cb018303041ea8a5103be2652060ca451bba2632031c1c3028629d2028c59702860a8414f806300a20302074c5530c3d030612f80ff026a02e407440638b2e050c150829f0182014616381c301fe0d0459e8b51040e19bc5a3827700c601446bb866d02f610c44a440638432070c09880ff025e278c090811f041231bc5b3870b105a1a440318005027d0d060e3814905d30224097420783862d4459e8b0904ea08141038b4713c62d9c121843d088602b428c413182a6053c0a88b47161209d45a840c181fe165c0a1829f026a04c406087090e0e056e2bf8c6e826302b409140c19946165c14f81c30182225444882e90d2903060e180ff0286056c15081c70262100409a8d51053e029424680ad0712190c30c804507d608ec060834111a22d7a346c3e905cb1a341728c7e8deb078c59946f384b6272a2b7c56f03aa077450f456f9302075c4c142df8392071c21982de8aab15bc2aa46f183a6075c58046ef83a6077c4dc46db8db62b5230fc61f0dde079455b46ef9336076c4d646e999e21ba2375c2690a891ba655d81d715cd197e32f81d7141115165ba81e18a8a170a0aac1d319e2078412c815516c5112e37486eb1231008e0f08acb144e008a0a0c44b02822832376c1e1138a092c4e446eb8dd607844a3824b129d1bae49e824b12751ba66be86e9126e078c49346e9849607944a346dd88f612d2240c48108f6016a128c6dd0dd2286c1288b6a8dd3095c1258a188dbb2b245128a008db72cf40ec89c28db307944e146d7800e28a2369c07f18651ade4d38ad503aa2b1224bc497188d1abe38786af04b2096c50646af946a097457546ad8386358a233c467184d1a4e3498b768d4b11c4693460b8c16071a349cb87049e2db233fc55916a2074c0eb81d515d62eec0fb89ca8cf700e40b14667848609042218d4c82ab05545a782570496197c1348a228cc32eb459a465f942a28440f089fe8caf09345d84267842e35a40f081df13b1063655382cd171906160c2826714b106160c28a870302293a0c2c185031a2922323ca97058e2a5231bc6390c6e20aa2edc5870096176a321c143196d190662985e90c9118f60a18d868c770204605862d18ad18e620c840b0ee5122e025848a8c6f31643f54631828601bc11b89670372119c0de462b848624142a18c8a8c4708dc25b43f198e60fc2031c0630225187e2a98ad1167207644e046178496093c58245e3858e2062237c1e508dd0fc61f885870c85175e1e384c9192517562188d788b6b00044ca8a7103b22942201cb5d13a6076457c43b188da07d461342119456083657a824b1745080e073811308960bc40a0caeb049a2b7a042c2431741012e0a08419080602141d885b50486083410181410b6e08446c283f508161afc35e892d00961dca108c40b0fae352c3b1420d8282080c205879c8407328c042c0850b6a090a042c0850f2616bc1538c768283100c10183b1042202142d782a7040603fc0a085b50b6e0fec20f8243047e2e7c2eb85d5053208343128b150c3617bc13c83f5050a231a2ebc211010a16bc0a0823f0b6a090c15385df118e0a145c94203842216d42eb86170baa090c2d7823f0b6a16dc2f1881704060fd402587ea8c2f08442d785d7028216d42ef8817048617ae11f85e3850a2e6a2ebcc590421050610885d7028616d412181408baf08442d782a70bae16d41218b9c869308c41f542118b5e1e8c04288810b5e10346518892810b16bc15c82a70c2a0abc54685eb0b5e0ae41538615055e16dc10885e317022f041ff808501a202f43168bbf06ba27ac605834901021fd230ac137152917ee1578bc2810b021416045ef8902014a2f6c043134117ae2d782b9054e0a045d742038db21b6c40b892d04f502162db82111792080c104808516b1178e5e082030412178a108c5d717850836108820d13ce1edc5a045e98c4218b22f1c9eb0f6e2d4a042c1cf010a27b22a8c1bb00b61daa2a6c5510a9a219a2d6c84b0a9621122d4c03d12c9164e1cd839d04c609122bcc1d103ae26cc613897e8adf37144b981d5169d15566e28b7c8aa7154c0ef81e303aa2b022a9c54f134a074c4db454f83ae07844cc454183be078c49a453d87e601d462a452799a230fa291c13d1ab5143e69d85e28a07050c64a44ff9a76187a279c5871769137e22d84de84fb09f4130c2610d5d0e3e206838e89cf18dc09144d99416048a261c955024512f61f48d2080a734fc0bd8053184912e62c4847d04f5123e5458a79033a123c4a98960891f29e4545818714c1123607f8115014911d614f87a5194611ce206889488df10bc2f88a7a885f00ac19b809087ab07840f1898687832b9c0f1899e80b7016c1e08899030e0634567405b87aa016c0c88199161d)))) (q (q (q (ReplayFast.packedGroup 6 0x8dc03780db06c60e1c1be87b91b361f1211ec761023a1f4a06cc7b907da1f12018c23d04b200c406c87cf07be1eb406c87cf051203fc09b803b0f0e0d0410d81c3057a18bc32885990a9222ac1548b4881b31ae435d83f509fe19141628771007e0362018c259047a1eb43b080311b321f3a018c0d7006109663e98c630d2e1a74654860701021d8401d82538ce21e1a11ec009039b102c3e8417985161dc206cc2a7076500ee27680ff07160d1c04e8137046a32d401d81cc8063107c1fa85870c8a30bc66583fb00960aa45d78cdd0352159c0bc84c3190e2c8c01881810dc100ee06e80d90076356429b422d881600a20e9c5c716b107362fc81fa8393160c637419580e2363a0c8c2a109e236820c3c941054622ac2ae856d0b5e107c69d84e90a1e162c63883c710420abc194849d071a10120bfc6710bd20be206bc38b09da0d1c04e823518ce14ec2fc803b01ae07ea092c485090e12243dc81250ee104ce0258cf4821f0e2c087413189d20e2c3f382e1067d04961bc853c821f13a43f3853b19ae0ca424b4109812e338a078c8090d11030607886428177030465e8ca30f7e201405d88a4820b04dc03440bb8176103447240c185ee239205dc63b0726239a055cbc515da07944e640a981e604fa03dc54d0b59011e1b8896c8007000c056813701fe01a409a8cb10a1a0ac2001c00300f6011a053c19d00b501ee25282a6808f04dc00180ad008e0f4c1898401056204ca023c0ad0af5000e05685ef070a08ec09e80db01b200d4001804680d302b41c2835d06be100436f4047815a007c0828c990155000e1c280ad027a08ec06c80db00060efc03782ab013a0e3c0a782410d56229c2ca40338aa61862013cca102de09e2004c0b1000708ec0a18ca50542000c004838b1a2213a429c8467004e01a403786311a0e036a013c2a10012120c11d80031a22119c2748143194a03a43758a230b5201441c585fd0a7234ec03d82df049e2b0c6ef833f17f20ca40138033014d009e28582eb00361862004c003054201ec11d8143194a16e40048047004e04c436980c0808f08ec0a1800900060a846528467184e09dc0218be70a7614d42188965070a00ce0238518804f08ec15c851b00d205f403781bf09421a040138af716022b5422c822d0c22194c5f884db158a12ec0e44027815208b43098609006625ec0138bd281532e344ba845b004e0b8c3068b8f0cd62fb45f88b3c80d308ec3b586e900d20184084810f12ca02ec0928a2b128602a42408176824b02ec374819102fe065458f8953177102ee3748aeb15aa067c0c386f715f900262df84e1054213e403d84bd0476050c65280031b5a328c00480bb018f304c00b40bb854219842038844802f13945cd8adf04b22ea2004c23b0286329400182a11b5a138427c807b0b7e12f436b81cb1866149a001c0bb09d201ec27082a109f216fc00182dd0476050c6528d61024a073400480170ed614ac18580c6802f0a8416e8143194a3584028825305ba35840a18017047a074c50c825d16e108f66b08a46824b02ec27084e9054213e416e823b028632946b0812500a208f418542538d0627d412989fa847b049405d82a105ba08ec0a18ca51ac2199c2934125817616fc00182a105ba08ec0a18ca51ac2138427484f900f61dac29586af018f0a8427484e109f216fc25e82ef0dce210c4228841024a206c42540bb85ba0a8411d8143194a02ec29a80c71ad60ee423f865e82ab267456381e315b5031e11d80bb0a6a110c1508143194a0b740a18277022611fc06380e90aa102ee11d84430a5a0e14091815502a2050c16881131a1e02ec34541558476050c65282a105ba08f429581550cce241400480e88a57050c65282a105ba08f4181444385ba0a8403d823b028614ec2fe861f088612d421a8ca5054208f4181824302a9110e65282a1047a18ac181815582aa0142181c19d0ed50b760a18cfa814f12d42958463060501ee11d81431a9e01ec04e8ca50722029c693848309d23444255866f0262110a03dc39105ba050c11d818300f5139630b8aeb04a62ef2179c4e509d2142c6498045103a0bca04fcd7717c6034a004c0090485000e09185ef083a02b4001401795722d1412e8a12801309042d880170012335c04f46f986d20aea2f7c2db0bdd1a2e34582b68d5b2c940ff8b5a833b0674356895301522dfc0bf8b1e81530604054419d95d62b540ce818712d61bde4a98ab48dd31ab45758ad5033a25aa356c6ad12f206444ba46ad832e348a337c47d12a6304406d435985b20b6c1ac81228cc30a7c0288846890708ec1c584e9127e14e424187e68cbf030422141c1853e07043be461f8a72303c6b580d88b8f131426685c68bfb14e423b853a8b8b16c42ad85c48bdf0b64189812281af035c6ac853886030ffc18082ba8aa7005c004809e82ab094416f8a2302aa093432f4475872e1012221c76b14f22984221818b047a2a8a221cde514f10e2656286f115a90c4e1c2835a80f70e4403d42df8dd20b7a175c3f50352311c1898c8a824b170440f40518286014464f823b03820a8414f84750aa60e242fe8417024a221c20980e7071613a4221809b111a14e41758d6b0261154e64f808d011e110c4434475881a0702221c38b1a2213a46e3823d01810e26310867080a30a7c0e08ca300a2) (ReplayFast.packedGroup 6 0x2a2a197c2b90562004c1448bb0862b08d404e8dc086270e04215430f8f8e036a179c13709190b860f1854e80ef01dc237402783ca009a15ec009094909fe1318c1283d707ac36942799b32004a12fc0310f59089628485070a1a048c226421599ee141c28488a10246311a078c959147d035e1e7830e804f01dc21740138826004c0138c8901ad009e013839301af1034009841311f603c410a880f010218046058ca90c5a340441c823918b219c444880d710d90856209801311f61cfc3a0816d826e03fc68a40d781ea0fa406b40f1802603c4206890881e305b420680f082db004c209802702da339c20680130c8222420b6cc91002603fc2098027026e0692078c0130c76203a06bc84f02ba01bc6dd403f845e3782009c317002600fc06b80f1081a05b20e6c50b05ae34620b6c56119ce31f41a782bd02da30c428582d707560f9c2b08cd3104a1d1c179841711621be4476416d8a160b5c36a8d1881e300fc06b801308261034078888d10160a0407d80810fe6180c3028c0b0c36192c31681cd11fe09fc0b682151a0220da10ac217095201bc0de41cd8e5a16e422a8cf711420fc427f84fd11de097c46b40f1857217246868215081a202c112883681af004c01f841301ae03c4206834f05c2047413c40f1881a035c44688f901e2202a06bc40d19ce1ca447c880b1a6e23fa01fc03f01ae103420c81cc84f32bbc44a403f8026035c01f8279081a0b863fb8399102509e615c8c3709150736577889282ff106440840f184461fca06bc569007f104c20680f0802711440098413007e035c2068ce70b060e7c15e8c5e81af035c15c82a7026e172c0bf40d786d200fa001c32f000500fe206872f0e5a32141af401380263274209803f0399004e209801301ae16e422f8313072e0f9c1d5850b008a0e7c09b837081af004c15c80d7054e04dc0bf40d78026104c1b487390e6e3212009c03f0826004c06b85af0b0e10841cb83e70ac20eac2858aff0b461a0407f831481af1ca4206888d0502192411f862d1942035c13c401385c2004c648436981fe04dc07a8822867f0d6c091403f88a200fa06bc16f073e20da01fc413007e035c69d833f062615841f3836919ae334c15d840d0e8d0cfe27f834f081a1cb20bfc2b91631053e0e1887081af035c2b48c90822b05446af40d781ae05fc19f403f88260fd407f839f026e053c2dc803f0626117c1cb811506e3108415c82b11b52029452d816f0dc900fe09b839f07ea0d3c01f840d0cc620da0a7c137029e0dc4189414f826e053c1b8c56908d5053e206814f06bf1904446434f87ce158466e433f881a2192189c40d11fd0b9e17380028537302c3108c69025604b41db829b041e174a098c4e90b860ffc09843078832244a112c081187a0892180c1e5131d0bf61118c5b050216ca17cc7470e923212035c06b08ad0bde39e873b1909052e256814b15c90bbe080806102350bae475891285d3159466f42e3989e224a170c3f5026e03fc54a846b104609bc6728c8b0b4a16240ca843708723212161c5a717fa16aa112c22505850b7e21884a1009d0b1628b8d5905d1041600880fd1a39004e1fa81a90b0e31ac23282c500260b7c182850d02090b7e07f858719160fd420f83d7026e33a449142bd850e0a04414418583fe0a5a097c3fd025d053e1fa839f026e119432783a9087211040a7814d0dc612cc0c242779442304c5b9423d8c7220ea109c21304ea0a5a0e0c4f10b8502ee0568664804f00c4013823d04ee0b7c48089030afe106c1df80bb11e20704625869b0c96342c2f288d884ef20346578900847b08f4013c031004e0af413b42df827610a215ec8b708a623ac4834277804e103447d4027804e106c0e64027881a009c111830710160a242c082bd0c5e194464d83a911ad009e01882771172009c1f7841b028a338405d842d11360e0c2e788ae84ef114c013c031116a1024013425f9a1602ea0e9c32d09a100c60e98ca300621f2a12ec3f300e20bf212cc14307ea24bc67f8d8719f21754230819519d900c6018834e847b103447c41d38062073620b80ba83830704282850111e1070647989028323161c23484c080d314340344179853e158c49784ef08f104961bd8bf910e60c02031c4770b5500c66518031066a009c3e5806310ca0a840784063866a009c3e58031024a018c47f412583a2313c09240638062018c19a802701e21f2a092c66101e100c66518031066a009c43287cb038610640e988fc81e3106447e40d997da133467a407398ba316a018c1431afd009e05d840d00621f3403980d90f5a009c3e7858105120f7c0788c750b3a18cc09286590f8a0dbc211402788161f44394879b0502009c6208760804f1ae435d8c85073e09643cd8771050218b411f802681b301cc06c8761039a1f3c0a1840b0fa206443c381c3052a1e6c0e08ca50b8e08dc0bc8b50839b01cc20587d103221ca467b878717da1e6c315880681b3165c0e6407380621f343e9823d0b06318c34c869f0ca218d406c87ad026e09643e783df051237bc64d83c30ee21ee4039878684b30e7c66f877081b300c43e687d318c61a64328823d01fe04e412e87cf07be37bc12c8771014202b424980d884bb1ae435d8c4d04be32141cf879b18261dc45f188a684b300c43e68c630d3219441ef8def0ee2)) (q (ReplayFast.packedGroup 6 0x1ce67980d901b60a74014890b005e01cc48940db805e33cc06c80db08321f6a0adc0130fb5036e06c80db02b6098e08e8cf304bf1ff4009876281b7036c06c8cf308321f5206dc0d904be0a7467984190f121f5c26a86950d2e1a3c06d85ba84bf15a41c3415b81b233cc12f830719e6036412f829d10d60bdc0ad425f805e087428082b1179e145409b80ff015a04d210ec1390719056e0ad890881d70a6c31640d9805e036420580eb0427232c0d2c0130fc903ae06c840b06d2102c06c840d11d61ed206cc40b005e03ac20580d9081a1f7a075c40d0fc90366205829d0052316c28081c3043a1a5c34d8a2b1952183c109403781fe0e7c2978594805f03640178cf301d600da017c02f01b2069401b42258cb61d8a0d2c01319e615a420887ca805f036401b8013005e33cc3eb40d9806e03642058013080e15a43e84171880e1f3206cc037057200bc2058378806f33cc0b8829d006e32340d2826d04de361416e83d9047a35ec12f80d90476089212fcd851af613cc2c386750bbe0bb4163822587020c0a0d2c171006e15a4050417199e605c40d24219880e097a0aecab1165207944d4405d84322cd2017c02f19e6057411280130fb21dcc66784110c5a1f2c6508ccd02b21d8a017c59100ba00dc0ae8225002633cc3c4801319e61f6414484110f960fa407a802f1876213a113cd5903f508960ae8591006e33cc0d2c8bf19e6067e20c87ae82bb05742058591006e067c6cc8366833f0574205801302b2101c3e841718816373a0aec40b0b2200dc6e74159826e03fc0d240fb917e03ae00987d8805f09240be815d15c228b401780eb0bee056206fc38b01bd01760e882a9006f0a7401b802908321e341c9814319f6017206dc5490a960e3a02ec05d0ed5028e545864d091e067c551405d82de0a2c0898be3163d00de01b805d0fc633cc206890e80bb00dc14e80a300ba08ec06081c305421de4145821901b5017601b80a319e61f643ef8143043a28ac145877900ba028206dcb3506022c2a060c14304760a7416e806f04d636cc22b80db01a6003c1c58c328147103401b829d19e61d0c3a280a30476050c0e180c105ba01bc318826304de09ac67684570a8e0b7c0b882251a51030641d828b043205bc58586551669028e67980370e8a1d0c14e890b0182148c40881c3043a028c163823710760a2c1728b4a814733cc05182dd00de33cc07d8143053a09ac6d984570a06036c007841518660df446e835111ed028e41d828b02de28bc6bd8b0a806f33cc01b841908161f5a050c407006100de20c8227081633cc35e86bf006e1d8c11d81430ce21894313861b0c0e333409687730142028c03783ae844f1064205814319e61f541c98cfb0ee6089c1458a2a872703d41c3438f915a00c21c6c0ff034a0e1e20880308703070c10c8ad3166a0604583437b83a20aa2172cbed05c90de63f18013118d0dce3e4801311650da646180130fbd0d9e40080130ed10d9638680130d690d5e00987bd08221ee219fc33f0d790d0e46888db11d20d9447a4207988e081a0afc8cd02bd0cfe009871285b70b6416d833e80b301644c7433d87aa0192197c0391b450c4641980130ee90c1e45d80130fa9059e0ba8173086200140b3430182e605d4007843a85db13342ec42e5899a1772150c16f0ef10a5e265891f0622073a10fc6390ef107be26e85f300f2077404941cb839617c450341cb805630b20d8c78306ce1e120bfc46d03de06c20abc61502ad057e46788d306e623820abc5fb029f050c54a412795220c04525400183960002084c1d100a20aaa080c67b02c6010c08940a9815207240bf40f9849626ea054c0f9029e02a444a81270c5608fc15b8ba281ab0fd42b082e50c56005a055c0970a6203f408081088153004c46082e302fe0c1c0af829700262304054841711d902a60e883e905ca1d243a38895008202ac04b80a901a902ae3a3804107d2074410f854918fe0bb405580d5046e2524281866d0c610356488890d11be121c41e84b701a902ae488890d11be121c055833d02ae01bc11b80dc82af244448688df090e20f425b815715d9087e48887470082237c10f867d1942351a055c3430c4602aa14bc0130012230210fc3e1043d057e00981431181053e1b4831702bd03e607c88950026328c44140f982fe0744009832f1026230407f813901f23134609814f06821fe207cc32f00262304171817f065e244400988c110260744142823f027203fc0a78341052e189430d8beb01f2304c59f417f854205fc08e8c591129012611a809d00910a860bf836905410b8e20980308543004c62c811d1105057e0098caf1191035e06b811a80d700140af806a82ff0b8c197837906ae0a840bf81390c8e0b4a0bfc17f102502162e2808486af0d5c438407b855600a41bd857500f62f2a1bdc0131b2a1dfa171c32f060e10641714379865e004c43d8c4f11810cbe197836988263654018432f802632f44018c4f0fe105860b082de84f301bc0df4013881a004a07cc3e901f1004e197801282ff313c3fb401384f205fc1b48cf30026204a054c06f10b602a467d401380260da467982890b5e0ae41bc82af17560a8c3f781c316ae2d2a1bcccf306d219043fb417f84f233cc1b4817e86e3048c05685ef09cd0cbe2e5832e86d3004c144835f826e) (ReplayFast.packedGroup 6 0x24453823c8133013404f8cf3001208c4058814302f2103404c810e813f08c4026800919e6084c04f822901a602c204fc40d19e6027a069c09916fe07a40fa8b51030e029e0ff8b1e813f053c02680090426029c11881430132049404f8ad6815f102c3f240a785060a2c3d0404d939e029c026814f005e33cc0bb821c814f01340a7802f081a102c3f28c4f0f4502660538be30dd101360a7802f009608c40a1818319ea0fd42798c8d1b0a01341778063032a044c08d83d301fa19e4057867502f236dc14b831d03220dfc0fd81230a26111c04c40af87ea0bbc67984ad1b7a07d40f9835301ba034c1ca8d1b015d060e0c18143029e00bc118818b05ba01bc6d8821f03e6025422b8015033d062e0c1814f005e33cc11884b706920ab4109820304522dfc5dc818b0342094a101c14f005e33cc118840d0406098c136420384061f7210fc183028600bc025823100de140c67685d91a0e300c21381bc8407080c10f426f86fe0f92136c40d04d7102c3d14263850a160420587df0ed217843de40638b12018a12ec4730f49096607e824682eb12e40ba41cf9aaa073a129cb1f17c625e20cbcb1f12e2065c55a422985160a0c448422784121f62112c243120a150c2d3422189320cea03ac7db0fae1e746318d3d050a1a641f0861b0f7630d42558074843b1f6c627879c843700bc16485da830b2bf45dc819712f9043e0178637189a304c073804d01fe0fd43bd876d0b06173411f810f0d2e09dc58b8ca9030905e61fa81790b4a169c1788cec843305dc54a4213847a103410f420382de08841014209881a02a2101cb110caa11fc6bb8b3d171e083c4f240df907210343bb407580ea34c2024c09d09da0e2c1a380df0092371c60d822683932fec12e403b87ea00ea099c04b083e002411d858702660fd46468d850c8a31ac68985090a5214b406d83f50162050c177815902f20264113830e82f309c41978112807705e401d41c3887e11142888358825303d40944135826e03fc5fa858707ea0ea42d58427058502b609b830c814b03fc09a80ad02460ea40378cfb1b6202920d4cd65150106965458a8104ea29820cfc005002204fa052c135014a010c6d9412f805e055a087c4211aee04bc6d4410389d608d41c5809d0cee043a001c385033e0f4c0818002833f02b429782e6830f11fc6bd853481db03b4632406183c6018206fc23501bd057e0af8342821300bc0844177805e02a20adcce70d19056601782aa829300bc1524131805e0a9a096c02f0b5104ae0178a84825300bc0944125805e308a082c1d10cfd03ee124820281db34ec09240db873a0412060c3cd0bad01862bc82e080bb04dc2b9403b8012096201bc231046e0082017c05d19e600ec01780370f82339c20787ca806f33cc017803b053e0cfc0308187005e0a7c679803b00ba1ebc151878904361f6c03080370f521f5a030c02f00ba33cc01d829f0f5e0a8c3c4830704520894679802f053e00ec02e87af05461e2403087db0e521f5c1d487bb0512160434283c280c308a4191405d805e0a7c009803b19e613ea01dc02f00ba339c030802f0076004c14f8407076a1ae40c3405d80ba00ec009802f0546339c06d80c11baa004c34a8697080e32a412940c18026030206dc02f19ce017401d8013080e1f4c3d487ce8183086c3c6405d805e00ec00980611a1a0a8c6738cf900ba09b41608217033a01ce203877080c300bc673803b002605c40178ce70076315c01d8013005e0a8c3168621080e094a02ec62d18d2101c63187d2807700bc2068ce7043100de673856319f204c42538cf8805f33cc01b806101f60184679802f006e244c14e80290ce232a434b86270c0e070c039823b04f62044096812b076e017410485d2806f00bc0308037034a00bc01b80610076232a02ec14314c6036c0a483cb0a06247201dc073005e056c01b8061005e084c017803700c200ec48a8061005e0a740148073038604f411d80ff01820d0441f828b00b900ee017803700c21d543a98c84806f03b415c8061006e04741b3403781da004c03082b905521b2c3648073026e00dc1d48159046a00ec2b9837906ae1f0c248837282b708ec15b83ea81db01846e78061053a0724014406180c233cc017840b02b600bc030840b19e623040768061005e33cc20588c100c233cc017840b02ee244414e887100e60ea40ac80c111be23fc338883d0a961894328859a82ef102c679802f05f20186030840b19e605dc0cf87d718861eba0cfccf3081605dc009819f023a1ff20cfc19f19e6102c20881590f95067e0bb840b19e6004c0cf4177843a03b6017814300e608ec5024061805e0184679840b01da098a0b9c6bf00261c52076c3f506e20cfc3274061881601cc1fa81a9053a09b40178cf30476050c06083eb05de09bc0bb82b706060dc407f8c8506820e043714037855203fc039802f026e03b4411826b07ea33940098235073e00dc030828702e60ac4343427b84f60a7403980c1004109ee0e8827b055103c65d880f103022bd213dc14304f50a6e0ba80a684db09b413585a5188a2e5c677427b80e600bc11d82d1056e074407f83411acd06366b482670db20632137c27b0b4a09bc687411f8db61bbc35b40db83a2298c262811e81b326e40f28ac480e7036c67980d9005e01cc45f82eb1215))) (q (q (ReplayFast.packedGroup 6 0x8c041807b0796000c010815500fe283203dc00300420b1c011893f03d6112c03d860a8107000c49f8925124e182a011c02303d6020c04281e501f226f2042cb6f04962df2041c1df0dd9008e011825080ff09341e0407b924a150448b40698006006c0ac84cd0b85006e00184f70286008402885c100d2005c00184f7028601a42e080211a8a0144017801a80d300bc1d88c791b49006e5ba86ae8017017c00585d100d1002e00d800b00be04c2031ca7514aa07644cb401b80c6054c63b400b80be025c005839900f5002e005805f0052025a005c00b00261b12005c34f00be025c0a6801b0016054c07b814080d333cc034407b80261b32034c05f067d018e04b805f80be018c001802100a205340a9806900e3085c163821080d3018c02f8003004201440a68153002e17040a881050ab2288c12586f115b9018e01d805f80060454010405980a6223c3cf8013194621f2029c40d0f3d00fe5bf8b5103ae2eea004c009007d0076314801c807f000c01080511abd00260298009000600840a8893f003a0ee4180803f00b201c406280cf0172071c5f684c501060d74468815d081a0bea02cc003038e050c001802100a201642668151003a0ee449f807f0112246c23a86d70225016600184c4808f000c1e5403f8286000c010805105a500760a18003046e0b74037803f003a011c22b405780ae21ea029c05300ae21ec001802100a2055a02bc0130f39014e651831707de0514214841b193e10b467083630706021c00987a50f421e543cc87970b9e1e7a023cd9f064d00fe006800f033d00760de832b037100561658058801b048c20e83db001a007401f818f008e005435083e9098d0056023803f003a063c36785ff0029011e2068015003a00fc0c78ca30e9215fc0018c6f004100fe00682d700ae00fc00986d1081a05cc1f1813b085203d4104403f80ae014c09182d90d4202ec1df803f0d6a05cc35980470cba18d404f4057802a048c16b805f0026015c0318c83082e1c3202fc0530d861ac400a803f0d66258c1f0822305123202029c00d003a048c212800902e6102400e80091a760d9201fc00d07b609bc091401d86da003200cc0030042014c166803e802b0f6c00c87411946005200cc3db063d003600682f5024500561ed86c700261c62006c07b001a1034042400d80d20f6c006801d0032005436586c70a96017a03dc3db00f601a422484370ae204c45e5408582e601ee17186bf08160b8c3658069810a029403d8085014a01a40018021081a00240e1873d07b6048c222843f086e0df41bf872509ea35cc257819309ae023c4eb4085810a01a41ed86cf0d8e17fc35040a580d213641898122810b0dc4034c00d003a006400a806919e6021204fc6c30d620f6c4d886c6810b017c20386be80d3063c034407b881a05ca034c01308261c42031c0cb01660b6a029c003031a0082020c2cd0b6900ee0018158806f0fd4681403183fa2af40104029994e08fc3168621053100860108031081a04bc67980290042004c3bf85870096211c2ed8cf517da08fc19283f51b0a18ac0318ba1168e014c0ac821b0bc62c5c07d81ff04ed00c6679802100261dfc2068871006204e408e87ee806300842068218805300c4014802100f600dc01d8029108e352c4364031807600dc014802100261dfc679886d108e0a14209823f0c3a0a5401882011456021201dc0410042004c3bf8029006e02a40348413015e1fbc156803b1aa205641208c7680d3211c6a487ec808300dc014802100261dfc67980b10fdd00de20680208053008401480370af900ee0108013027a1dfa01bc021006e00ec209803080770084009877f01ea0b7201bc76b051600bc5d74029805e0084009809f152900960b7819680430094679878900421aa4353840b005200ec3be80d5021d0086020878d00421d6401283df01ba1e2c6eb876b046e0b74116802500d232943be8c130bd50086012806901ba008401b80d3055a029206ec069004a02d611d800902b20b4a034c143004b0094020ccf30f11009606e80690f1a0524012878b06ea0ddc3c18781081600a424d810e804b010411686a7004a03b41da40418082043a034c0dd0efe1aa435381491b321d64092878b016a1044018813700820bcc03482b0816b36643ac81250f1600a405a82bd128206c2092c36f06ea0ddc3c28783192e1e0206ec0dd0f221dfc092877d081600a4099878d069e043a099c67311450496205802919ce043e203803081bb172c115875901a7102c05ac137016901063c286a706d606c402087808163165c05440af991200c204fc1470efd00c6018877f00261e1a04cc71700261b0204bc70100261aaa043c87710fa220c43c834b10fd020e04b8c1680eb0a341478776809b077459e40498a2a134201fca55154e07944cb40038c7a01240018cf3009a002401f822680070134001814300de33b4684803f009233cc11880a900e901260a1804d000601bc18a800911120134004840d007e313c057403f809a000c0a1806f19da34241188629062a0b74004841f0986012c11985d902c201ac13f89651bee15d41d180ef05de00fc04180868007027c026814302ea08c402483eb02f2026467980b10e061c1441488870266016c15b8895094e000c4428309111502c604f804d02ea0fd4112809919e6) (ReplayFast.packedGroup 6 0x12fc0418bb30bce377c18c8335004a02b208dc0130bd6048a07cc09902fa03d400b800301f22bac5dd8b511396116c05683350bce2cea07cc0c9001101860048cf300b2018200bc0f50076002400b802f01321512062c43d086a031405884b0808f03cc02340f580121abc076c0f5015d037e6a5875c811301f404480c080d3097c1ba806881930a0414287b2810700b422c8339182901ae104806101be167c3bd4033805e002c06b80330192020a021c26700d6085c0f181d5178e2d94004805117c203b4021826101f103b60f18bc7005e085c0288be1001207545b280ed086a227c5d3824f177501ae133821702362744017800900a2276c03580ed086a227c4e3824f139501ae004804304c201aa07bc403024a079407b41259346274c0ed89b481130224600407399e601cc41880130ee504761fa8220820b0a04141828510690186030883081f32e9c12a8a3c81ef2afc0ee89a281e30bc42d540a58b6e0292056c1d90395010600080ac8063010401840e981d2030206ec17d01e1026e005809a817705f414d4061881a1dba028c0bb00c20414003802f0212002407c85c101ee22740284061823a134c06e802f0212002407c847101ee0182091c7b3081a22f208ec105000e09f406e802f021203e4004812303c60472091c0fb001104764e3824d1309046e4dc81d713b1037606e85c10175037608280070d4600bc0848554806f118c36e4005800604c42af8561005e2414010800902360374138832f02d200dc0028b95055e04745b68b77049a287208ec09f00120a0c11f88a9031225da08dc02f120a046a04fc09f0026104c417411b80060abc5d8820d0011043e06680c3018103d6017890481d7304c12c882281b706a454540a5883e132467a4021800604c400180b1004201bc1fa8099005e002c2b085bd0abe2414157833d0442029422b817b12b2255c06a81bd0b4212b407584c9080a074c19880db003103ae017800905aa2e8c32b8a36815f050400440ab98a6002203ac075081a027e3ab800d0edd026601d80f5001200bc2e08070812700b4001845d074218fc2fa80930026103445a407599e61fa4006883080b3004c03a40578b7204c2023c0ef003100365778009805e33cc004804700ad00262068009005e011c3c94009857204c4004802f00261e840068cf30132097404f8059002600bc1cf82e90ed9027e004802f00261e8404f800b03990266004802f00261e841a7809e801b002401780130f420ae404c80b50262003402c80ab0f4a012c20384090f361e5c2b0810e8157004c115837506ee101c3cb879509361e6a006c02f00260ae409880b500121e84009800b001a10243cb4009802600bc1358289005e33cc0048cc304b9002614483df002600bc2c08ca7080e18bc3cd86510b3215242048009074e22ac3ca83dd00b1027e017840d080e1e6a04cc047005e1fc4009875a80d7271c4c2825513b5014e00080530f6210340554053802602ac04c8013015601ac029409988161f7a029c0af0156014c0098407057e1f34075876501320ac404f40538502014a035cce702e1008603580208007000c010400d801a008208ac1d1064d044e18a8020821f0704010403383a200ca084c1d10d4904160e88cc682070744693410183a2369207dc1d10ab103e60e88d4281ef07445fb40f583ea0082076c1d102d503760f6802081b307cc01040d783e2008206ac1e90041034e0f38020818f071401040c5846a0082060c1fb004102ee0e88158816b07440a440b1845e008204ac0950041027604e8020815f231400987e0815733cc0008306801b003408140a5801a081a051c00d02d9028600680c0813f0034179409b801a04fa02ec00d00b9025e00684e280cf0034033408f801a22c2043c00d125902160068d9280bf003415d401f801a311a00ec00d08990066006801e802b127c14981db01b100262068796800300240a18001046e000c010810905a50026000824900de08dc00e400199460054000800905c61dca004c0a10003050c54a800d010e050c0428ce70012017c001815b000202ac04785c10031023e67380c71971017e094805e810f000c0ac8156810b050c00180b480f70eec1e4811a802b050c001817d00f60054043811304ca059c0d2407b802a05f40a180030202021a00ac07b018a02140be81430006008400a81271506000c48e401580f605fc0a18085059e031400184c50029021e0be80251af606140438199033625e2043c1a315d502160a1807b058e2a5a041c00d018a026c06b407b8286028a038c01718261aba034c7fb00261d7a01dc03b0261008e5ba80168037254449c824b129500561638003002a0082000c003028600bc0118163000e0594219801b00020082030c06900e209340308a1080e31bd44d740698ade075c0ee824d137501462aa8069049a0142034cb6f138a07545a1401b8286006c55340518ade2852011c023008f000c010805102b1008e0238023003600bc00181590aa6091412381e0808f006c00c40418006008402080e88047006c0118071000600845118d2b0711008e001807b008e008400d8023059a0c6a023c07b00d2000c49f801b005e00840ac85bd008e071c003808901060ef4202408392ca24ac490824d125101fe4988933080901ee03480030036008416381590b7a)) (q (ReplayFast.packedGroup 6 0x3a400a80cf021e005c19b8a9c802f01e40078007011a134c07480b90062005c2fa866b0032015c26f401993be083c1058b0303562ad200bc00f000e02342698015021e02440158a54801f00ec03c802f0042306c01c8da3011a04ac00782f119e60064085802d000a005c00e81110066007c1d6852506722e440498a20806700245ee825b1475005e01d802d097e006403c8039005e00840b4844f18360234095800f0006005c00e402d811a04ac01c800f0032042c01780211b4602640048be1006628f200cc03b025600bc178808d0072003c04c8021183605a4227801914f22a9c5518a9b097e1494016833903dd0066010808d025600e40078003005e006400e403b800e00bc01c80211b462da4095808d001229d40858a170067096c00e40218256001c0d38021167a2c2410289e3016e29d2010c12b034e0084588820b13ca02dc53c400f805e0404007402183fe069c10089e1016e298200bc039005e368c00b810b003e00b419c866909b9007e0048bd504b628e200ec007005e2dfc5a881d50132030401c801d02d210c40ff8c05163d00760d380a6802300243798984801f001c0218b8d009a270a003c01f003a0044007800500460354069800700b62e0c019401f803a004401180d501a61ba200ec0050046035400380408023008c0018cf3000a003c004802f00d5003e007801f01fe04dc162400f801e0044218801d007a008c06a80d30042016c0224021801e00f401180d501a606ea007c03d003e145c007804115b10046008802301aa0082008c0230076007c28b85af083e001406a809901a600bc0088088808b008c001809e8083008c06a80d304f100f6002802301aa001a00ec01f099600ec0118099005e002c00e87a6803f00ec2d780230bb2163400280d50132034c0018007017614d400f804f062100ce011809901a614d4029801f803e2f6c5ec85211711008e00080b4804300240178070803f0c845c6851d0a4a2e3a00cc157000a005e0098105104e0a2c43f40058002001400c8017005e04dc07540198032000400b802f0016012c01d8005042a04d200cc00107ea00bc00580050082021407080e4800b005c05a8004802f005c1fa802f0012322c2d28c450b0a00642f6802280330024017811905e2090c185401787ea002400b80190b4a311408c81b50d5d006601d8017000200cc05a8021013201b4032811d07ea00bc005801f0b7a157c2ab803d01ca00640908331018e134405780a101e100f60178242806700cc00b8009005e33bc07f80fd0042091c02881408067000400b803319de03fc05a8020806704ac0768017802e00cc01d4017802e00240178c8b0b4a16140d98022806700cc2b0802f0dae0e7c0fc4033802e15841fa85bd0066170408e802f0016007c01e8329068a377c0228ae512ca363201ec0170ac20fd42de8033005e0f542af85c1023a002c00f800919e6052c02381b3095206dc2d08055060a0e540af8049007a01fc0528593128a092c4a64055883a0cb4202807b01a20f1405e835a8093052c00b811d19e60c141ca815f007a0d340698048807b0fd401783f907ee133c1eb803d01fe0082023c14b002e15841fa85bd0066157c2e0811d005e002c00f8cf30b560f1c1e68405099e0cb411c839502be02c401ec11501ed005e1fa803d00de005c2d081bf00a212540104017805e1694256800b007a161408e803b0946025c02f84bd07aa021c2c38c7d00de33b40a18b7507a20024679839f002e02fc1ca836109961a4415a86ad0d25005e029802f19e6011c034800d1bd602a400b404785662f3201ec03b00de2b941fa85a71bbe142c01e8143016a1254002403d805e0f541fa8ce50042014422b401d8ab615ac00e403784ca378a012c0810c0232a4055401b802633cc20687fc802f002467987af05fa1f6a008c39704e5001e017800b001203d400b82690036001c01e8025020e04340088397074a03bc079847b006e30a41c880668023000c07a801700220094085800708c600bc2bb809f018a1ba2012c00901ea009400b403d802e03d401786d70746001c0018011055e037403a4007801203d401d801704d2006c2de8099005e02c401e800712ca022201ec009000600ec07a801704d2004402c810b016206e423e810d020e006c2de8463005e002c0fc803d072e156c023801d00aa132415783d70bba163a01ec0f5002200ec0fc8009002e09a402c80b1021a041c00d85bd08c6026401785771aaa0e6c29f840507ae00f404580c0807b02c4085803d013a02cc065833306aa072429c8bee80b30024012c26901b5004600480f50076005c1348011025a006c2de807d005e002c02c8025008d016602c801101ae017403781b880bb03d4008812d0076005c0048269003616f4017861901c2101402c80d700fa06bc6aa800b00c20fcc0868bef022601741994061835e125202cc02f001603d40088009002e09a406b8cf30006046c0518003033a01ca008c011001203d401d801704d2034c017801b0b7a0264005802500b21b5c0e74059872e02240234025805e03d400580a307a9004600b846301ea026401780c1004a11f40d68c29096a294c602853307e6004417f8679063900966798009000600ec07a801704d2046c2dc809901f2009403080590522048a012caeb17762d444e5845b00f2) (q (ReplayFast.packedGroup 4 0xe002800b0046000c00480c906be001a005c0090046000c679802f002600140918285146a304c08d4007800a002c00680230006001c00480290eb900360118003001a002c00380df0011002e01180030036002c6a580088017008c0098003004a1ffa003c767001a1eca000c00f000e042c0118001006a002401780950136038c06d40078002003c00480c313f900060078007005e036409581f7007e003c06c802f03ee04ac084801505e2001c004825b002e000400581d716c10006017800f03ee04ac06c810900020024510801101f5005e004800f01b200bc0fb812b0212005412d824f000228f45d3801186f6038c5f285c28017002400780d9005e07dc0958109002a096c1278103086610c400080070016075c2928a17168e0dec0718be5006e1e9c0478052801f003c003802f137200640958039138607fc4d581a71b46276c00b80108033003c4e58009134e095c4c280178216265a00ac00716d22f840eb8b90801f005c007808d000e005408f81d9019a295200ac017002a003c04680070132030405c89f1041e2f7c0d5820b165d005e00a800f011a001c5b28099023e03340314015801e023400384d301d2005405c80cf002e2b144f18b5f08b601dc19b80270bea19ac28f8b6703562c240c08b50802f003c003808d09a6) (ReplayFast.packedGroup 0 0x1570002000c0738117000d))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok18221 : (runProg 6 (evenMask 217) (s18221,get4 s18221 0) p18221).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1.H4 := by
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
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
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
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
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
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1078 := (m.upC 20 1 [21, 4, 52] (by decide))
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
  have Z1123 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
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
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1563 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1566 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1568 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1569 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1570 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1583 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1653 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1654 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1659 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1665 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1676 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1844 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1861 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1936 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2034 := (m.upC 38 1 [36, 34, 54] (by decide))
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
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2078 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2079 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2083 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2084 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2085 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2088 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2090 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2091 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2092 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2093 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2094 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2095 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2197 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2205 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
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
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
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
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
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
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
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
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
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
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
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
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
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
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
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
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z6042 := (m.poolC false [5, 17] [40] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 30] [40] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 30] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6258 := (m.poolC false [15, 29] [40] 1 0 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6310 := (m.poolC false [17, 27] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6326 := (m.poolC false [17, 39] [40] 1 0 (by decide))
  have Z6328 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6452 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [40] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6510 := (m.poolC false [24, 39] [40] 1 0 (by decide))
  have Z6520 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6530 := (m.poolC false [24, 63] [40] 1 0 (by decide))
  have Z6532 := (m.poolC false [24, 63] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [27, 39] [40] 1 0 (by decide))
  have Z6556 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 63] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [30, 53] [46] 0 1 (by decide))
  have Z6626 := (m.poolC false [30, 63] [40] 1 0 (by decide))
  have Z6628 := (m.poolC false [30, 63] [46] 0 1 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 63] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 20, 63] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 29] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [15, 24, 30] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [15, 24, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [18, 20, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [18, 24, 63] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [20, 54, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 24, 30] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 24, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 30, 57] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 29, 54] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 51, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 53, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [29, 30, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [30, 54, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  intro h16 h23 h27 h29 h30 h46 h64 h72 h76 h78 h87 h92 h93 h128
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u29 := posOk (f:=f) (i:=29) ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mpr h29)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u12 := (R u76 Z565 76)
  have u91 := (R u27 Z1360 27)
  have u31 := (R u29 (R u27 (R u23 Z1583 23) 27) 29)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u47 := (R u46 (R u45 Z2297 45) 46)
  have u41 := (R u46 (R u45 Z2298 45) 46)
  have u37 := (R u46 (R u45 Z2299 45) 46)
  have u61 := (R u46 (R u45 Z2300 45) 46)
  have u13 := (R u46 (R u45 Z2301 45) 46)
  have u110 := (R u46 Z2329 46)
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s18221 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z5275,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u23 Z1151 23),Z7190,(R u23 Z1151 23),(R u23 Z1151 23)⟩,(R u109 Z2326 109),Z3462⟩,⟨⟨(R u65 Z227 65),Z5615,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u27 Z1414 27),(R (R (R Z7352 u16 16) u64 64) u128 128),(R u27 Z1414 27),(R u27 Z1414 27)⟩,(R u113 Z2616 113),Z3860⟩,⟨⟨(R u107 (R u76 Z547 76) 107),Z5857,(R u107 (R u76 Z547 76) 107),(R u107 (R u76 Z547 76) 107)⟩,⟨(R u107 Z1827 107),(R (R Z7485 u64 64) u128 128),(R u107 Z1827 107),(R u107 Z1827 107)⟩,(R u23 Z2796 23),Z4430⟩,⟨⟨Z991,Z6905,Z991,Z991⟩,⟨Z2083,(R (R Z7652 u30 30) u31 31),Z2083,Z2083⟩,(R u43 (R u27 Z3009 27) 43),(R Z5093 u78 78)⟩⟩,⟨⟨⟨Z35,Z5324,Z35,Z35⟩,⟨(R u23 Z1208 23),(R (R Z7237 u64 64) u128 128),(R u23 Z1208 23),(R u23 Z1208 23)⟩,(R u109 (R u107 Z2421 107) 109),Z3589⟩,⟨⟨Z300,Z5760,Z300,Z300⟩,⟨Z1560,(R Z7389 u16 16),Z1560,Z1560⟩,Z2667,(R Z4124 u78 78)⟩,⟨⟨(R u109 Z659 109),Z6174,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1887,(R Z7537 u30 30),Z1887,Z1887⟩,Z2844,Z4616⟩,⟨⟨Z1008,(R Z6937 u30 30),Z1008,Z1008⟩,⟨Z2175,(R (R (R Z7704 u30 30) u64 64) u128 128),Z2175,Z2175⟩,Z3080,(R Z5124 u78 78)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z5434,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R (R Z1301 u91 91) u93 93),(R Z7293 u16 16),(R (R Z1301 u91 91) u93 93),(R (R Z1301 u91 91) u93 93)⟩,(R u113 Z2514 113),Z3652⟩,⟨⟨(R u72 Z389 72),Z5782,(R u72 Z389 72),(R u72 Z389 72)⟩,⟨(R (R (R (R Z1649 u16 16) u30 30) u31 31) u64 64),Z7419,(R (R (R (R Z1649 u16 16) u30 30) u31 31) u64 64),(R (R (R (R Z1649 u16 16) u30 30) u31 31) u64 64)⟩,(R u113 Z2708 113),(R Z4174 u78 78)⟩,⟨⟨Z813,Z6470,Z813,Z813⟩,⟨(R Z1991 u110 110),(R Z7579 u30 30),(R Z1991 u110 110),(R Z1991 u110 110)⟩,(R u113 Z2928 113),Z4700⟩,⟨⟨Z1042,Z6978,Z1042,Z1042⟩,⟨(R u107 Z2229 107),(R (R Z7773 u30 30) u31 31),(R u107 Z2229 107),(R u107 Z2229 107)⟩,Z3202,(R Z5167 u78 78)⟩⟩,⟨⟨⟨(R u76 (R u72 Z172 72) 76),Z5489,(R u76 (R u72 Z172 72) 76),(R u76 (R u72 Z172 72) 76)⟩,⟨Z1338,(R (R (R Z7319 u16 16) u64 64) u128 128),Z1338,Z1338⟩,(R u113 Z2549 113),Z3799⟩,⟨⟨(R u65 Z437 65),Z5818,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1754,(R (R Z7445 u31 31) u92 92),Z1754,Z1754⟩,Z2762,Z4290⟩,⟨⟨Z922,(R (R (R Z6778 u16 16) u64 64) u128 128),Z922,Z922⟩,⟨Z2048,(R (R Z7626 u64 64) u128 128),Z2048,Z2048⟩,Z2984,(R Z5067 u78 78)⟩,⟨⟨Z1108,(R (R Z7094 u64 64) u128 128),Z1108,Z1108⟩,⟨(R u43 Z2250 43),(R (R Z7851 u64 64) u128 128),(R u43 Z2250 43),(R u43 Z2250 43)⟩,Z3317,(R Z5189 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z5295,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u23 Z1158 23),Z7198,(R u23 Z1158 23),(R u23 Z1158 23)⟩,(R u46 (R u45 Z2331 45) 46),Z3491⟩,⟨⟨(R u65 Z237 65),Z5630,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u27 Z1420 27),(R (R Z7358 u16 16) u92 92),(R u27 Z1420 27),(R u27 Z1420 27)⟩,Z2646,Z3864⟩,⟨⟨(R u76 Z593 76),Z5863,(R u76 Z593 76),(R u76 Z593 76)⟩,⟨Z1844,(R (R Z7500 u64 64) u128 128),Z1844,Z1844⟩,Z2818,Z4466⟩,⟨⟨Z995,(R Z6918 u16 16),Z995,Z995⟩,⟨(R u72 Z2090 72),(R (R Z7681 u64 64) u128 128),(R u72 Z2090 72),(R u72 Z2090 72)⟩,(R u107 Z3033 107),(R Z5097 u78 78)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z5347,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1216,Z7246,Z1216,Z1216⟩,(R (R Z2484 u110 110) u128 128),Z3596⟩,⟨⟨(R u72 Z331 72),Z5764,(R u72 Z331 72),(R u72 Z331 72)⟩,⟨(R (R Z1569 u78 78) u93 93),(R (R (R Z7396 u16 16) u64 64) u128 128),(R (R Z1569 u78 78) u93 93),(R (R Z1569 u78 78) u93 93)⟩,Z2672,(R Z4132 u78 78)⟩,⟨⟨(R (R (R Z746 u13 13) u16 16) u47 47),Z6306,(R (R (R Z746 u13 13) u16 16) u47 47),(R (R (R Z746 u13 13) u16 16) u47 47)⟩,⟨(R u109 Z1924 109),Z7553,(R u109 Z1924 109),(R u109 Z1924 109)⟩,Z2867,Z4648⟩,⟨⟨Z1019,Z6953,Z1019,Z1019⟩,⟨(R Z2203 u110 110),(R (R Z7732 u64 64) u128 128),(R Z2203 u110 110),(R Z2203 u110 110)⟩,(R Z3102 u92 92),(R Z5149 u78 78)⟩⟩,⟨⟨⟨Z87,Z5439,Z87,Z87⟩,⟨Z1307,(R (R Z7297 u16 16) u92 92),Z1307,Z1307⟩,(R u113 Z2518 113),Z3683⟩,⟨⟨(R u72 Z393 72),Z5787,(R u72 Z393 72),(R u72 Z393 72)⟩,⟨Z1654,(R Z7424 u92 92),Z1654,Z1654⟩,(R u113 Z2719 113),(R Z4182 u78 78)⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z6530 u64 64) u128 128),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z2006,(R (R Z7588 u30 30) u92 92),Z2006,Z2006⟩,Z2946,Z4708⟩,⟨⟨(R (R Z1090 u87 87) u93 93),(R Z6997 u92 92),(R (R Z1090 u87 87) u93 93),(R (R Z1090 u87 87) u93 93)⟩,⟨(R u107 Z2234 107),(R (R (R Z7795 u30 30) u64 64) u128 128),(R u107 Z2234 107),(R u107 Z2234 107)⟩,(R (R Z3210 u110 110) u128 128),(R Z5176 u78 78)⟩⟩,⟨⟨⟨(R u76 (R u72 Z178 72) 76),Z5497,(R u76 (R u72 Z178 72) 76),(R u76 (R u72 Z178 72) 76)⟩,⟨Z1343,(R (R Z7323 u16 16) u30 30),Z1343,Z1343⟩,(R u113 Z2553 113),Z3816⟩,⟨⟨(R Z483 u12 12),Z5828,(R Z483 u12 12),(R Z483 u12 12)⟩,⟨Z1770,(R Z7451 u92 92),Z1770,Z1770⟩,Z2774,Z4320⟩,⟨⟨Z933,Z6788,Z933,Z933⟩,⟨Z2052,(R (R Z7632 u64 64) u128 128),Z2052,Z2052⟩,Z2988,(R Z5071 u78 78)⟩,⟨⟨Z1126,(R Z7132 u92 92),Z1126,Z1126⟩,(R u107 (R u76 Z2272 76) 107),Z3351,Z5203⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z5305,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u23 Z1167 23),Z7215,(R u23 Z1167 23),(R u23 Z1167 23)⟩,(R u46 (R u45 Z2335 45) 46),Z3546⟩,⟨⟨(R Z270 u8 8),Z5644,(R Z270 u8 8),(R Z270 u8 8)⟩,⟨Z1428,(R (R Z7366 u16 16) u30 30),Z1428,Z1428⟩,Z2652,Z3875⟩,⟨⟨(R u76 Z609 76),Z5867,(R u76 Z609 76),(R u76 Z609 76)⟩,⟨Z1861,(R (R Z7511 u64 64) u128 128),Z1861,Z1861⟩,(R Z2835 u87 87),Z4568⟩,⟨⟨Z1000,(R Z6925 u16 16),Z1000,Z1000⟩,⟨(R u72 Z2094 72),(R (R Z7687 u64 64) u128 128),(R u72 Z2094 72),(R u72 Z2094 72)⟩,Z3052,(R Z5101 u78 78)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z5377,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u72 Z1241 72),(R Z7253 u92 92),(R u72 Z1241 72),(R u72 Z1241 72)⟩,(R u113 Z2506 113),Z3617⟩,⟨⟨(R u72 Z380 72),Z5769,(R u72 Z380 72),(R u72 Z380 72)⟩,⟨(R (R (R Z1620 u87 87) u91 91) u93 93),Z7405,(R (R (R Z1620 u87 87) u91 91) u93 93),(R (R (R Z1620 u87 87) u91 91) u93 93)⟩,Z2676,(R Z4152 u78 78)⟩,⟨⟨Z773,Z6326,Z773,Z773⟩,⟨(R u109 Z1936 109),(R (R Z7565 u64 64) u128 128),(R u109 Z1936 109),(R u109 Z1936 109)⟩,Z2876,Z4680⟩,⟨⟨Z1027,(R Z6961 u92 92),Z1027,Z1027⟩,⟨(R u43 Z2213 43),(R (R (R (R Z7747 u31 31) u64 64) u92 92) u128 128),(R u43 Z2213 43),(R u43 Z2213 43)⟩,(R u109 Z3137 109),(R Z5153 u78 78)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z5474,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1315,(R Z7303 u16 16),Z1315,Z1315⟩,(R u49 Z2523 49),Z3719⟩,⟨⟨(R u72 Z399 72),Z5792,(R u72 Z399 72),(R u72 Z399 72)⟩,⟨(R (R Z1676 u92 92) u128 128),Z7430,(R (R Z1676 u92 92) u128 128),(R (R Z1676 u92 92) u128 128)⟩,Z2731,Z4216⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R (R Z6568 u64 64) u92 92) u128 128),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R Z2021 u47 47),(R (R (R Z7596 u64 64) u92 92) u128 128),(R Z2021 u47 47),(R Z2021 u47 47)⟩,Z2965,Z4728⟩,⟨⟨Z1095,(R (R (R Z7008 u30 30) u64 64) u128 128),Z1095,Z1095⟩,⟨(R u107 Z2238 107),(R (R Z7826 u64 64) u128 128),(R u107 Z2238 107),(R u107 Z2238 107)⟩,(R (R (R Z3236 u31 31) u47 47) u64 64),(R Z5181 u78 78)⟩⟩,⟨⟨⟨(R u76 (R u72 Z185 72) 76),Z5502,(R u76 (R u72 Z185 72) 76),(R u76 (R u72 Z185 72) 76)⟩,⟨Z1353,(R Z7328 u16 16),Z1353,Z1353⟩,(R u113 Z2557 113),Z3829⟩,⟨⟨(R u76 Z499 76),Z5839,(R u76 Z499 76),(R u76 Z499 76)⟩,⟨Z1779,(R Z7458 u30 30),Z1779,Z1779⟩,Z2780,Z4350⟩,⟨⟨Z972,(R (R Z6805 u64 64) u128 128),Z972,Z972⟩,⟨Z2060,Z7641,Z2060,Z2060⟩,Z2993,(R Z5082 u78 78)⟩,⟨⟨Z1135,(R (R Z7169 u64 64) u128 128),Z1135,Z1135⟩,(R u107 Z2276 107),Z3375,Z5237⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z5314,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u23 Z1202 23),Z7227,(R u23 Z1202 23),(R u23 Z1202 23)⟩,(R u46 (R u45 Z2339 45) 46),Z3574⟩,⟨⟨(R u72 Z285 72),Z5754,(R u72 Z285 72),(R u72 Z285 72)⟩,⟨(R (R (R (R u29 (R Z1489 u13 13) 29) u30 30) u31 31) u61 61),(R Z7379 u16 16),(R (R (R (R u29 (R Z1489 u13 13) 29) u30 30) u31 31) u61 61),(R (R (R (R u29 (R Z1489 u13 13) 29) u30 30) u31 31) u61 61)⟩,Z2663,Z3883⟩,⟨⟨(R (R u76 Z615 76) u92 92),Z6044,(R (R u76 Z615 76) u92 92),(R (R u76 Z615 76) u92 92)⟩,⟨Z1879,(R (R Z7523 u31 31) u92 92),Z1879,Z1879⟩,(R Z2839 u87 87),Z4580⟩,⟨⟨Z1004,Z6933,Z1004,Z1004⟩,⟨(R u109 (R u107 Z2139 107) 109),(R Z7695 u92 92),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,(R Z3075 u64 64),(R Z5120 u78 78)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z5409,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u72 Z1246 72),(R (R Z7277 u64 64) u128 128),(R u72 Z1246 72),(R u72 Z1246 72)⟩,(R u113 Z2510 113),Z3633⟩,⟨⟨(R u72 Z385 72),Z5778,(R u72 Z385 72),(R u72 Z385 72)⟩,⟨Z1625,Z7412,Z1625,Z1625⟩,Z2680,(R Z4166 u78 78)⟩,⟨⟨(R u76 Z809 76),(R (R Z6348 u64 64) u128 128),(R u76 Z809 76),(R u76 Z809 76)⟩,⟨Z1962,Z7574,Z1962,Z1962⟩,(R Z2890 u128 128),Z4692⟩,⟨⟨(R Z1036 u92 92),(R (R Z6970 u64 64) u128 128),(R Z1036 u92 92),(R Z1036 u92 92)⟩,⟨(R (R u43 (R Z2225 u41 41) 43) u47 47),(R (R (R Z7762 u64 64) u92 92) u128 128),(R (R u43 (R Z2225 u41 41) 43) u47 47),(R (R u43 (R Z2225 u41 41) 43) u47 47)⟩,Z3158,(R Z5159 u78 78)⟩⟩,⟨⟨⟨(R Z164 u8 8),Z5480,(R Z164 u8 8),(R Z164 u8 8)⟩,⟨Z1322,(R (R Z7310 u16 16) u92 92),Z1322,Z1322⟩,(R u49 Z2528 49),Z3762⟩,⟨⟨(R u72 Z403 72),Z5803,(R u72 Z403 72),(R u72 Z403 72)⟩,⟨(R u113 (R u65 Z1720 65) 113),Z7438,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,Z2754,Z4246⟩,⟨⟨Z904,(R (R (R Z6628 u31 31) u64 64) u128 128),Z904,Z904⟩,⟨Z2043,(R (R (R Z7604 u30 30) u64 64) u128 128),Z2043,Z2043⟩,Z2976,(R Z5058 u78 78)⟩,⟨⟨Z1101,(R (R Z7033 u64 64) u128 128),Z1101,Z1101⟩,⟨Z2242,(R (R Z7845 u64 64) u128 128),Z2242,Z2242⟩,(R Z3258 u128 128),(R Z5185 u78 78)⟩⟩,⟨⟨⟨(R u1 Z200 1),Z5610,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R (R u27 Z1381 27) u31 31),(R (R (R Z7342 u16 16) u64 64) u128 128),(R (R u27 Z1381 27) u31 31),(R (R u27 Z1381 27) u31 31)⟩,(R u113 Z2603 113),Z3849⟩,⟨⟨Z512,Z5853,Z512,Z512⟩,⟨Z1784,Z7475,Z1784,Z1784⟩,Z2785,Z4358⟩,⟨⟨(R Z986 u91 91),(R (R (R Z6847 u64 64) u92 92) u128 128),(R Z986 u91 91),(R Z986 u91 91)⟩,⟨Z2076,(R Z7646 u92 92),Z2076,Z2076⟩,Z2997,(R Z5086 u78 78)⟩,⟨⟨Z1143,(R Z7184 u16 16),Z1143,Z1143⟩,(R u109 Z2322 109),Z3418,Z5244⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z5276,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u23 Z1152 23),Z7191,(R u23 Z1152 23),(R u23 Z1152 23)⟩,(R u109 Z2327 109),Z3463⟩,⟨⟨(R u65 Z231 65),Z5616,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R u27 Z1415 27),(R (R (R Z7353 u16 16) u30 30) u92 92),(R u27 Z1415 27),(R u27 Z1415 27)⟩,(R u113 Z2617 113),Z3861⟩,⟨⟨(R u107 Z551 107),Z5859,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R u107 Z1828 107),(R (R Z7487 u64 64) u128 128),(R u107 Z1828 107),(R u107 Z1828 107)⟩,(R u23 Z2797 23),Z4450⟩,⟨⟨Z992,Z6913,Z992,Z992⟩,⟨(R u72 Z2084 72),(R Z7656 u30 30),(R u72 Z2084 72),(R u72 Z2084 72)⟩,(R u43 (R u27 Z3018 27) 43),(R Z5094 u78 78)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z5325,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u23 Z1210 23),(R Z7238 u92 92),(R u23 Z1210 23),(R u23 Z1210 23)⟩,(R (R (R Z2460 u16 16) u47 47) u64 64),Z3591⟩,⟨⟨(R u23 Z320 23),Z5761,(R u23 Z320 23),(R u23 Z320 23)⟩,⟨Z1563,(R (R (R Z7391 u16 16) u64 64) u128 128),Z1563,Z1563⟩,Z2669,(R Z4126 u78 78)⟩,⟨⟨(R (R Z665 u78 78) u93 93),(R (R Z6258 u16 16) u30 30),(R (R Z665 u78 78) u93 93),(R (R Z665 u78 78) u93 93)⟩,⟨Z1888,(R (R (R Z7538 u30 30) u64 64) u128 128),Z1888,Z1888⟩,Z2847,Z4620⟩,⟨⟨Z1009,Z6940,Z1009,Z1009⟩,⟨Z2197,(R (R (R Z7711 u31 31) u64 64) u128 128),Z2197,Z2197⟩,(R Z3099 u128 128),(R Z5125 u78 78)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z5435,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R (R Z1302 u91 91) u93 93),(R Z7294 u16 16),(R (R Z1302 u91 91) u93 93),(R (R Z1302 u91 91) u93 93)⟩,(R u113 Z2515 113),Z3654⟩,⟨⟨(R u72 Z390 72),Z5784,(R u72 Z390 72),(R u72 Z390 72)⟩,⟨(R (R (R Z1650 u16 16) u31 31) u64 64),Z7421,(R (R (R Z1650 u16 16) u31 31) u64 64),(R (R (R Z1650 u16 16) u31 31) u64 64)⟩,(R u113 Z2712 113),(R Z4176 u78 78)⟩,⟨⟨(R u76 (R u72 Z820 72) 76),(R (R Z6492 u64 64) u128 128),(R u76 (R u72 Z820 72) 76),(R u76 (R u72 Z820 72) 76)⟩,⟨(R Z1993 u110 110),Z7584,(R Z1993 u110 110),(R Z1993 u110 110)⟩,(R u113 Z2934 113),Z4702⟩,⟨⟨(R u29 (R u23 Z1044 23) 29),(R (R Z6981 u64 64) u128 128),(R u29 (R u23 Z1044 23) 29),(R u29 (R u23 Z1044 23) 29)⟩,⟨(R u107 Z2230 107),(R (R (R (R Z7775 u30 30) u31 31) u64 64) u128 128),(R u107 Z2230 107),(R u107 Z2230 107)⟩,(R (R Z3205 u110 110) u128 128),(R Z5170 u78 78)⟩⟩,⟨⟨⟨(R u72 Z173 72),Z5491,(R u72 Z173 72),(R u72 Z173 72)⟩,⟨Z1339,(R Z7320 u16 16),Z1339,Z1339⟩,(R u113 Z2550 113),Z3800⟩,⟨⟨(R u65 Z440 65),Z5819,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1755,(R Z7447 u92 92),Z1755,Z1755⟩,Z2768,Z4294⟩,⟨⟨Z930,Z6779,Z930,Z930⟩,⟨Z2049,Z7628,Z2049,Z2049⟩,Z2985,(R Z5068 u78 78)⟩,⟨⟨Z1111,(R (R Z7106 u64 64) u128 128),Z1111,Z1111⟩,(R u107 Z2269 107),Z3324,(R Z5190 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z5298,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u23 Z1160 23),Z7200,(R u23 Z1160 23),(R u23 Z1160 23)⟩,(R u46 (R u45 Z2332 45) 46),Z3493⟩,⟨⟨(R u65 Z239 65),Z5633,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u27 Z1422 27),(R (R (R (R Z7361 u16 16) u64 64) u92 92) u128 128),(R u27 Z1422 27),(R u27 Z1422 27)⟩,Z2647,Z3866⟩,⟨⟨(R u76 Z602 76),Z5864,(R u76 Z602 76),(R u76 Z602 76)⟩,⟨Z1849,(R Z7502 u92 92),Z1849,Z1849⟩,Z2819,Z4468⟩,⟨⟨Z996,(R Z6919 u16 16),Z996,Z996⟩,⟨(R u72 Z2091 72),Z7683,(R u72 Z2091 72),(R u72 Z2091 72)⟩,(R u107 Z3037 107),(R Z5098 u78 78)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z5350,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1219,(R (R Z7247 u64 64) u128 128),Z1219,Z1219⟩,(R (R Z2485 u110 110) u128 128),Z3613⟩,⟨⟨(R u72 Z333 72),Z5766,(R u72 Z333 72),(R u72 Z333 72)⟩,⟨(R (R Z1570 u78 78) u93 93),Z7399,(R (R Z1570 u78 78) u93 93),(R (R Z1570 u78 78) u93 93)⟩,Z2673,(R Z4138 u78 78)⟩,⟨⟨(R (R (R (R Z747 u13 13) u16 16) u31 31) u47 47),(R Z6310 u92 92),(R (R (R (R Z747 u13 13) u16 16) u31 31) u47 47),(R (R (R (R Z747 u13 13) u16 16) u31 31) u47 47)⟩,⟨(R u109 Z1925 109),Z7558,(R u109 Z1925 109),(R u109 Z1925 109)⟩,Z2870,Z4656⟩,⟨⟨Z1021,(R (R Z6958 u64 64) u128 128),Z1021,Z1021⟩,⟨(R Z2204 u110 110),(R (R (R Z7733 u30 30) u31 31) u92 92),(R Z2204 u110 110),(R Z2204 u110 110)⟩,(R (R Z3103 u92 92) u128 128),(R Z5150 u78 78)⟩⟩,⟨⟨⟨(R u1 Z91 1),Z5440,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1309,(R (R Z7298 u16 16) u30 30),Z1309,Z1309⟩,(R u113 Z2519 113),Z3684⟩,⟨⟨(R u72 Z394 72),Z5788,(R u72 Z394 72),(R u72 Z394 72)⟩,⟨Z1659,(R Z7425 u30 30),Z1659,Z1659⟩,(R u113 Z2720 113),(R Z4184 u78 78)⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R Z6532 u64 64) u128 128),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R (R Z2017 u37 37) u47 47),(R (R Z7589 u31 31) u92 92),(R (R Z2017 u37 37) u47 47),(R (R Z2017 u37 37) u47 47)⟩,Z2958,Z4712⟩,⟨⟨(R Z1091 u87 87),(R (R (R Z7000 u64 64) u92 92) u128 128),(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨(R u107 Z2235 107),(R (R (R Z7796 u30 30) u64 64) u128 128),(R u107 Z2235 107),(R u107 Z2235 107)⟩,Z3211,(R Z5178 u78 78)⟩⟩,⟨⟨⟨(R u72 Z179 72),Z5499,(R u72 Z179 72),(R u72 Z179 72)⟩,⟨Z1350,(R Z7325 u16 16),Z1350,Z1350⟩,(R u113 Z2554 113),Z3817⟩,⟨⟨(R Z485 u12 12),Z5830,(R Z485 u12 12),(R Z485 u12 12)⟩,⟨Z1772,(R (R (R Z7452 u64 64) u92 92) u128 128),Z1772,Z1772⟩,Z2775,Z4336⟩,⟨⟨Z934,(R (R Z6792 u64 64) u128 128),Z934,Z934⟩,⟨Z2054,(R Z7633 u92 92),Z2054,Z2054⟩,Z2989,(R Z5073 u78 78)⟩,⟨⟨Z1129,(R (R Z7137 u30 30) u31 31),Z1129,Z1129⟩,(R u107 Z2273 107),Z3352,Z5206⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z5306,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R (R u23 Z1170 23) u31 31),Z7216,(R (R u23 Z1170 23) u31 31),(R (R u23 Z1170 23) u31 31)⟩,(R u46 (R u45 Z2336 45) 46),Z3547⟩,⟨⟨Z272,Z5645,Z272,Z272⟩,⟨Z1431,(R (R Z7368 u16 16) u30 30),Z1431,Z1431⟩,Z2653,Z3880⟩,⟨⟨(R (R u76 Z612 76) u92 92),Z5868,(R (R u76 Z612 76) u92 92),(R (R u76 Z612 76) u92 92)⟩,⟨Z1862,(R Z7512 u92 92),Z1862,Z1862⟩,(R Z2836 u87 87),Z4570⟩,⟨⟨Z1001,(R Z6927 u16 16),Z1001,Z1001⟩,⟨(R u72 Z2095 72),(R (R Z7688 u30 30) u92 92),(R u72 Z2095 72),(R u72 Z2095 72)⟩,Z3067,(R Z5117 u78 78)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z5378,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1242,(R Z7255 u92 92),Z1242,Z1242⟩,(R u113 Z2507 113),Z3618⟩,⟨⟨(R u72 Z381 72),Z5772,(R u72 Z381 72),(R u72 Z381 72)⟩,⟨(R (R Z1621 u91 91) u93 93),Z7406,(R (R Z1621 u91 91) u93 93),(R (R Z1621 u91 91) u93 93)⟩,Z2677,(R Z4156 u78 78)⟩,⟨⟨Z774,Z6328,Z774,Z774⟩,⟨Z1939,Z7567,Z1939,Z1939⟩,Z2885,Z4684⟩,⟨⟨Z1028,(R Z6962 u30 30),Z1028,Z1028⟩,⟨(R u43 Z2214 43),(R (R (R Z7753 u64 64) u92 92) u128 128),(R u43 Z2214 43),(R u43 Z2214 43)⟩,(R u109 Z3139 109),(R Z5154 u78 78)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z5476,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1316,(R Z7305 u16 16),Z1316,Z1316⟩,(R u49 Z2524 49),Z3722⟩,⟨⟨(R u72 Z400 72),Z5797,(R u72 Z400 72),(R u72 Z400 72)⟩,⟨(R (R Z1677 u92 92) u128 128),Z7432,(R (R Z1677 u92 92) u128 128),(R (R Z1677 u92 92) u128 128)⟩,Z2734,Z4220⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z6588 u30 30),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z2032,(R (R Z7597 u30 30) u31 31),Z2032,Z2032⟩,Z2970,Z4730⟩,⟨⟨Z1096,Z7023,Z1096,Z1096⟩,⟨(R u107 Z2239 107),(R (R Z7829 u64 64) u128 128),(R u107 Z2239 107),(R u107 Z2239 107)⟩,(R (R (R Z3237 u31 31) u47 47) u61 61),(R Z5182 u78 78)⟩⟩,⟨⟨⟨(R u72 Z186 72),Z5503,(R u72 Z186 72),(R u72 Z186 72)⟩,⟨(R Z1354 u92 92),(R Z7330 u16 16),(R Z1354 u92 92),(R Z1354 u92 92)⟩,(R u113 Z2558 113),Z3830⟩,⟨⟨(R u76 Z500 76),Z5842,(R u76 Z500 76),(R u76 Z500 76)⟩,⟨Z1780,(R (R (R Z7460 u30 30) u64 64) u128 128),Z1780,Z1780⟩,Z2781,Z4352⟩,⟨⟨(R (R Z983 u87 87) u91 91),Z6824,(R (R Z983 u87 87) u91 91),(R (R Z983 u87 87) u91 91)⟩,⟨Z2061,(R (R Z7642 u64 64) u128 128),Z2061,Z2061⟩,Z2994,(R Z5083 u78 78)⟩,⟨⟨Z1138,(R (R Z7171 u64 64) u128 128),Z1138,Z1138⟩,(R u107 (R u76 Z2277 76) 107),Z3378,Z5239⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z5317,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u23 Z1203 23),(R Z7228 u92 92),(R u23 Z1203 23),(R u23 Z1203 23)⟩,(R u109 (R u107 Z2409 107) 109),Z3575⟩,⟨⟨(R u72 Z286 72),Z5755,(R u72 Z286 72),(R u72 Z286 72)⟩,⟨(R (R (R (R u29 (R Z1490 u13 13) 29) u30 30) u31 31) u61 61),(R (R (R Z7382 u16 16) u64 64) u128 128),(R (R (R (R u29 (R Z1490 u13 13) 29) u30 30) u31 31) u61 61),(R (R (R (R u29 (R Z1490 u13 13) 29) u30 30) u31 31) u61 61)⟩,Z2664,Z3884⟩,⟨⟨(R (R u76 Z616 76) u92 92),(R Z6068 u30 30),(R (R u76 Z616 76) u92 92),(R (R u76 Z616 76) u92 92)⟩,⟨Z1884,(R Z7525 u92 92),Z1884,Z1884⟩,Z2840,Z4600⟩,⟨⟨Z1005,Z6934,Z1005,Z1005⟩,⟨(R u109 (R u107 Z2140 107) 109),(R (R (R Z7696 u64 64) u92 92) u128 128),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,Z3076,(R Z5121 u78 78)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z5410,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u72 Z1247 72),(R (R Z7286 u64 64) u128 128),(R u72 Z1247 72),(R u72 Z1247 72)⟩,(R u113 Z2511 113),Z3637⟩,⟨⟨(R u72 Z386 72),Z5779,(R u72 Z386 72),(R u72 Z386 72)⟩,⟨(R (R (R Z1646 u16 16) u30 30) u31 31),(R Z7413 u92 92),(R (R (R Z1646 u16 16) u30 30) u31 31),(R (R (R Z1646 u16 16) u30 30) u31 31)⟩,Z2681,(R Z4168 u78 78)⟩,⟨⟨(R u76 Z810 76),Z6452,(R u76 Z810 76),(R u76 Z810 76)⟩,⟨Z1976,Z7576,Z1976,Z1976⟩,(R Z2892 u128 128),Z4694⟩,⟨⟨(R Z1037 u92 92),Z6971,(R Z1037 u92 92),(R Z1037 u92 92)⟩,⟨(R u107 Z2226 107),(R (R (R Z7765 u64 64) u92 92) u128 128),(R u107 Z2226 107),(R u107 Z2226 107)⟩,(R (R (R Z3180 u30 30) u61 61) u64 64),(R Z5160 u78 78)⟩⟩,⟨⟨⟨(R Z165 u12 12),Z5483,(R Z165 u12 12),(R Z165 u12 12)⟩,⟨Z1323,(R (R Z7312 u16 16) u31 31),Z1323,Z1323⟩,(R u49 Z2529 49),Z3763⟩,⟨⟨(R u72 Z404 72),Z5807,(R u72 Z404 72),(R u72 Z404 72)⟩,⟨(R u113 (R u65 Z1723 65) 113),Z7440,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,Z2756,Z4248⟩,⟨⟨Z906,(R Z6715 u16 16),Z906,Z906⟩,⟨Z2044,(R (R (R Z7611 u31 31) u64 64) u128 128),Z2044,Z2044⟩,Z2978,(R Z5060 u78 78)⟩,⟨⟨Z1102,(R (R Z7036 u64 64) u128 128),Z1102,Z1102⟩,⟨(R u43 Z2245 43),(R (R Z7847 u64 64) u128 128),(R u43 Z2245 43),(R u43 Z2245 43)⟩,(R Z3260 u128 128),(R Z5186 u78 78)⟩⟩,⟨⟨⟨(R u65 Z221 65),Z5612,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R (R u27 Z1382 27) u31 31),(R (R Z7344 u16 16) u30 30),(R (R u27 Z1382 27) u31 31),(R (R u27 Z1382 27) u31 31)⟩,(R u113 Z2604 113),Z3854⟩,⟨⟨(R u43 (R u27 Z531 27) 43),Z5854,(R u43 (R u27 Z531 27) 43),(R u43 (R u27 Z531 27) 43)⟩,⟨(R u43 Z1789 43),(R (R Z7478 u64 64) u128 128),(R u43 Z1789 43),(R u43 Z1789 43)⟩,Z2786,Z4360⟩,⟨⟨(R (R Z988 u87 87) u91 91),(R (R Z6868 u64 64) u128 128),(R (R Z988 u87 87) u91 91),(R (R Z988 u87 87) u91 91)⟩,⟨Z2078,(R Z7647 u92 92),Z2078,Z2078⟩,Z2998,(R Z5087 u78 78)⟩,⟨⟨Z1144,(R Z7186 u16 16),Z1144,Z1144⟩,(R u109 Z2323 109),Z3420,Z5269⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z5286,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u23 Z1154 23),(R Z7192 u92 92),(R u23 Z1154 23),(R u23 Z1154 23)⟩,(R (R u109 Z2328 109) u110 110),Z3464⟩,⟨⟨(R u65 Z232 65),Z5620,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u27 Z1417 27),(R (R (R Z7354 u16 16) u31 31) u92 92),(R u27 Z1417 27),(R u27 Z1417 27)⟩,Z2628,Z3862⟩,⟨⟨(R u107 Z556 107),Z5860,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1833,(R (R Z7488 u64 64) u128 128),Z1833,Z1833⟩,(R u23 Z2807 23),Z4452⟩,⟨⟨Z993,(R (R Z6916 u64 64) u128 128),Z993,Z993⟩,⟨(R u72 Z2085 72),(R Z7664 u31 31),(R u72 Z2085 72),(R u72 Z2085 72)⟩,(R u107 Z3028 107),(R Z5095 u78 78)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z5326,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1212,Z7242,Z1212,Z1212⟩,(R (R Z2482 u110 110) u128 128),Z3593⟩,⟨⟨(R u72 Z328 72),Z5762,(R u72 Z328 72),(R u72 Z328 72)⟩,⟨(R (R Z1566 u78 78) u93 93),(R Z7393 u16 16),(R (R Z1566 u78 78) u93 93),(R (R Z1566 u78 78) u93 93)⟩,Z2670,(R Z4128 u78 78)⟩,⟨⟨(R (R (R Z692 u13 13) u16 16) u30 30),Z6302,(R (R (R Z692 u13 13) u16 16) u30 30),(R (R (R Z692 u13 13) u16 16) u30 30)⟩,⟨Z1889,(R (R (R Z7545 u31 31) u64 64) u128 128),Z1889,Z1889⟩,Z2853,Z4632⟩,⟨⟨Z1016,Z6942,Z1016,Z1016⟩,⟨Z2201,(R (R Z7726 u64 64) u128 128),Z2201,Z2201⟩,(R (R Z3100 u92 92) u128 128),(R Z5126 u78 78)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z5437,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z1304 u91 91),(R Z7295 u16 16),(R Z1304 u91 91),(R Z1304 u91 91)⟩,(R u113 Z2516 113),Z3656⟩,⟨⟨(R u72 Z391 72),Z5785,(R u72 Z391 72),(R u72 Z391 72)⟩,⟨(R (R (R Z1651 u16 16) u30 30) u64 64),(R (R Z7422 u64 64) u128 128),(R (R (R Z1651 u16 16) u30 30) u64 64),(R (R (R Z1651 u16 16) u30 30) u64 64)⟩,(R u113 Z2714 113),(R Z4178 u78 78)⟩,⟨⟨(R u76 (R u72 Z821 72) 76),Z6510,(R u76 (R u72 Z821 72) 76),(R u76 (R u72 Z821 72) 76)⟩,⟨(R Z1994 u110 110),Z7586,(R Z1994 u110 110),(R Z1994 u110 110)⟩,(R u113 Z2937 113),Z4704⟩,⟨⟨Z1078,Z6988,Z1078,Z1078⟩,⟨(R u107 Z2232 107),(R Z7787 u30 30),(R u107 Z2232 107),(R u107 Z2232 107)⟩,(R (R Z3207 u110 110) u128 128),(R Z5172 u78 78)⟩⟩,⟨⟨⟨(R u76 Z175 76),Z5494,(R u76 Z175 76),(R u76 Z175 76)⟩,⟨Z1341,(R Z7321 u16 16),Z1341,Z1341⟩,(R u113 Z2551 113),Z3811⟩,⟨⟨Z455,Z5823,Z455,Z455⟩,⟨Z1756,(R Z7448 u92 92),Z1756,Z1756⟩,Z2771,Z4310⟩,⟨⟨Z931,Z6781,Z931,Z931⟩,⟨Z2050,(R (R Z7629 u64 64) u128 128),Z2050,Z2050⟩,Z2986,(R Z5069 u78 78)⟩,⟨⟨Z1114,(R (R Z7117 u64 64) u128 128),Z1114,Z1114⟩,(R u107 Z2270 107),Z3326,(R Z5192 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z5299,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u23 Z1161 23),(R (R Z7201 u64 64) u128 128),(R u23 Z1161 23),(R u23 Z1161 23)⟩,(R u46 (R u45 Z2333 45) 46),Z3496⟩,⟨⟨Z247,Z5638,Z247,Z247⟩,⟨Z1424,(R (R (R Z7362 u16 16) u30 30) u31 31),Z1424,Z1424⟩,Z2648,Z3868⟩,⟨⟨(R u76 Z604 76),Z5865,(R u76 Z604 76),(R u76 Z604 76)⟩,⟨Z1853,Z7506,Z1853,Z1853⟩,Z2821,Z4560⟩,⟨⟨Z998,(R Z6920 u16 16),Z998,Z998⟩,⟨Z2092,(R (R Z7684 u64 64) u128 128),Z2092,Z2092⟩,(R u107 Z3042 107),(R Z5099 u78 78)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z5351,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z1227 u8 8),(R (R Z7249 u31 31) u92 92),(R Z1227 u8 8),(R Z1227 u8 8)⟩,(R Z2486 u128 128),Z3614⟩,⟨⟨(R u72 Z335 72),Z5767,(R u72 Z335 72),(R u72 Z335 72)⟩,⟨Z1608,(R Z7401 u92 92),Z1608,Z1608⟩,Z2674,(R Z4140 u78 78)⟩,⟨⟨(R (R (R (R Z748 u13 13) u16 16) u31 31) u47 47),(R Z6316 u30 30),(R (R (R (R Z748 u13 13) u16 16) u31 31) u47 47),(R (R (R (R Z748 u13 13) u16 16) u31 31) u47 47)⟩,⟨(R u109 Z1930 109),(R (R Z7560 u64 64) u128 128),(R u109 Z1930 109),(R u109 Z1930 109)⟩,Z2872,Z4674⟩,⟨⟨Z1022,Z6959,Z1022,Z1022⟩,⟨Z2205,(R (R Z7738 u30 30) u92 92),Z2205,Z2205⟩,(R (R Z3104 u92 92) u128 128),(R Z5151 u78 78)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z5442,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1310,(R (R Z7299 u16 16) u31 31),Z1310,Z1310⟩,(R u113 Z2521 113),Z3688⟩,⟨⟨(R u72 Z396 72),Z5789,(R u72 Z396 72),(R u72 Z396 72)⟩,⟨Z1665,Z7428,Z1665,Z1665⟩,(R u113 Z2725 113),(R Z4186 u78 78)⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z6546 u92 92),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R (R Z2018 u37 37) u47 47),(R Z7592 u92 92),(R (R Z2018 u37 37) u47 47),(R (R Z2018 u37 37) u47 47)⟩,Z2959,Z4716⟩,⟨⟨(R Z1093 u93 93),(R Z7004 u30 30),(R Z1093 u93 93),(R Z1093 u93 93)⟩,⟨(R u107 Z2236 107),(R (R (R Z7807 u31 31) u64 64) u128 128),(R u107 Z2236 107),(R u107 Z2236 107)⟩,(R (R (R (R Z3234 u31 31) u47 47) u61 61) u64 64),(R Z5179 u78 78)⟩⟩,⟨⟨⟨(R u76 Z181 76),Z5500,(R u76 Z181 76),(R u76 Z181 76)⟩,⟨Z1351,(R Z7326 u16 16),Z1351,Z1351⟩,(R u113 Z2555 113),Z3823⟩,⟨⟨(R u76 Z488 76),Z5831,(R u76 Z488 76),(R u76 Z488 76)⟩,⟨Z1774,(R Z7456 u30 30),Z1774,Z1774⟩,Z2776,Z4338⟩,⟨⟨Z936,Z6794,Z936,Z936⟩,⟨Z2055,(R Z7635 u31 31),Z2055,Z2055⟩,Z2990,(R Z5075 u78 78)⟩,⟨⟨Z1132,(R (R (R Z7144 u30 30) u64 64) u128 128),Z1132,Z1132⟩,(R u107 Z2274 107),Z3357,Z5209⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z5307,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R (R u23 Z1173 23) u31 31),Z7223,(R (R u23 Z1173 23) u31 31),(R (R u23 Z1173 23) u31 31)⟩,(R u46 (R u45 Z2337 45) 46),Z3564⟩,⟨⟨(R u72 Z276 72),Z5646,(R u72 Z276 72),(R u72 Z276 72)⟩,⟨(R (R (R u29 (R Z1487 u13 13) 29) u30 30) u31 31),(R (R (R (R Z7369 u16 16) u30 30) u64 64) u128 128),(R (R (R u29 (R Z1487 u13 13) 29) u30 30) u31 31),(R (R (R u29 (R Z1487 u13 13) 29) u30 30) u31 31)⟩,Z2654,Z3881⟩,⟨⟨(R u76 Z613 76),Z5872,(R u76 Z613 76),(R u76 Z613 76)⟩,⟨Z1866,(R Z7513 u30 30),Z1866,Z1866⟩,(R Z2837 u87 87),Z4572⟩,⟨⟨Z1002,(R Z6928 u16 16),Z1002,Z1002⟩,⟨Z2096,(R Z7691 u92 92),Z2096,Z2096⟩,(R Z3073 u64 64),(R Z5118 u78 78)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z5379,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u72 Z1243 72),(R (R (R Z7256 u64 64) u92 92) u128 128),(R u72 Z1243 72),(R u72 Z1243 72)⟩,(R u113 Z2508 113),Z3619⟩,⟨⟨(R u72 Z382 72),Z5774,(R u72 Z382 72),(R u72 Z382 72)⟩,⟨(R (R Z1623 u87 87) u91 91),(R (R Z7410 u64 64) u128 128),(R (R Z1623 u87 87) u91 91),(R (R Z1623 u87 87) u91 91)⟩,Z2678,(R Z4160 u78 78)⟩,⟨⟨Z775,Z6334,Z775,Z775⟩,⟨Z1943,(R Z7568 u92 92),Z1943,Z1943⟩,(R Z2888 u128 128),Z4688⟩,⟨⟨Z1031,Z6965,Z1031,Z1031⟩,⟨(R u43 Z2222 43),(R Z7754 u92 92),(R u43 Z2222 43),(R u43 Z2222 43)⟩,(R u109 Z3143 109),(R Z5155 u78 78)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z5477,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1317,(R (R (R Z7306 u16 16) u64 64) u128 128),Z1317,Z1317⟩,(R u49 Z2525 49),Z3756⟩,⟨⟨(R u72 Z401 72),Z5798,(R u72 Z401 72),(R u72 Z401 72)⟩,⟨(R u49 (R u1 Z1688 1) 49),(R (R Z7433 u64 64) u128 128),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,Z2749,Z4234⟩,⟨⟨Z883,(R Z6616 u31 31),Z883,Z883⟩,⟨Z2034,(R Z7599 u30 30),Z2034,Z2034⟩,Z2971,Z4732⟩,⟨⟨Z1098,(R (R Z7026 u64 64) u128 128),Z1098,Z1098⟩,⟨(R u107 Z2240 107),(R (R Z7832 u64 64) u128 128),(R u107 Z2240 107),(R u107 Z2240 107)⟩,Z3250,(R Z5183 u78 78)⟩⟩,⟨⟨⟨(R u76 Z187 76),Z5505,(R u76 Z187 76),(R u76 Z187 76)⟩,⟨(R u27 Z1362 27),(R (R (R Z7331 u16 16) u64 64) u128 128),(R u27 Z1362 27),(R u27 Z1362 27)⟩,(R u49 Z2579 49),Z3847⟩,⟨⟨(R u76 Z501 76),Z5843,(R u76 Z501 76),(R u76 Z501 76)⟩,⟨Z1781,(R (R (R Z7467 u31 31) u64 64) u128 128),Z1781,Z1781⟩,Z2783,Z4354⟩,⟨⟨(R (R Z984 u87 87) u91 91),(R (R Z6828 u64 64) u128 128),(R (R Z984 u87 87) u91 91),(R (R Z984 u87 87) u91 91)⟩,⟨Z2063,(R (R Z7643 u30 30) u92 92),Z2063,Z2063⟩,Z2995,(R Z5084 u78 78)⟩,⟨⟨Z1139,(R Z7173 u16 16),Z1139,Z1139⟩,(R u107 (R u76 Z2278 76) 107),Z3380,Z5240⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z5321,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u23 Z1205 23),(R Z7230 u31 31),(R u23 Z1205 23),(R u23 Z1205 23)⟩,(R u109 (R u107 Z2419 107) 109),Z3578⟩,⟨⟨(R u72 Z289 72),Z5756,(R u72 Z289 72),(R u72 Z289 72)⟩,⟨Z1556,(R (R (R Z7387 u16 16) u64 64) u128 128),Z1556,Z1556⟩,Z2665,Z3885⟩,⟨⟨(R (R u76 Z617 76) u92 92),(R Z6070 u31 31),(R (R u76 Z617 76) u92 92),(R (R u76 Z617 76) u92 92)⟩,⟨Z1885,(R Z7526 u92 92),Z1885,Z1885⟩,Z2841,Z4604⟩,⟨⟨Z1006,Z6935,Z1006,Z1006⟩,⟨(R u109 (R u107 Z2141 107) 109),(R (R Z7697 u30 30) u31 31),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,(R Z3077 u64 64),(R Z5122 u78 78)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z5411,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z1249 u87 87),(R (R Z7289 u64 64) u128 128),(R Z1249 u87 87),(R Z1249 u87 87)⟩,(R u113 Z2512 113),Z3639⟩,⟨⟨(R u72 Z387 72),Z5780,(R u72 Z387 72),(R u72 Z387 72)⟩,⟨(R (R (R Z1647 u30 30) u31 31) u64 64),(R Z7414 u30 30),(R (R (R Z1647 u30 30) u31 31) u64 64),(R (R (R Z1647 u30 30) u31 31) u64 64)⟩,(R u49 Z2682 49),(R Z4170 u78 78)⟩,⟨⟨(R u72 Z811 72),(R Z6456 u92 92),(R u72 Z811 72),(R u72 Z811 72)⟩,⟨Z1981,(R (R Z7577 u64 64) u128 128),Z1981,Z1981⟩,(R u49 Z2902 49),Z4696⟩,⟨⟨(R Z1040 u92 92),(R Z6972 u92 92),(R Z1040 u92 92),(R Z1040 u92 92)⟩,⟨(R u107 Z2227 107),(R (R (R Z7768 u64 64) u92 92) u128 128),(R u107 Z2227 107),(R u107 Z2227 107)⟩,Z3191,(R Z5163 u78 78)⟩⟩,⟨⟨⟨(R (R Z166 u8 8) u12 12),Z5485,(R (R Z166 u8 8) u12 12),(R (R Z166 u8 8) u12 12)⟩,⟨Z1327,(R Z7315 u16 16),Z1327,Z1327⟩,(R u49 Z2530 49),Z3764⟩,⟨⟨(R u72 Z405 72),Z5809,(R u72 Z405 72),(R u72 Z405 72)⟩,⟨Z1731,Z7442,Z1731,Z1731⟩,Z2757,Z4252⟩,⟨⟨Z920,(R Z6766 u16 16),Z920,Z920⟩,⟨Z2046,Z7619,Z2046,Z2046⟩,Z2979,(R Z5063 u78 78)⟩,⟨⟨Z1105,(R Z7055 u16 16),Z1105,Z1105⟩,⟨(R u43 Z2247 43),(R (R Z7848 u64 64) u128 128),(R u43 Z2247 43),(R u43 Z2247 43)⟩,(R Z3261 u128 128),(R Z5187 u78 78)⟩⟩,⟨⟨⟨(R u65 Z225 65),Z5613,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R (R u27 Z1383 27) u31 31),(R (R Z7345 u16 16) u31 31),(R (R u27 Z1383 27) u31 31),(R (R u27 Z1383 27) u31 31)⟩,(R u113 Z2605 113),Z3858⟩,⟨⟨(R u107 (R u76 Z542 76) 107),Z5855,(R u107 (R u76 Z542 76) 107),(R u107 (R u76 Z542 76) 107)⟩,⟨(R u107 Z1815 107),(R (R Z7482 u64 64) u128 128),(R u107 Z1815 107),(R u107 Z1815 107)⟩,Z2787,Z4366⟩,⟨⟨Z989,(R (R Z6877 u64 64) u128 128),Z989,Z989⟩,⟨(R u72 Z2079 72),(R Z7648 u92 92),(R u72 Z2079 72),(R u72 Z2079 72)⟩,Z2999,(R Z5089 u78 78)⟩,⟨⟨Z1146,(R (R (R Z7187 u16 16) u64 64) u128 128),Z1146,Z1146⟩,(R u109 Z2324 109),Z3451,Z5272⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z5289,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u23 Z1155 23),Z7196,(R u23 Z1155 23),(R u23 Z1155 23)⟩,(R u46 (R u45 Z2330 45) 46),Z3465⟩,⟨⟨(R u65 Z233 65),Z5627,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u27 Z1418 27),(R (R Z7357 u16 16) u92 92),(R u27 Z1418 27),(R u27 Z1418 27)⟩,Z2645,Z3863⟩,⟨⟨(R u76 Z592 76),Z5861,(R u76 Z592 76),(R u76 Z592 76)⟩,⟨Z1837,Z7489,Z1837,Z1837⟩,Z2815,Z4458⟩,⟨⟨Z994,(R Z6917 u16 16),Z994,Z994⟩,⟨(R u72 Z2088 72),(R Z7665 u31 31),(R u72 Z2088 72),(R u72 Z2088 72)⟩,(R u107 Z3031 107),(R Z5096 u78 78)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z5342,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1214,Z7244,Z1214,Z1214⟩,(R Z2483 u110 110),Z3595⟩,⟨⟨(R u72 Z330 72),Z5763,(R u72 Z330 72),(R u72 Z330 72)⟩,⟨(R (R Z1568 u78 78) u93 93),(R (R (R Z7394 u16 16) u64 64) u128 128),(R (R Z1568 u78 78) u93 93),(R (R Z1568 u78 78) u93 93)⟩,Z2671,(R Z4130 u78 78)⟩,⟨⟨Z724,Z6304,Z724,Z724⟩,⟨(R u109 Z1918 109),Z7552,(R u109 Z1918 109),(R u109 Z1918 109)⟩,(R Z2865 u64 64),Z4636⟩,⟨⟨Z1018,(R (R Z6945 u64 64) u128 128),Z1018,Z1018⟩,⟨(R Z2202 u110 110),(R (R Z7729 u64 64) u128 128),(R Z2202 u110 110),(R Z2202 u110 110)⟩,(R (R Z3101 u92 92) u128 128),(R Z5148 u78 78)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z5438,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z1305 u93 93),(R Z7296 u16 16),(R Z1305 u93 93),(R Z1305 u93 93)⟩,(R u113 Z2517 113),Z3680⟩,⟨⟨(R u72 Z392 72),Z5786,(R u72 Z392 72),(R u72 Z392 72)⟩,⟨Z1653,Z7423,Z1653,Z1653⟩,(R u113 Z2718 113),(R Z4180 u78 78)⟩,⟨⟨(R u76 Z822 76),Z6520,(R u76 Z822 76),(R u76 Z822 76)⟩,⟨(R Z1995 u110 110),(R (R Z7587 u64 64) u128 128),(R Z1995 u110 110),(R Z1995 u110 110)⟩,Z2942,Z4706⟩,⟨⟨(R (R Z1089 u87 87) u93 93),(R (R Z6991 u64 64) u128 128),(R (R Z1089 u87 87) u93 93),(R (R Z1089 u87 87) u93 93)⟩,⟨(R u107 Z2233 107),(R (R (R Z7793 u30 30) u64 64) u128 128),(R u107 Z2233 107),(R u107 Z2233 107)⟩,(R (R Z3208 u110 110) u128 128),(R Z5173 u78 78)⟩⟩,⟨⟨⟨(R u76 Z176 76),Z5496,(R u76 Z176 76),(R u76 Z176 76)⟩,⟨Z1342,(R (R Z7322 u16 16) u92 92),Z1342,Z1342⟩,(R u113 Z2552 113),Z3813⟩,⟨⟨Z459,Z5824,Z459,Z459⟩,⟨Z1768,(R Z7449 u92 92),Z1768,Z1768⟩,Z2772,Z4318⟩,⟨⟨Z932,(R Z6783 u92 92),Z932,Z932⟩,⟨Z2051,(R (R Z7631 u64 64) u128 128),Z2051,Z2051⟩,Z2987,(R Z5070 u78 78)⟩,⟨⟨Z1123,(R Z7119 u30 30),Z1123,Z1123⟩,(R u107 Z2271 107),Z3328,Z5193⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z5304,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u23 Z1164 23),(R Z7206 u30 30),(R u23 Z1164 23),(R u23 Z1164 23)⟩,(R u46 (R u45 Z2334 45) 46),Z3540⟩,⟨⟨Z267,Z5643,Z267,Z267⟩,⟨Z1426,(R (R Z7365 u16 16) u30 30),Z1426,Z1426⟩,Z2651,Z3874⟩,⟨⟨(R u76 Z606 76),Z5866,(R u76 Z606 76),(R u76 Z606 76)⟩,⟨Z1858,Z7507,Z1858,Z1858⟩,Z2834,Z4562⟩,⟨⟨Z999,(R (R Z6923 u16 16) u30 30),Z999,Z999⟩,⟨(R u72 Z2093 72),(R (R Z7686 u64 64) u128 128),(R u72 Z2093 72),(R u72 Z2093 72)⟩,(R Z3047 u91 91),(R Z5100 u78 78)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z5376,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u72 Z1239 72),(R Z7251 u92 92),(R u72 Z1239 72),(R u72 Z1239 72)⟩,(R u49 Z2490 49),Z3616⟩,⟨⟨(R Z352 u87 87),Z5768,(R Z352 u87 87),(R Z352 u87 87)⟩,⟨(R (R (R Z1619 u87 87) u91 91) u93 93),(R Z7402 u30 30),(R (R (R Z1619 u87 87) u91 91) u93 93),(R (R (R Z1619 u87 87) u91 91) u93 93)⟩,Z2675,(R Z4150 u78 78)⟩,⟨⟨Z772,(R Z6320 u31 31),Z772,Z772⟩,⟨(R u109 Z1931 109),(R (R Z7563 u64 64) u128 128),(R u109 Z1931 109),(R u109 Z1931 109)⟩,Z2873,Z4676⟩,⟨⟨Z1025,Z6960,Z1025,Z1025⟩,⟨(R Z2206 u110 110),(R (R (R (R Z7740 u30 30) u64 64) u92 92) u128 128),(R Z2206 u110 110),(R Z2206 u110 110)⟩,(R u109 Z3134 109),(R Z5152 u78 78)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z5468,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1311,(R Z7302 u16 16),Z1311,Z1311⟩,Z2522,Z3716⟩,⟨⟨(R u72 Z398 72),Z5791,(R u72 Z398 72),(R u72 Z398 72)⟩,⟨(R (R Z1674 u92 92) u128 128),Z7429,(R (R Z1674 u92 92) u128 128),(R (R Z1674 u92 92) u128 128)⟩,(R u113 Z2726 113),(R Z4188 u78 78)⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z6556 u92 92),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R (R Z2020 u37 37) u47 47),(R Z7593 u92 92),(R (R Z2020 u37 37) u47 47),(R (R Z2020 u37 37) u47 47)⟩,Z2962,Z4720⟩,⟨⟨(R (R Z1094 u87 87) u93 93),(R Z7005 u30 30),(R (R Z1094 u87 87) u93 93),(R (R Z1094 u87 87) u93 93)⟩,⟨(R u107 Z2237 107),(R (R (R Z7816 u31 31) u64 64) u128 128),(R u107 Z2237 107),(R u107 Z2237 107)⟩,(R (R (R (R Z3235 u31 31) u47 47) u61 61) u64 64),(R Z5180 u78 78)⟩⟩,⟨⟨⟨(R u76 (R u72 Z184 72) 76),Z5501,(R u76 (R u72 Z184 72) 76),(R u76 (R u72 Z184 72) 76)⟩,⟨Z1352,(R Z7327 u16 16),Z1352,Z1352⟩,(R u113 Z2556 113),Z3828⟩,⟨⟨(R u76 Z489 76),Z5838,(R u76 Z489 76),(R u76 Z489 76)⟩,⟨Z1778,(R Z7457 u30 30),Z1778,Z1778⟩,Z2777,Z4344⟩,⟨⟨(R u27 (R u23 Z941 23) 27),Z6801,(R u27 (R u23 Z941 23) 27),(R u27 (R u23 Z941 23) 27)⟩,⟨Z2057,Z7639,Z2057,Z2057⟩,Z2991,(R Z5078 u78 78)⟩,⟨⟨Z1134,(R (R Z7166 u64 64) u128 128),Z1134,Z1134⟩,(R u107 (R u76 Z2275 76) 107),Z3359,Z5217⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z5310,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1201,(R (R Z7226 u64 64) u128 128),Z1201,Z1201⟩,(R u46 (R u45 Z2338 45) 46),Z3572⟩,⟨⟨(R u72 Z277 72),Z5753,(R u72 Z277 72),(R u72 Z277 72)⟩,⟨(R (R (R (R u29 Z1488 29) u30 30) u31 31) u61 61),(R (R (R (R Z7376 u16 16) u31 31) u64 64) u128 128),(R (R (R (R u29 Z1488 29) u30 30) u31 31) u61 61),(R (R (R (R u29 Z1488 29) u30 30) u31 31) u61 61)⟩,Z2659,Z3882⟩,⟨⟨(R (R u76 Z614 76) u92 92),Z6042,(R (R u76 Z614 76) u92 92),(R (R u76 Z614 76) u92 92)⟩,⟨Z1877,(R (R Z7521 u64 64) u128 128),Z1877,Z1877⟩,(R Z2838 u87 87),Z4574⟩,⟨⟨Z1003,(R (R (R Z6931 u16 16) u64 64) u128 128),Z1003,Z1003⟩,⟨(R u109 (R u107 Z2129 107) 109),(R Z7693 u92 92),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,(R Z3074 u64 64),(R Z5119 u78 78)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z5403,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u72 Z1244 72),(R (R (R Z7271 u31 31) u64 64) u128 128),(R u72 Z1244 72),(R u72 Z1244 72)⟩,(R u113 Z2509 113),Z3620⟩,⟨⟨(R u72 Z384 72),Z5776,(R u72 Z384 72),(R u72 Z384 72)⟩,⟨(R (R (R Z1624 u87 87) u91 91) u93 93),Z7411,(R (R (R Z1624 u87 87) u91 91) u93 93),(R (R (R Z1624 u87 87) u91 91) u93 93)⟩,Z2679,(R Z4164 u78 78)⟩,⟨⟨(R u76 (R u72 Z808 72) 76),Z6336,(R u76 (R u72 Z808 72) 76),(R u76 (R u72 Z808 72) 76)⟩,⟨Z1959,(R Z7570 u31 31),Z1959,Z1959⟩,Z2889,Z4690⟩,⟨⟨Z1034,Z6967,Z1034,Z1034⟩,⟨(R u43 Z2224 43),(R Z7760 u92 92),(R u43 Z2224 43),(R u43 Z2224 43)⟩,(R u109 Z3145 109),(R Z5156 u78 78)⟩⟩,⟨⟨⟨Z141,Z5478,Z141,Z141⟩,⟨Z1321,(R Z7307 u16 16),Z1321,Z1321⟩,(R u49 Z2527 49),Z3758⟩,⟨⟨(R u72 Z402 72),Z5802,(R u72 Z402 72),(R u72 Z402 72)⟩,⟨(R u113 (R u65 Z1714 65) 113),(R Z7434 u92 92),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,Z2750,Z4236⟩,⟨⟨Z894,(R (R (R Z6626 u31 31) u64 64) u128 128),Z894,Z894⟩,⟨Z2038,(R Z7601 u30 30),Z2038,Z2038⟩,Z2973,(R Z5057 u78 78)⟩,⟨⟨Z1099,Z7027,Z1099,Z1099⟩,⟨(R u107 Z2241 107),(R (R Z7839 u64 64) u128 128),(R u107 Z2241 107),(R u107 Z2241 107)⟩,Z3252,(R Z5184 u78 78)⟩⟩,⟨⟨⟨(R u1 Z195 1),Z5608,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u27 Z1364 27),(R Z7339 u16 16),(R u27 Z1364 27),(R u27 Z1364 27)⟩,(R u113 Z2602 113),Z3848⟩,⟨⟨(R Z510 u78 78),Z5845,(R Z510 u78 78),(R Z510 u78 78)⟩,⟨Z1782,(R (R Z7473 u64 64) u128 128),Z1782,Z1782⟩,Z2784,Z4356⟩,⟨⟨(R Z985 u87 87),(R Z6829 u92 92),(R Z985 u87 87),(R Z985 u87 87)⟩,⟨Z2066,(R (R Z7644 u31 31) u92 92),Z2066,Z2066⟩,Z2996,(R Z5085 u78 78)⟩,⟨⟨Z1140,(R Z7175 u16 16),Z1140,Z1140⟩,(R u109 Z2319 109),Z3417,Z5242⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),Z5322,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u23 Z1206 23),Z7234,(R u23 Z1206 23),(R u23 Z1206 23)⟩,(R u109 (R u107 Z2420 107) 109),Z3579⟩,⟨⟨(R Z298 u78 78),Z5757,(R Z298 u78 78),(R Z298 u78 78)⟩,⟨Z1558,(R Z7388 u16 16),Z1558,Z1558⟩,Z2666,Z3886⟩,⟨⟨(R u109 Z657 109),(R Z6072 u31 31),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1886,(R (R (R Z7530 u64 64) u92 92) u128 128),Z1886,Z1886⟩,Z2843,Z4608⟩,⟨⟨Z1007,(R Z6936 u92 92),Z1007,Z1007⟩,⟨Z2155,(R Z7702 u30 30),Z2155,Z2155⟩,(R Z3078 u64 64),(R Z5123 u78 78)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z5417,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u29 (R u27 Z1255 27) 29),(R (R Z7292 u64 64) u128 128),(R u29 (R u27 Z1255 27) 29),(R u29 (R u27 Z1255 27) 29)⟩,(R u113 Z2513 113),Z3641⟩,⟨⟨(R u72 Z388 72),Z5781,(R u72 Z388 72),(R u72 Z388 72)⟩,⟨(R (R (R (R Z1648 u16 16) u30 30) u31 31) u64 64),Z7417,(R (R (R (R Z1648 u16 16) u30 30) u31 31) u64 64),(R (R (R (R Z1648 u16 16) u30 30) u31 31) u64 64)⟩,(R u49 Z2688 49),(R Z4172 u78 78)⟩,⟨⟨(R u72 Z812 72),(R Z6458 u30 30),(R u72 Z812 72),(R u72 Z812 72)⟩,⟨(R Z1990 u110 110),(R Z7578 u92 92),(R Z1990 u110 110),(R Z1990 u110 110)⟩,(R u113 Z2921 113),Z4698⟩,⟨⟨(R Z1041 u92 92),(R Z6973 u30 30),(R Z1041 u92 92),(R Z1041 u92 92)⟩,⟨(R u107 Z2228 107),(R (R Z7770 u30 30) u31 31),(R u107 Z2228 107),(R u107 Z2228 107)⟩,Z3193,(R Z5166 u78 78)⟩⟩,⟨⟨⟨(R (R Z167 u8 8) u12 12),Z5486,(R (R Z167 u8 8) u12 12),(R (R Z167 u8 8) u12 12)⟩,⟨(R Z1330 u30 30),(R Z7316 u16 16),(R Z1330 u30 30),(R Z1330 u30 30)⟩,(R u49 Z2532 49),Z3794⟩,⟨⟨(R u1 Z414 1),Z5810,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1742,(R (R Z7443 u64 64) u128 128),Z1742,Z1742⟩,Z2759,Z4274⟩,⟨⟨Z921,(R Z6775 u16 16),Z921,Z921⟩,⟨Z2047,(R (R Z7622 u64 64) u128 128),Z2047,Z2047⟩,Z2983,(R Z5065 u78 78)⟩,⟨⟨Z1107,(R (R Z7081 u64 64) u128 128),Z1107,Z1107⟩,⟨(R u43 Z2248 43),(R (R Z7850 u64 64) u128 128),(R u43 Z2248 43),(R u43 Z2248 43)⟩,(R Z3262 u128 128),(R Z5188 u78 78)⟩⟩,⟨⟨⟨(R u65 Z226 65),Z5614,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R (R u27 Z1385 27) u31 31),(R Z7349 u16 16),(R (R u27 Z1385 27) u31 31),(R (R u27 Z1385 27) u31 31)⟩,(R u113 Z2614 113),Z3859⟩,⟨⟨(R u107 (R u76 Z545 76) 107),Z5856,(R u107 (R u76 Z545 76) 107),(R u107 (R u76 Z545 76) 107)⟩,⟨(R u107 Z1819 107),Z7484,(R u107 Z1819 107),(R u107 Z1819 107)⟩,Z2795,Z4368⟩,⟨⟨Z990,Z6904,Z990,Z990⟩,⟨(R u72 Z2082 72),(R (R (R Z7651 u64 64) u92 92) u128 128),(R u72 Z2082 72),(R u72 Z2082 72)⟩,(R u43 Z3005 43),(R Z5092 u78 78)⟩,⟨⟨(R u23 Z1149 23),Z7189,(R u23 Z1149 23),(R u23 Z1149 23)⟩,(R u109 Z2325 109),Z3460,Z5274⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p18221 ok18221)
