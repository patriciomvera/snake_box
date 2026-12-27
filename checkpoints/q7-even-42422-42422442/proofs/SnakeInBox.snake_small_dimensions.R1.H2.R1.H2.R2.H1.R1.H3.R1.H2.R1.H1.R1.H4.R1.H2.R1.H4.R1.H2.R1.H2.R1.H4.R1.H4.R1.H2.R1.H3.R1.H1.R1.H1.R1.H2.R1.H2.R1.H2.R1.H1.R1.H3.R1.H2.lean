import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1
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
private def s36388 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3440927) (lf 936853186835775550) (lf 57349)) (node (lf 8191210140077751713934) (lf 109964249595968) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 125907840344261) (lf 810734798640676894) (lf 125907840344261) (lf 125907840344261)) (node (lf 1990887) (lf 1004396186398179364) (lf 1990887) (lf 1990887))) (node (node (lf 79791760605864921497911300) (lf 3440975) (lf 1044926379994841126) (lf 79791760605864921497911300)) (node (lf 11342766217) (lf 810727102059282448) (lf 11342766217) (lf 11342766217)) (node (lf 44535388872717) (lf 6715425585324827770924) (lf 44535388872717) (lf 44535388872717)) (node (lf 1925227) (lf 1099000917376532542) (lf 1925227) (lf 1925227))) (node (node (lf 918828891648401540) (lf 3506557) (lf 1062963873886077008) (lf 918828891648401540)) (node (lf 133602810945683) (lf 810731500105793560) (lf 133602810945683) (lf 133602810945683)) (node (lf 62127843418129) (lf 7600878312461798129716) (lf 62127843418129) (lf 62127843418129)) (node (lf 16443662515) (lf 7674728314962298044424) (lf 16443662515) (lf 16443662515))) (node (node (lf 1237015) (lf 918841536971112478) (lf 1237015) (lf 1237015)) (node (lf 103916399648939) (lf 819754091852234780) (lf 103916399648939) (lf 103916399648939)) (node (lf 680011) (lf 7600977402648716738632) (lf 680011) (lf 680011)) (node (lf 14020088513050675347548) (lf 6567779558648170446862) (lf 14020088513050675347548) (lf 14020088513050675347548)))) (node (node (node (lf 1204363) (lf 3195179) (lf 6567788577942053109796) (lf 1204363)) (node (lf 1400995) (lf 954873085252239432) (lf 1400995) (lf 1400995)) (node (lf 13893181639) (lf 900806791725056030) (lf 13893181639) (lf 13893181639)) (node (lf 7315693605) (lf 950373881725190182) (lf 7315693605) (lf 7315693605))) (node (node (lf 92919001391241) (lf 3391835) (lf 103365501976618) (lf 92919001391241)) (node (lf 129204227498123) (lf 8265060158517142978576) (lf 129204227498123) (lf 129204227498123)) (node (lf 114912724033677) (lf 12080119860) (lf 114912724033677) (lf 114912724033677)) (node (lf 9224444023324234301610) (lf 720654014831771656) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 927828394321764486) (lf 878301992559493136) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 12148170917) (lf 927825091357048856) (lf 12148170917) (lf 12148170917)) (node (lf 123709085524113) (lf 8264979114614571089974) (lf 123709085524113) (lf 123709085524113)) (node (lf 16980549875) (lf 1062937482385784844) (lf 16980549875) (lf 16980549875))) (node (node (lf 12282159239) (lf 12214255651) (lf 12282159239) (lf 12282159239)) (node (lf 9224218816401005428890) (lf 918836583665713180) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 2056403) (lf 1004392885984198664) (lf 2056403) (lf 2056403)) (node (lf 210014909153390) (lf 747687708834709540) (lf 210014909153390) (lf 210014909153390)))) (node (node (node (lf 13221568645) (lf 3506491) (lf 8560090981101837107236) (lf 13221568645)) (node (lf 6641602578041397330052) (lf 684626312492679184) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 99135754527527676485877768) (lf 94569274638376) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 7449944167) (lf 122607492333618) (lf 7449944167) (lf 7449944167))) (node (node (lf 9597722763) (lf 3342691) (lf 103366038847538) (lf 9597722763)) (node (lf 15906218155) (lf 1134990677302804504) (lf 15906218155) (lf 15906218155)) (node (lf 12322920481182758551622) (lf 112162668904506) (lf 12322920481182758551622) (lf 12322920481182758551622)) (node (lf 139104127590573) (lf 846766899026231304) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 114908697059465) (lf 954870333587488792) (lf 114908697059465) (lf 114908697059465)) (node (lf 93696104730988573316399126) (lf 819741997224149020) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 16443482325) (lf 900822184887844922) (lf 16443482325) (lf 16443482325)) (node (lf 2023543) (lf 7010528436916257636364) (lf 2023543) (lf 2023543))) (node (node (lf 1946378259) (lf 15033172003) (lf 1946378259) (lf 1946378259)) (node (lf 4362592311) (lf 927853678659469340) (lf 4362592311) (lf 4362592311)) (node (lf 8389369885) (lf 950363984375562252) (lf 8389369885) (lf 8389369885)) (node (lf 3211529) (lf 882796797167697958) (lf 3211529) (lf 3211529)))) (node (node (node (lf 10134610055) (lf 3211591) (lf 1098981674178215972) (lf 10134610055)) (node (lf 8486322021408760414342) (lf 92368640737296) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 1044949476249731208) (lf 9297996775047603634216) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 62129454227529) (lf 116011631607876) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 42334217805837) (lf 3482023) (lf 134153036005432) (lf 42334217805837)) (node (lf 1409192) (lf 7600833261072361553944) (lf 1409192) (lf 1409192)) (node (lf 1712209) (lf 116561923440716) (lf 1712209) (lf 1712209)) (node (lf 16040935654) (lf 103363220275208) (lf 16040935654) (lf 16040935654))) (node (node (lf 1269907) (lf 112163272884252) (lf 1269907) (lf 1269907)) (node (lf 35737953558553) (lf 927833887449874460) (lf 35737953558553) (lf 35737953558553)) (node (lf 1827015) (lf 954873077803057216) (lf 1827015) (lf 1827015)) (node (lf 8389615731) (lf 7674701295563557027852) (lf 8389615731) (lf 8389615731))) (node (node (lf 1302559) (lf 878304194132918326) (lf 1302559) (lf 1302559)) (node (lf 175926223028280) (lf 7822176178857304195102) (lf 175926223028280) (lf 175926223028280)) (node (lf 15101305041) (lf 122606553661476) (lf 15101305041) (lf 15101305041)) (node (lf 3457297) (lf 1044932980823097394) (lf 3457297) (lf 3457297))))) (node (node (node (node (lf 155655) (lf 3178789) (lf 1044942876427747396) (lf 155655)) (node (lf 123705863905425) (lf 113254932676643) (lf 123705863905425) (lf 123705863905425)) (node (lf 117111747289221) (lf 7379517371482252951582) (lf 117111747289221) (lf 117111747289221)) (node (lf 1925315) (lf 122606552809508) (lf 1925315) (lf 1925315))) (node (node (lf 84122371432583) (lf 3342673) (lf 882808892198256678) (lf 84122371432583)) (node (lf 15637749925) (lf 837748699823554576) (lf 15637749925) (lf 15637749925)) (node (lf 100344237589254090412032012) (lf 7527082324569524437036) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 7449960523) (lf 1062963868517163088) (lf 7449960523) (lf 7449960523))) (node (node (lf 9961593089371192508422) (lf 3408255) (lf 1071984267280367720) (lf 9961593089371192508422)) (node (lf 133603213598867) (lf 819738699360550936) (lf 133603213598867) (lf 133603213598867)) (node (lf 62128917192721) (lf 918833285130879028) (lf 62128917192721) (lf 62128917192721)) (node (lf 2007157) (lf 9002947931467330224136) (lf 2007157) (lf 2007157))) (node (node (lf 3691192343) (lf 1134996726899245086) (lf 3691192343) (lf 3691192343)) (node (lf 138001394393259) (lf 927840484519739420) (lf 138001394393259) (lf 138001394393259)) (node (lf 1007643) (lf 8265069196502723313736) (lf 1007643) (lf 1007643)) (node (lf 16980598973) (lf 846770197963816974) (lf 16980598973) (lf 16980598973)))) (node (node (node (lf 1597587) (lf 3326251) (lf 8560036937906308562980) (lf 1597587)) (node (lf 88253503491431971867082756) (lf 1008922875703066708) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 13893165191) (lf 1008893184392560670) (lf 13893165191) (lf 13893165191)) (node (lf 15906709733) (lf 122608164356138) (lf 15906709733) (lf 15906709733))) (node (node (lf 6198790635083801870468) (lf 3318163) (lf 1098971775351849002) (lf 6198790635083801870468)) (node (lf 8633913990596238000266) (lf 927820695592353808) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 130306960629957) (lf 138550545711156) (lf 130306960629957) (lf 130306960629957)) (node (lf 68727060930637) (lf 747685508200841224) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 44531361898509) (lf 1135014318145765392) (lf 44531361898509) (lf 44531361898509)) (node (lf 134702859460773) (lf 9298059816646293913624) (lf 134702859460773) (lf 134702859460773)) (node (lf 1008921229322158224) (lf 927841584031465526) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 139104664576181) (lf 738667308461096972) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 1261038683667218440) (lf 12482723875) (lf 1261038683667218440) (lf 1261038683667218440)) (node (lf 139100906021037) (lf 109955995140124) (lf 139100906021037) (lf 139100906021037)) (node (lf 2056347) (lf 122608164077576) (lf 2056347) (lf 2056347)) (node (lf 1720442135784570942) (lf 103365100175396) (lf 1720442135784570942) (lf 1720442135784570942)))) (node (node (node (lf 1351813) (lf 3408193) (lf 103365099323428) (lf 1351813)) (node (lf 8412526040113556504708) (lf 9663905808) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 110514274869385) (lf 11274813480) (lf 110514274869385) (lf 110514274869385)) (node (lf 6912794663) (lf 1099000916571226162) (lf 6912794663) (lf 6912794663))) (node (node (lf 10403045515) (lf 3309929) (lf 1071960077353467954) (lf 10403045515)) (node (lf 11611185293) (lf 6862900447727854010392) (lf 11611185293) (lf 11611185293)) (node (lf 12322920480632667160590) (lf 12483166266) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 1135037413930598572) (lf 8781388844198808289288) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 9731940489) (lf 107212987154460) (lf 9731940489) (lf 9731940489)) (node (lf 105015642742935) (lf 918821190502694940) (lf 105015642742935) (lf 105015642742935)) (node (lf 974937) (lf 1008908577555349562) (lf 974937) (lf 974937)) (node (lf 2023667) (lf 9002812825677532119052) (lf 2023667) (lf 2023667))) (node (node (lf 10671579283) (lf 917539) (lf 10671579283) (lf 10671579283)) (node (lf 4228341791) (lf 1135019264605519900) (lf 4228341791) (lf 4228341791)) (node (lf 14832804045) (lf 1062965519932293132) (lf 14832804045) (lf 14832804045)) (node (lf 3178765) (lf 801734202898137130) (lf 3178765) (lf 3178765)))) (node (node (node (lf 13356032135) (lf 3424585) (lf 9002866882067200196644) (lf 13356032135)) (node (lf 22542605918217) (lf 6715389541134645952528) (lf 22542605918217) (lf 22542605918217)) (node (lf 7181295691) (lf 1134999473396121640) (lf 7181295691) (lf 7181295691)) (node (lf 108807456308923179341512744) (lf 127557510332520) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 95117487743115) (lf 3195253) (lf 936856480001851448) (lf 95117487743115)) (node (lf 11544101008) (lf 98966247473176) (lf 11544101008) (lf 11544101008)) (node (lf 44535523155985) (lf 116562057658446) (lf 44535523155985) (lf 44535523155985)) (node (lf 131407344877774) (lf 1062924286098341896) (lf 131407344877774) (lf 131407344877774))) (node (node (lf 12147957907) (lf 13087146012) (lf 12147957907) (lf 12147957907)) (node (lf 31339638497305) (lf 94565516541980) (lf 31339638497305) (lf 31339638497305)) (node (lf 1630359) (lf 927853678659469376) (lf 1630359) (lf 1630359)) (node (lf 1007675) (lf 8707800028486463782924) (lf 1007675) (lf 1007675))) (node (node (lf 1288063580368977934) (lf 918841538581725238) (lf 1288063580368977934) (lf 1288063580368977934)) (node (lf 581699) (lf 98966650126366) (lf 581699) (lf 581699)) (node (lf 843877) (lf 14966587448) (lf 843877) (lf 843877)) (node (lf 3408153) (lf 104464342564920) (lf 3408153) (lf 3408153))))) (node (node (node (node (lf 1138821) (lf 3309861) (lf 1044949473497514064) (lf 1138821)) (node (lf 123156108132496) (lf 116561319460928) (lf 123156108132496) (lf 123156108132496)) (node (lf 8412670170696942895236) (lf 8264961087021922041886) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 8929278100447367282850) (lf 950373881590972452) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 110511187370119) (lf 3473749) (lf 7674701309857208188966) (lf 110511187370119)) (node (lf 1400875) (lf 927820693310537744) (lf 1400875) (lf 1400875)) (node (lf 100344827939109294114897932) (lf 7379517379178834346028) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 16846266603) (lf 1099008065611399276) (lf 16846266603) (lf 16846266603))) (node (node (lf 113809185431687) (lf 3539327) (lf 8560172060188781084734) (lf 113809185431687)) (node (lf 8929061900174174208146) (lf 837753097870065688) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 123709085573325) (lf 7600977391653600460852) (lf 123709085573325) (lf 123709085573325)) (node (lf 68727329300565) (lf 8781289767206029213708) (lf 68727329300565) (lf 68727329300565))) (node (node (lf 10268893331) (lf 819747502097350696) (lf 10268893331) (lf 10268893331)) (node (lf 105015911211163) (lf 900819985864507420) (lf 105015911211163) (lf 105015911211163)) (node (lf 1810635) (lf 8265069198701746569292) (lf 1810635) (lf 1810635)) (node (lf 16980549821) (lf 936852086116188174) (lf 16980549821) (lf 16980549821)))) (node (node (node (lf 2483101701) (lf 3227955) (lf 846770199440212004) (lf 2483101701)) (node (lf 88255274414894044026257412) (lf 1135023667417153620) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 40136939708425) (lf 8265042151815214858270) (lf 40136939708425) (lf 40136939708425)) (node (lf 16443613413) (lf 950373881993625642) (lf 16443613413) (lf 16443613413))) (node (node (lf 7379454317793767399558) (lf 3473761) (lf 1044938479052324906) (lf 7379454317793767399558)) (node (lf 59926403964965) (lf 711652306021744664) (lf 59926403964965) (lf 59926403964965)) (node (lf 8707854109071898132676) (lf 112162400469046) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 110016824881924623630630988) (lf 882793497022201864) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 1225023080250851336) (lf 774708756306296856) (lf 1225023080250851336) (lf 1225023080250851336)) (node (lf 1499191) (lf 8265096191712208519192) (lf 1499191) (lf 1499191)) (node (lf 1728707) (lf 7527172402059630149686) (lf 1728707) (lf 1728707)) (node (lf 16443547861) (lf 7674584201973245181964) (lf 16443547861) (lf 16443547861))) (node (node (lf 1261056277933662216) (lf 524323) (lf 1261056277933662216) (lf 1261056277933662216)) (node (lf 138551150198956) (lf 123151745286172) (lf 138551150198956) (lf 138551150198956)) (node (lf 6510321741) (lf 1044957718224109576) (lf 6510321741) (lf 6510321741)) (node (lf 3187075) (lf 1044925284241702948) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1006706695) (lf 3522881) (lf 1062939679261130788) (lf 1006706695)) (node (lf 10847144904496058220550) (lf 918813493921284112) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 128107132035269) (lf 7822230227550390878248) (lf 128107132035269) (lf 128107132035269)) (node (lf 15638257831) (lf 122608297689144) (lf 15638257831) (lf 15638257831))) (node (node (lf 13624500363) (lf 3244397) (lf 9002947954557074407474) (lf 13624500363)) (node (lf 15906218125) (lf 9297870665461944008728) (lf 15906218125) (lf 15906218125)) (node (lf 131405532717255) (lf 13825065024) (lf 131405532717255) (lf 131405532717255)) (node (lf 1957999) (lf 8560036922513145774088) (lf 1957999) (lf 1957999))) (node (node (lf 14026940557) (lf 1597468) (lf 14026940557) (lf 14026940557)) (node (lf 1107989974220161174) (lf 86868935032860) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 679959) (lf 9298059835337991585850) (lf 679959) (lf 679959)) (node (lf 16577781943) (lf 1062926485121597452) (lf 16577781943) (lf 16577781943))) (node (node (lf 12550627467) (lf 16912769148) (lf 12550627467) (lf 12550627467)) (node (lf 12819316918) (lf 1135020364117164060) (lf 12819316918) (lf 12819316918)) (node (lf 1827023) (lf 950352989393338382) (lf 1827023) (lf 1827023)) (node (lf 3326221) (lf 882798996190953514) (lf 3326221) (lf 3326221)))) (node (node (node (lf 40133315338247) (lf 3293515) (lf 8781587017975575740452) (lf 40133315338247)) (node (lf 57727112241161) (lf 9664200720) (lf 57727112241161) (lf 57727112241161)) (node (lf 13758980235) (lf 102266124582956) (lf 13758980235) (lf 13758980235)) (node (lf 15638257865) (lf 129757338894444) (lf 15638257865) (lf 15638257865))) (node (node (lf 112709673787525) (lf 3449251) (lf 1071971067906097208) (lf 112709673787525)) (node (lf 92484965266054652776169490) (lf 109961363914776) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 62128917192783) (lf 14227996756) (lf 62128917192783) (lf 62128917192783)) (node (lf 62129722695761) (lf 936852085713534984) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 14295441541) (lf 13087522846) (lf 14295441541) (lf 14295441541)) (node (lf 34638576115755) (lf 524316) (lf 34638576115755) (lf 34638576115755)) (node (lf 5973385289) (lf 954876376337989696) (lf 5973385289) (lf 5973385289)) (node (lf 16846315707) (lf 765699907113009166) (lf 16846315707) (lf 16846315707))) (node (node (lf 105014166282395) (lf 1135014320695902262) (lf 105014166282395) (lf 105014166282395)) (node (lf 1663171) (lf 109961766567966) (lf 1663171) (lf 1663171)) (node (lf 942183) (lf 116011631378500) (lf 942183) (lf 942183)) (node (lf 3375389) (lf 104466222415934) (lf 3375389) (lf 3375389))))) (node (node (node (node (lf 1138823) (lf 3227943) (lf 1071984265401319528) (lf 1138823)) (node (lf 352291) (lf 7516741696) (lf 352291) (lf 352291)) (node (lf 6912811079) (lf 7527109338470707314718) (lf 6912811079) (lf 6912811079)) (node (lf 7047258181) (lf 1098994318561935396) (lf 7047258181) (lf 7047258181))) (node (node (lf 110510650499205) (lf 3408215) (lf 8781695105466144456742) (lf 110510650499205)) (node (lf 90068884532266470469812234) (lf 7527172381168909221904) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 112713566560397) (lf 8264961094718503436332) (lf 112713566560397) (lf 112713566560397)) (node (lf 16040943819) (lf 846753704886501384) (lf 16040943819) (lf 16040943819))) (node (node (lf 711647915559436422) (lf 878288798419763216) (lf 8781695128555888640080) (lf 711647915559436422)) (node (lf 64325255864371) (lf 8264979098121896673304) (lf 64325255864371) (lf 64325255864371)) (node (lf 123709085573265) (lf 837769590544482358) (lf 123709085573265) (lf 123709085573265)) (node (lf 13724936101522781798452) (lf 801728703997820940) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 10671546515) (lf 810742501865848876) (lf 10671546515) (lf 10671546515)) (node (lf 7010609527555859234970) (lf 1008906378532012060) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 1827019) (lf 1008919573745631310) (lf 1827019) (lf 1827019)) (node (lf 139104664527037) (lf 7674728318260832927758) (lf 139104664527037) (lf 139104664527037)))) (node (node (node (lf 4630814725) (lf 3506487) (lf 801730897383931940) (lf 4630814725)) (node (lf 99517145063557) (lf 684626310076760080) (lf 99517145063557) (lf 99517145063557)) (node (lf 57729796874249) (lf 8265069173412979130398) (lf 57729796874249) (lf 57729796874249)) (node (lf 16443547813) (lf 1071972721200316458) (lf 16443547813) (lf 16443547813))) (node (node (lf 2885787659) (lf 3162467) (lf 8707718980185845383210) (lf 2885787659)) (node (lf 1351139264859242508) (lf 837753097467166744) (lf 1351139264859242508) (lf 1351139264859242508)) (node (lf 8707854107422429315212) (lf 12214730806) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 139104127639757) (lf 1071944681372106760) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 9731956877) (lf 878301993096364056) (lf 9731956877) (lf 9731956877)) (node (lf 31339772698647) (lf 9298167903037351002136) (lf 31339772698647) (lf 31339772698647)) (node (lf 102762974726248130400632900) (lf 9298077847537477845046) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 139104664461493) (lf 7674593209172499939340) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 10805780617) (lf 13423370312) (lf 10805780617) (lf 10805780617)) (node (lf 35738356244535) (lf 927851479636181020) (lf 35738356244535) (lf 35738356244535)) (node (lf 8389369941) (lf 950352989259120652) (lf 8389369941) (lf 8389369941)) (node (lf 3326211) (lf 765703206855852070) (lf 3326211) (lf 3326211)))) (node (node (node (lf 9597689991) (lf 3227973) (lf 936852087592583204) (lf 9597689991)) (node (lf 127005875298439) (lf 1134986279256293392) (lf 127005875298439) (lf 127005875298439)) (node (lf 1044949476249747652) (lf 8264961092519480180776) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 15503777959) (lf 129756532932664) (lf 15503777959) (lf 15503777959))) (node (node (lf 15944059559941) (lf 3342703) (lf 114361826410552) (lf 15944059559941)) (node (lf 130304812884109) (lf 6641602569237720039448) (lf 130304812884109) (lf 130304812884109)) (node (lf 8191291231262545068174) (lf 16912449600) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 7449960527) (lf 7674611221371986198536) (lf 7449960527) (lf 7449960527))) (node (node (lf 14027071633) (lf 102265520603164) (lf 14027071633) (lf 14027071633)) (node (lf 35737953558581) (lf 819747494782369820) (lf 35737953558581) (lf 35737953558581)) (node (lf 12618104419557378146326) (lf 8265096210403906191418) (lf 12618104419557378146326) (lf 12618104419557378146326)) (node (lf 2007273) (lf 936852085981970444) (lf 2007273) (lf 2007273))) (node (node (lf 156136825397274) (lf 98966985769012) (lf 156136825397274) (lf 156136825397274)) (node (lf 175926223028280) (lf 92369580261406) (lf 175926223028280) (lf 175926223028280)) (node (lf 1585320401323098192) (lf 1004407180038225934) (lf 1585320401323098192) (lf 1585320401323098192)) (node (lf 3293455) (lf 1071950180540858410) (lf 3293455) (lf 3293455)))) (node (node (node (lf 40134926016521) (lf 3457357) (lf 765703199876530214) (lf 40134926016521)) (node (lf 57728185999369) (lf 123154966773776) (lf 57728185999369) (lf 57728185999369)) (node (lf 8634004080183119200394) (lf 113261241024556) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 15638241449) (lf 134155385405556) (lf 15638241449) (lf 15638241449))) (node (node (lf 918813498284261508) (lf 3391869) (lf 936856487249707076) (lf 918813498284261508)) (node (lf 102816619602099) (lf 123155503644696) (lf 102816619602099) (lf 102816619602099)) (node (lf 62127843418185) (lf 16912449648) (lf 62127843418185) (lf 62127843418185)) (node (lf 1657386792662138960) (lf 7231979435594699227144) (lf 1657386792662138960) (lf 1657386792662138960))) (node (node (lf 116558434287748) (lf 837759151492251678) (lf 116558434287748) (lf 116558434287748)) (node (lf 105016045559987) (lf 14227767324) (lf 105016045559987) (lf 105016045559987)) (node (lf 5973286937) (lf 116555749425216) (lf 5973286937) (lf 5973286937)) (node (lf 14020088513050675347548) (lf 882793497424855054) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 8191075032088930599054) (lf 107214866481210) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 97926681079912863791333380) (lf 123155906297886) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1990885) (lf 129757338665068) (lf 1990885) (lf 1990885)) (node (lf 3490077) (lf 129754989854828) (lf 3490077) (lf 3490077)))))) (node (node (node (node (node (lf 90117) (lf 3473695) (lf 1062953976402378814) (lf 90117)) (node (lf 88521357598865) (lf 112155286831139) (lf 88521357598865) (lf 88521357598865)) (node (lf 112713432342661) (lf 8264952079822667284510) (lf 112713432342661) (lf 112713432342661)) (node (lf 1892547) (lf 950357388916310052) (lf 1892547) (lf 1892547))) (node (node (lf 79791760605869319544422404) (lf 3457359) (lf 1062940778772758566) (lf 79791760605869319544422404)) (node (lf 15637749927) (lf 6863008529720864587792) (lf 15637749927) (lf 15637749927)) (node (lf 59928820162573) (lf 6862999537914772619308) (lf 59928820162573) (lf 59928820162573)) (node (lf 7449976939) (lf 950373883738456132) (lf 7449976939) (lf 7449976939))) (node (node (lf 1171471) (lf 3539325) (lf 1071971073140834384) (lf 1171471)) (node (lf 102816619585683) (lf 7822230218754297856024) (lf 102816619585683) (lf 102816619585683)) (node (lf 62128917192777) (lf 7822239241346715402292) (lf 62128917192777) (lf 62128917192777)) (node (lf 16577880243) (lf 8560226073697495678984) (lf 16577880243) (lf 16577880243))) (node (node (lf 1677910035) (lf 954870333990141982) (lf 1677910035) (lf 1677910035)) (node (lf 103916399648923) (lf 98960341893148) (lf 103916399648923) (lf 103916399648923)) (node (lf 679963) (lf 8265060189303468556360) (lf 679963) (lf 679963)) (node (lf 1711436585663037532) (lf 846766899428884494) (lf 1711436585663037532) (lf 1711436585663037532)))) (node (node (node (lf 1335435) (lf 3244331) (lf 747687701855387684) (lf 1335435)) (node (lf 1466531) (lf 1135017070347386952) (lf 1466531) (lf 1466531)) (node (lf 15503794375) (lf 918821190502973470) (lf 15503794375) (lf 15503794375)) (node (lf 7852564549) (lf 950357389318963242) (lf 7852564549) (lf 7852564549))) (node (node (lf 110511187435657) (lf 3440987) (lf 882798990016839722) (lf 110511187435657)) (node (lf 837764100167843978) (lf 918813496337596432) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 130306960662733) (lf 116560312827956) (lf 130306960662733) (lf 130306960662733)) (node (lf 1941613) (lf 7010402333927667777544) (lf 1941613) (lf 1941613))) (node (node (lf 927828394254614662) (lf 878304191582781456) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 134702322573477) (lf 83570400428056) (lf 134702322573477) (lf 134702322573477)) (node (lf 1008921229322191048) (lf 9297996782744185028662) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 16443662549) (lf 1071944681640542220) (lf 16443662549) (lf 16443662549))) (node (node (lf 1253401) (lf 12215148598) (lf 1253401) (lf 1253401)) (node (lf 9224227823600260169882) (lf 927843783054671900) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1728667) (lf 950352988990685192) (lf 1728667) (lf 1728667)) (node (lf 210014909153342) (lf 765702107344224292) (lf 210014909153342) (lf 210014909153342)))) (node (node (node (lf 1155205) (lf 3522875) (lf 8707664933691781955620) (lf 1155205)) (node (lf 8412526040113757855906) (lf 8264825971336519286800) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 99135754527527676485861384) (lf 6641602578033813061672) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 7047274535) (lf 116011094655026) (lf 7047274535) (lf 7047274535))) (node (node (lf 10403029131) (lf 3178857) (lf 855781789896474674) (lf 10403029131)) (node (lf 130303739125925) (lf 6198817661073102192664) (lf 130303739125925) (lf 130303739125925)) (node (lf 12322785372643846045710) (lf 113262180548666) (lf 12322785372643846045710) (lf 12322785372643846045710)) (node (lf 130307497500845) (lf 7231862342004387381256) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 10805715087) (lf 1008913529116033048) (lf 10805715087) (lf 10805715087)) (node (lf 105015642841255) (lf 837756396002066460) (lf 105015642841255) (lf 105015642841255)) (node (lf 16443416773) (lf 918836583665762362) (lf 16443416773) (lf 16443416773)) (node (lf 974963) (lf 7674611223571009454092) (lf 974963) (lf 974963))) (node (node (lf 1946378251) (lf 15033720928) (lf 1946378251) (lf 1946378251)) (node (lf 4362592287) (lf 954875276826345500) (lf 4362592287) (lf 4362592287)) (node (lf 15101305045) (lf 1004407179904008204) (lf 15101305045) (lf 15101305045)) (node (lf 3227913) (lf 1044926383753330726) (lf 3227913) (lf 3227913)))) (node (node (node (lf 11208351879) (lf 3293511) (lf 7674701308757696561188) (lf 11208351879)) (node (lf 1035927981061849222) (lf 6715371526736136437776) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 1663051) (lf 918826688061112360) (lf 1663051) (lf 1663051)) (node (lf 62129453998121) (lf 122608701374532) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 80999653353768227677749252) (lf 3506545) (lf 936853181466918968) (lf 80999653353768227677749252)) (node (lf 11544101008) (lf 7822194189957278826520) (lf 11544101008) (lf 11544101008)) (node (lf 44535523156041) (lf 123158993305676) (lf 44535523156041) (lf 44535523156041)) (node (lf 131407344877774) (lf 855758700152291336) (lf 131407344877774) (lf 131407344877774))) (node (node (lf 1466515) (lf 116559171977244) (lf 1466515) (lf 1466515)) (node (lf 31339772715033) (lf 11543085084) (lf 31339772715033) (lf 31339772715033)) (node (lf 2023647) (lf 1008916274136809536) (lf 2023647) (lf 2023647)) (node (lf 8389615675) (lf 8707718963693170966540) (lf 8389615675) (lf 8389615675))) (node (node (lf 1288046537603203086) (lf 100066497396790) (lf 1288046537603203086) (lf 1288046537603203086)) (node (lf 21475369016) (lf 9297915704756752678942) (lf 21475369016) (lf 21475369016)) (node (lf 15101304993) (lf 116009886548010) (lf 15101304993) (lf 15101304993)) (node (lf 3490065) (lf 1062947379332612146) (lf 3490065) (lf 3490065))))) (node (node (node (node (lf 155659) (lf 3195173) (lf 1062957274937262148) (lf 155659)) (node (lf 88521290481808) (lf 113260637044800) (lf 88521290481808) (lf 88521290481808)) (node (lf 8412670172896167502018) (lf 7527091324072197799966) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1925283) (lf 116011094540324) (lf 1925283) (lf 1925283))) (node (node (lf 92918464454791) (lf 3375445) (lf 936852087726800934) (lf 92918464454791)) (node (lf 128104447385737) (lf 8264979093723850162192) (lf 128104447385737) (lf 128104447385737)) (node (lf 100344827885064449117683724) (lf 7822230229749414133804) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 7449960491) (lf 1062965524495695952) (lf 7449960491) (lf 7449960491))) (node (node (lf 87420906365067) (lf 3441023) (lf 1071986466303623276) (lf 87420906365067)) (node (lf 6863008549520194945170) (lf 7822239225953552613400) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 101553310987325458780586000) (lf 927840484519837748) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 68727329415253) (lf 8781695088973470040072) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 2080563219) (lf 1135014319085289502) (lf 2080563219) (lf 2080563219)) (node (lf 105015911276715) (lf 1135006070465789980) (lf 105015911276715) (lf 105015911276715)) (node (lf 12765696388744587329562) (lf 927851481917931592) (lf 12765696388744587329562) (lf 12765696388744587329562)) (node (lf 139105067245757) (lf 9002812826777043746830) (lf 139105067245757) (lf 139105067245757)))) (node (node (node (lf 7158066364012550996100) (lf 3391789) (lf 8781397866791225835556) (lf 7158066364012550996100)) (node (lf 88255274414894044227608610) (lf 1008922877850550356) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 15503777927) (lf 86868935311390) (lf 15503777927) (lf 15503777927)) (node (lf 16443580645) (lf 950363986388828202) (lf 16443580645) (lf 16443580645))) (node (node (lf 7379382255801213173892) (lf 3375457) (lf 855787294702420010) (lf 7379382255801213173892)) (node (lf 1053944578863022218) (lf 9298113855443775946768) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 121509793800333) (lf 102266795671606) (lf 121509793800333) (lf 121509793800333)) (node (lf 68727060930605) (lf 765699906710355976) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 44531361898505) (lf 89620398440472) (lf 44531361898505) (lf 44531361898505)) (node (lf 16443220149) (lf 9298077831044803428376) (lf 16443220149) (lf 16443220149)) (node (lf 1008921229187940496) (lf 954863182198341686) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 16980549861) (lf 846766899294666764) (lf 16980549861) (lf 16980549861))) (node (node (lf 1261056275853262856) (lf 12483584058) (lf 1261056275853262856) (lf 1261056275853262856)) (node (lf 139100905971885) (lf 112155286831132) (lf 139100905971885) (lf 139100905971885)) (node (lf 9224371956932425629850) (lf 1004407179635572744) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 2072801) (lf 855774099891798052) (lf 2072801) (lf 2072801)))) (node (node (node (lf 1613957) (lf 3440961) (lf 855774093315080228) (lf 1613957)) (node (lf 1368103) (lf 810727101253779472) (lf 1368103) (lf 1368103)) (node (lf 128107132035271) (lf 6715425583125804515368) (lf 128107132035271) (lf 128107132035271)) (node (lf 16040927463) (lf 14161510456) (lf 16040927463) (lf 16040927463))) (node (node (lf 11476787339) (lf 3342697) (lf 1098981675117740082) (lf 11476787339)) (node (lf 15906218149) (lf 711652308303462424) (lf 15906218149) (lf 15906218149)) (node (lf 114912858300559) (lf 138550948364346) (lf 114912858300559) (lf 114912858300559)) (node (lf 1067481769849749676) (lf 747672308692598792) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 114908697043081) (lf 92369915805724) (lf 114908697043081) (lf 114908697043081)) (node (lf 135802505322663) (lf 927828389891653660) (lf 135802505322663) (lf 135802505322663)) (node (lf 729111) (lf 102262098100282) (lf 729111) (lf 729111)) (node (lf 2023655) (lf 103363488710668) (lf 2023655) (lf 2023655))) (node (node (lf 10671579275) (lf 1335408) (lf 10671579275) (lf 10671579275)) (node (lf 4228309023) (lf 954876376337989660) (lf 4228309023) (lf 4228309023)) (node (lf 16980353237) (lf 1062972117002059788) (lf 16980353237) (lf 16980353237)) (node (lf 3195149) (lf 93469226237994) (lf 3195149) (lf 3195149)))) (node (node (node (lf 7305658333200028598407) (lf 3490121) (lf 7674728330355460833316) (lf 7305658333200028598407)) (node (lf 57727112241189) (lf 98965710602256) (lf 57727112241189) (lf 57727112241189)) (node (lf 99740291179273090748661770) (lf 954855487496159272) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 13282128667113555558440) (lf 127558315638888) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 112709673787531) (lf 3277173) (lf 1062957271447273528) (lf 112709673787531)) (node (lf 1466419) (lf 100065759117336) (lf 1466419) (lf 1466419)) (node (lf 53331750412361) (lf 13825343566) (lf 53331750412361) (lf 53331750412361)) (node (lf 62129856946281) (lf 1071931485487300616) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 14295441555) (lf 138551552344092) (lf 14295441555) (lf 14295441555)) (node (lf 35737953443865) (lf 12080021532) (lf 35737953443865) (lf 35737953443865)) (node (lf 2023575) (lf 1008918473160097856) (lf 2023575) (lf 2023575)) (node (lf 16980599027) (lf 8781587004781436207116) (lf 16980599027) (lf 16980599027))) (node (node (lf 10551816850382935736334) (lf 954870335600754742) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 614467) (lf 100066161770526) (lf 614467) (lf 614467)) (node (lf 876645) (lf 14161510560) (lf 876645) (lf 876645)) (node (lf 3424537) (lf 127554087092280) (lf 3424537) (lf 3424537))))) (node (node (node (node (lf 1204357) (lf 3326245) (lf 1062963872007028816) (lf 1204357)) (node (lf 123156108083344) (lf 123158389325888) (lf 123156108083344) (lf 123156108083344)) (node (lf 8412670172895966150788) (lf 9297978755151535980574) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1876069) (lf 1004417077119418404) (lf 1876069) (lf 1876069))) (node (node (lf 110512261111943) (lf 3490133) (lf 8781505954281794551846) (lf 110512261111943)) (node (lf 10994520700901422022666) (lf 1008885487811166224) (lf 10994520700901422022666) (lf 10994520700901422022666)) (node (lf 114912724082885) (lf 7527091331768779194412) (lf 114912724082885) (lf 114912724082885)) (node (lf 15906726091) (lf 1099008066416705644) (lf 15906726091) (lf 15906726091))) (node (node (lf 113810124972175) (lf 107212987195422) (lf 8560226103384309628990) (lf 113810124972175)) (node (lf 8929061901273685835922) (lf 7527109335172172431384) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 114912858316945) (lf 8265096207105371308084) (lf 114912858316945) (lf 114912858316945)) (node (lf 68727329300533) (lf 738678309214519308) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 10671562903) (lf 837761900606865448) (lf 10671562903) (lf 10671562903)) (node (lf 138001528610987) (lf 918834384642424860) (lf 138001528610987) (lf 138001528610987)) (node (lf 2056413) (lf 927853680941187148) (lf 2056413) (lf 2056413)) (node (lf 16980484317) (lf 1044938477173276686) (lf 16980484317) (lf 16980484317)))) (node (node (node (lf 4630585349) (lf 3277107) (lf 7010528450110397169700) (lf 4630585349)) (node (lf 99517413531813) (lf 123158389456992) (lf 99517413531813) (lf 99517413531813)) (node (lf 57729796874309) (lf 900806794409476126) (lf 57729796874309) (lf 57729796874309)) (node (lf 15906676933) (lf 1044951123436044330) (lf 15906676933) (lf 15906676933))) (node (node (lf 7379454317793767399556) (lf 3490145) (lf 1062952877561839658) (lf 7379454317793767399556)) (node (lf 59926403964941) (lf 10200776728) (lf 59926403964941) (lf 59926403964941)) (node (lf 8117504253868195217548) (lf 113261912113206) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 110016824881924623630630956) (lf 936836692550746120) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 1225023080250834952) (lf 10200834072) (lf 1225023080250834952) (lf 1225023080250834952)) (node (lf 34638441930803) (lf 954846691403137048) (lf 34638441930803) (lf 34638441930803)) (node (lf 1990867) (lf 8265042165009354391606) (lf 1990867) (lf 1990867)) (node (lf 16443547829) (lf 9002749775282748817420) (lf 16443547829) (lf 16443547829))) (node (node (lf 10805780631) (lf 1335360) (lf 10805780631) (lf 10805780631)) (node (lf 1135011022429913260) (lf 7516717084) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 8389402717) (lf 1004380791624548364) (lf 8389402717) (lf 8389402717)) (node (lf 3252619) (lf 1062939682751217700) (lf 3252619) (lf 3252619)))) (node (node (node (lf 2617319431) (lf 3547567) (lf 1071946878650089508) (lf 2617319431)) (node (lf 88859811120682653817520134) (lf 927820693310242832) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 114912455598217) (lf 8264952085320225423400) (lf 114912455598217) (lf 114912455598217)) (node (lf 16577847527) (lf 114354779979832) (lf 16577847527) (lf 16577847527))) (node (node (lf 7453250302387237781643) (lf 3309933) (lf 9003074055346641010738) (lf 7453250302387237781643)) (node (lf 103915460010125) (lf 6641584554839210524696) (lf 103915460010125) (lf 103915460010125)) (node (lf 113813078204559) (lf 14227767360) (lf 113813078204559) (lf 113813078204559)) (node (lf 7584211051) (lf 8781397851398063046664) (lf 7584211051) (lf 7584211051))) (node (node (lf 10805715081) (lf 107214463729692) (lf 10805715081) (lf 10805715081)) (node (lf 1107986125593821334) (lf 1134993975837704220) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 974919) (lf 8265060181606887161914) (lf 974919) (lf 974919)) (node (lf 2023669) (lf 1098955282677432332) (lf 2023669) (lf 2023669))) (node (node (lf 837756402512576650) (lf 16913031292) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 105015844192414) (lf 116555749425180) (lf 105015844192414) (lf 105015844192414)) (node (lf 1826975) (lf 1004396184921784334) (lf 1826975) (lf 1826975)) (node (lf 3162383) (lf 936842191719497770) (lf 3162383) (lf 3162383)))) (node (node (node (lf 13745036271621) (lf 3375437) (lf 9002947946860493013028) (lf 13745036271621)) (node (lf 31338833158153) (lf 109960827043856) (lf 31338833158153) (lf 31338833158153)) (node (lf 15772278987) (lf 11543248940) (lf 15772278987) (lf 15772278987)) (node (lf 15638257833) (lf 130856045215854) (lf 15638257833) (lf 15638257833))) (node (node (lf 112711552868493) (lf 3187075) (lf 1062977062656868408) (lf 112711552868493)) (node (lf 92487031319406406334308386) (lf 112160387203096) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 53331750412305) (lf 138552693194836) (lf 53331750412305) (lf 53331750412305)) (node (lf 13577312605488510992464) (lf 1044938476770623496) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 14295670937) (lf 878300893987373086) (lf 14295670937) (lf 14295670937)) (node (lf 11585104751532957909018) (lf 13422362652) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 5973385241) (lf 1008919572671742016) (lf 5973385241) (lf 5973385241)) (node (lf 16846250171) (lf 87970460139534) (lf 16846250171) (lf 16846250171))) (node (node (lf 88521357582479) (lf 102258876825635) (lf 88521357582479) (lf 88521357582479)) (node (lf 1613893) (lf 112160789856286) (lf 1613893) (lf 1613893)) (node (lf 106994141370981130044981282) (lf 116012436684880) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3391773) (lf 107764757299268) (lf 3391773) (lf 3391773))))) (node (node (node (node (lf 1204359) (lf 3309863) (lf 1099005863165591656) (lf 1204359)) (node (lf 417827) (lf 13087146048) (lf 417827) (lf 417827)) (node (lf 4899528711) (lf 7822257243650597011486) (lf 4899528711) (lf 4899528711)) (node (lf 7047258149) (lf 1099000915631702052) (lf 7047258149) (lf 7047258149))) (node (node (lf 92919001325701) (lf 3424599) (lf 801734195918815274) (lf 92919001325701)) (node (lf 10994736881380117200906) (lf 8265042144118633463824) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 130305886871693) (lf 819749697698054188) (lf 130305886871693) (lf 130305886871693)) (node (lf 16040943787) (lf 7010393326728413020168) (lf 16040943787) (lf 16040943787))) (node (node (lf 7600770206283894702214) (lf 9663963152) (lf 9003074071839315427408) (lf 7600770206283894702214)) (node (lf 64324987412517) (lf 837753101091291160) (lf 64324987412517) (lf 64324987412517)) (node (lf 123709085556937) (lf 7379535399074901999670) (lf 123709085556937) (lf 123709085556937)) (node (lf 13724904574675183108148) (lf 103364831576076) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 12282159251) (lf 1008900885470511148) (lf 12282159251) (lf 12282159251)) (node (lf 9224227824150620029098) (lf 1135007169977434140) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 2056415) (lf 1008922872280514644) (lf 2056415) (lf 2056415)) (node (lf 139104664395965) (lf 8560226076996030562318) (lf 139104664395965) (lf 139104664395965)))) (node (node (node (lf 9463472261) (lf 3178809) (lf 846774597486788644) (lf 9463472261)) (node (lf 125906229469349) (lf 83572547584016) (lf 125906229469349) (lf 125906229469349)) (node (lf 99135754527527676485877828) (lf 927828392173748254) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 15369543845) (lf 1098994318964588586) (lf 15369543845) (lf 15369543845))) (node (node (lf 2885804043) (lf 3195235) (lf 8560226092389193351210) (lf 2885804043)) (node (lf 11611234469) (lf 83567178907672) (lf 11611234469) (lf 11611234469)) (node (lf 8707854109071898083468) (lf 138550679928886) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 139104127639725) (lf 6125057697579801018376) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 114908697059469) (lf 89620398735384) (lf 114908697059469) (lf 114908697059469)) (node (lf 65424767508519) (lf 1134990677303492632) (lf 65424767508519) (lf 65424767508519)) (node (lf 12544200349672429731908) (lf 9298086854736732602422) (lf 12544200349672429731908) (lf 12544200349672429731908)) (node (lf 139104664330421) (lf 6567806579146423091212) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 87971199107208) (lf 13691805772) (lf 87971199107208) (lf 87971199107208)) (node (lf 35738356244511) (lf 1008916274136809500) (lf 35738356244511) (lf 35738356244511)) (node (lf 6241820701) (lf 1004396184787566604) (lf 6241820701) (lf 6241820701)) (node (lf 3350935) (lf 801732003874881574) (lf 3350935) (lf 3350935)))) (node (node (node (lf 10134560903) (lf 3260741) (lf 1044938478649671716) (lf 10134560903)) (node (lf 819747502366670982) (lf 86871082516496) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 936859236700815496) (lf 837761893963087912) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 9076870068535266164902) (lf 134154579509304) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 24740957921293) (lf 3375473) (lf 127555966140472) (lf 24740957921293)) (node (lf 8707709974640019669132) (lf 6715389545532692463640) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 8781650092566125297806) (lf 112163608428616) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 7449927759) (lf 846774595607740424) (lf 7449927759) (lf 7449927759))) (node (node (lf 7674566190327676371080) (lf 13086752796) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 31339772813353) (lf 837761893560287260) (lf 31339772813353) (lf 31339772813353)) (node (lf 1728711) (lf 1135009369001164858) (lf 1728711) (lf 1728711)) (node (lf 16510779624) (lf 1044938477039058956) (lf 16510779624) (lf 16510779624))) (node (node (lf 1279072873654468620) (lf 1008913530995081268) (lf 1279072873654468620) (lf 1279072873654468620)) (node (lf 175926223028280) (lf 6715371534432717832222) (lf 175926223028280) (lf 175926223028280)) (node (lf 193520556802136) (lf 936826793389326350) (lf 193520556802136) (lf 193520556802136)) (node (lf 3326223) (lf 1098971778305130538) (lf 3326223) (lf 3326223)))) (node (node (node (lf 40134926082057) (lf 3490125) (lf 9002812839971183280166) (lf 40134926082057)) (node (lf 11342766245) (lf 9664593936) (lf 11342766245) (lf 11342766245)) (node (lf 1679437) (lf 123156845821996) (lf 1679437) (lf 1679437)) (node (lf 128108474212521) (lf 936853181668393022) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 7527046280383705464964) (lf 3416479) (lf 1044942878306795588) (lf 7527046280383705464964)) (node (lf 133602945179827) (lf 10201464856) (lf 133602945179827) (lf 133602945179827)) (node (lf 44535388905489) (lf 819754092523339828) (lf 44535388905489) (lf 44535388905489)) (node (lf 1657386792527921232) (lf 7674701293364533772296) (lf 1657386792527921232) (lf 1657386792527921232))) (node (node (lf 116560313385106) (lf 89620801388574) (lf 116560313385106) (lf 116560313385106)) (node (lf 105016045559979) (lf 15033171996) (lf 105016045559979) (lf 105016045559979)) (node (lf 761931) (lf 1135023662652096576) (lf 761931) (lf 761931)) (node (lf 1711436586065756268) (lf 1044923084010487822) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 8191210140627843104918) (lf 1008913531397734458) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 97926681115941660810297348) (lf 10604118046) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1876163) (lf 130852622024787) (lf 1876163) (lf 1876163)) (node (lf 3522845) (lf 130854501482606) (lf 3522845) (lf 3522845)))))) (node (node (node (node (node (lf 155653) (lf 3490079) (lf 1071961175657136190) (lf 155653)) (node (lf 123705863954585) (lf 112161125400640) (lf 123705863954585) (lf 123705863954585)) (node (lf 125908377215173) (lf 6863008537417445982238) (lf 125908377215173) (lf 125908377215173)) (node (lf 1892515) (lf 1004400584444756004) (lf 1892515) (lf 1892515))) (node (node (lf 79791760605869320014209030) (lf 3211601) (lf 1071947978161717286) (lf 79791760605869320014209030)) (node (lf 128104447402121) (lf 819734301314039824) (lf 128104447402121) (lf 128104447402121)) (node (lf 59928551661581) (lf 810742495222071340) (lf 59928551661581) (lf 59928551661581)) (node (lf 7315742795) (lf 1062965523690389572) (lf 7315742795) (lf 7315742795))) (node (node (lf 43432789811215) (lf 3359103) (lf 1098992670905106512) (lf 43432789811215)) (node (lf 133603213631667) (lf 8264952076524132401176) (lf 133603213631667) (lf 133603213631667)) (node (lf 53331750363153) (lf 8264961099116549947444) (lf 53331750363153) (lf 53331750363153)) (node (lf 16846315699) (lf 8707800026287440527368) (lf 16846315699) (lf 16846315699))) (node (node (lf 2080579607) (lf 1008913529518686238) (lf 2080579607) (lf 2080579607)) (node (lf 138001394393267) (lf 900818886352863260) (lf 138001394393267) (lf 138001394393267)) (node (lf 1007691) (lf 918844282663174216) (lf 1007691) (lf 1007691)) (node (lf 16980599029) (lf 846767998940528654) (lf 16980599029) (lf 16980599029)))) (node (node (node (lf 1597579) (lf 3260715) (lf 846768000416923684) (lf 1597579)) (node (lf 1351717) (lf 1008918479804039244) (lf 1351717) (lf 1351717)) (node (lf 13490512007) (lf 927828389891932190) (lf 13490512007) (lf 13490512007)) (node (lf 7852564517) (lf 116009885696042) (lf 7852564517) (lf 7852564517))) (node (node (lf 110512261177481) (lf 3490139) (lf 1044928579018096682) (lf 110512261177481)) (node (lf 1053944578930204834) (lf 9298077826646756917264) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 121510062301325) (lf 123157382692916) (lf 121510062301325) (lf 121510062301325)) (node (lf 68727060930667) (lf 7674485120582419595272) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 1187857) (lf 89619861864464) (lf 1187857) (lf 1187857)) (node (lf 16443154611) (lf 1134990677303099416) (lf 16443154611) (lf 16443154611)) (node (lf 941365585509941392) (lf 900819985864589366) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 16443662517) (lf 1098966279404814348) (lf 16443662517) (lf 16443662517))) (node (node (lf 31337759301641) (lf 12214362166) (lf 31337759301641) (lf 31337759301641)) (node (lf 103916399665325) (lf 1008908577555300380) (lf 103916399665325) (lf 103916399665325)) (node (lf 2056395) (lf 122604673761288) (lf 2056395) (lf 2056395)) (node (lf 210014909087806) (lf 801730904363253796) (lf 210014909087806) (lf 210014909087806)))) (node (node (node (lf 11074117765) (lf 3350935) (lf 8781451909986754379812) (lf 11074117765)) (node (lf 8412490009117514285188) (lf 711647907975233552) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 114912455614661) (lf 100066832859176) (lf 114912455614661) (lf 114912455614661)) (node (lf 7449927751) (lf 1062965522482430002) (lf 7449927751) (lf 7449927751))) (node (node (lf 11476770955) (lf 3211625) (lf 936852088532107314) (lf 11476770955)) (node (lf 103915460059277) (lf 86871619387416) (lf 103915460059277) (lf 103915460059277)) (node (lf 12322920481182758551566) (lf 116560715481146) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 139104127393965) (lf 7674584199774221926408) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 14026940559) (lf 107212585173016) (lf 14026940559) (lf 14026940559)) (node (lf 105015642841239) (lf 86865713807388) (lf 105015642841239) (lf 105015642841239)) (node (lf 1098999269653364932) (lf 927843783054721082) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 974951) (lf 801717703244398604) (lf 974951) (lf 974951))) (node (node (lf 3959660571) (lf 15033172035) (lf 3959660571) (lf 3959660571)) (node (lf 34638576148511) (lf 1008918473160097820) (lf 34638576148511) (lf 34638576148511)) (node (lf 15101305037) (lf 950367282910494732) (lf 15101305037) (lf 15101305037)) (node (lf 3293449) (lf 1062940782262845478) (lf 3293449) (lf 3293449)))) (node (node (node (lf 13355835527) (lf 3375433) (lf 8707718976887310499876) (lf 13355835527)) (node (lf 1384489) (lf 7600815242275805528080) (lf 1384489) (lf 1384489)) (node (lf 5302231115) (lf 927833887450071080) (lf 5302231115) (lf 5302231115)) (node (lf 13282160193960349040712) (lf 116012436914256) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 81000834017446539126980612) (lf 3539313) (lf 1071961172301299768) (lf 81000834017446539126980612)) (node (lf 1409168) (lf 8264916047727113371672) (lf 1409168) (lf 1409168)) (node (lf 53331750412365) (lf 13691125836) (lf 53331750412365) (lf 53331750412365)) (node (lf 16040935630) (lf 936823494652919816) (lf 16040935630) (lf 16040935630))) (node (node (lf 12013723795) (lf 116561319460892) (lf 12013723795) (lf 12013723795)) (node (lf 35737953542185) (lf 819749693805658140) (lf 35737953542185) (lf 35737953542185)) (node (lf 1826967) (lf 109958679560256) (lf 1826967) (lf 1826967)) (node (lf 1007731) (lf 7674728317161321299980) (lf 1007731) (lf 1007731))) (node (node (lf 1288063580369010710) (lf 107214598045750) (lf 1288063580369010710) (lf 1288063580369010710)) (node (lf 1597507) (lf 94568603549726) (lf 1597507) (lf 1597507)) (node (lf 15101206689) (lf 122606956314666) (lf 15101206689) (lf 15101206689)) (node (lf 3522833) (lf 1098976176351641650) (lf 3522833) (lf 3522833))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3227941) (lf 1071964474192019524) (lf 77978150488493595035746308)) (node (lf 1008894837821472912) (lf 113254932701248) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 7822338331541218279556) (lf 7600878300367170224158) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1990851) (lf 122608164306980) (lf 1990851) (lf 1990851))) (node (node (lf 110510650499207) (lf 3391829) (lf 1044938478783889446) (lf 110510650499207)) (node (lf 15637749897) (lf 900799095143661584) (lf 15637749897) (lf 15637749897)) (node (lf 100344827939109294114947084) (lf 8264952087519248678956) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 7181262891) (lf 1062972121565462608) (lf 7181262891) (lf 7181262891))) (node (node (lf 113809185431691) (lf 3473791) (lf 1099008064067895404) (lf 113809185431691)) (node (lf 8929061901273753084066) (lf 8264961083723387158552) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 101553901283135817486237712) (lf 98963563216948) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 68727329415221) (lf 846754804666581004) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 2080563207) (lf 13087604776) (lf 2080563207) (lf 2080563207)) (node (lf 105015911276699) (lf 837769590141796380) (lf 105015911276699) (lf 105015911276699)) (node (lf 1827037) (lf 954873079682203720) (lf 1827037) (lf 1827037)) (node (lf 16980549869) (lf 103363622928398) (lf 16980549869) (lf 16980549869)))) (node (node (node (lf 1089541) (lf 3162419) (lf 6567806592340562624548) (lf 1089541)) (node (lf 88255274378863047984037892) (lf 116561319690324) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 8486430125394151096454) (lf 1134993975837982750) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 15638241477) (lf 1004407181917274154) (lf 15638241477) (lf 15638241477))) (node (node (lf 7379454313395251101828) (lf 3408225) (lf 882808892466692138) (lf 7379454313395251101828)) (node (lf 1417261) (lf 1008885488885170192) (lf 1417261) (lf 1417261)) (node (lf 130305886822541) (lf 12214337590) (lf 130305886822541) (lf 130305886822541)) (node (lf 62129722466349) (lf 87970057486344) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 44531361882121) (lf 107212584484888) (lf 44531361882121) (lf 44531361882121)) (node (lf 16443154597) (lf 7822347312344609701912) (lf 16443154597) (lf 16443154597)) (node (lf 696403) (lf 1008906378532094006) (lf 696403) (lf 696403)) (node (lf 16980549845) (lf 7010501415318493364236) (lf 16980549845) (lf 16980549845))) (node (node (lf 1261056277933662230) (lf 12482797626) (lf 1261056277933662230) (lf 1261056277933662230)) (node (lf 103916332548268) (lf 113254932676636) (lf 103916332548268) (lf 103916332548268)) (node (lf 1810525) (lf 950373879711924232) (lf 1810525) (lf 1810525)) (node (lf 2064608) (lf 882795697656070180) (lf 2064608) (lf 2064608)))) (node (node (node (lf 13221798021) (lf 3473729) (lf 936838887815708708) (lf 13221798021)) (node (lf 10846928731713944436742) (lf 819734300642738192) (lf 10846928731713944436742) (lf 10846928731713944436742)) (node (lf 114912455614601) (lf 810740296198815784) (lf 114912455614601) (lf 114912455614601)) (node (lf 16577798375) (lf 14966816824) (lf 16577798375) (lf 16577798375))) (node (node (lf 13624270987) (lf 3178861) (lf 7674701316454277955634) (lf 13624270987)) (node (lf 12684992653) (lf 7822131139562495524888) (lf 12684992653) (lf 12684992653)) (node (lf 114912858267791) (lf 13422362688) (lf 114912858267791) (lf 114912858267791)) (node (lf 1135037413930401964) (lf 846767998537875464) (lf 1135037413930401964) (lf 1135037413930401964))) (node (node (lf 10805715085) (lf 1335324) (lf 10805715085) (lf 10805715085)) (node (lf 855784546461073558) (lf 954849988058529820) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 680007) (lf 1135009369000771642) (lf 680007) (lf 680007)) (node (lf 2023607) (lf 882782497342423052) (lf 2023607) (lf 2023607))) (node (node (lf 12550660251) (lf 917571) (lf 12550660251) (lf 12550660251)) (node (lf 105015911309471) (lf 1008919572671741980) (lf 105015911309471) (lf 105015911309471)) (node (lf 16980353229) (lf 122606285078542) (lf 16980353229) (lf 16980353229)) (node (lf 3244301) (lf 103365502828586) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1122313) (lf 3539273) (lf 8560226089090658467876) (lf 1122313)) (node (lf 31338833174537) (lf 100065222246416) (lf 31338833174537) (lf 31338833174537)) (node (lf 13893214411) (lf 98967589650476) (lf 13893214411) (lf 13893214411)) (node (lf 13282160193960348811304) (lf 129754989428819) (lf 13282160193960348811304) (lf 13282160193960348811304))) (node (node (lf 112711552835723) (lf 3342709) (lf 1044949469739221048) (lf 112711552835723)) (node (lf 32439284441139) (lf 102264782405656) (lf 32439284441139) (lf 32439284441139)) (node (lf 62127843434569) (lf 138552290541646) (lf 62127843434569) (lf 62127843434569)) (node (lf 62129856946257) (lf 855787292420718600) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 14295670931) (lf 878294296917508126) (lf 14295670931) (lf 14295670931)) (node (lf 11511025036863824265240) (lf 12214255644) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 1108007568218308758) (lf 112157702848576) (lf 1108007568218308758) (lf 1108007568218308758)) (node (lf 16980599019) (lf 738678309348737038) (lf 16980599019) (lf 16980599019))) (node (node (lf 88521357615255) (lf 1008906383028650038) (lf 88521357615255) (lf 88521357615255)) (node (lf 1614019) (lf 102265185058846) (lf 1614019) (lf 1614019)) (node (lf 942181) (lf 14966816928) (lf 942181) (lf 942181)) (node (lf 3490073) (lf 129753110380600) (lf 3490073) (lf 3490073))))) (node (node (node (node (lf 1335429) (lf 3162407) (lf 1071971071261786192) (lf 1335429)) (node (lf 303139) (lf 7516717091) (lf 303139) (lf 303139)) (node (lf 1630279) (lf 837756396404949022) (lf 1630279) (lf 1630279)) (node (lf 7315726437) (lf 1044957720103157796) (lf 7315726437) (lf 7315726437))) (node (node (lf 84122371432581) (lf 3539285) (lf 8560226090190170095654) (lf 84122371432581)) (node (lf 10994736881380184383522) (lf 79172353916944) (lf 10994736881380184383522) (lf 10994736881380184383522)) (node (lf 114912724082829) (lf 7600878308063751618604) (lf 114912724082829) (lf 114912724082829)) (node (lf 15906726059) (lf 720652915320127496) (lf 15906726059) (lf 15906726059))) (node (node (lf 113810124955787) (lf 878285499884830736) (lf 9002947961154144174142) (lf 113810124955787)) (node (lf 1482805) (lf 7600896311467144855576) (lf 1482805) (lf 1482805)) (node (lf 123709085573321) (lf 9298113875234985246772) (lf 123709085573321) (lf 123709085573321)) (node (lf 68727329169461) (lf 747685508469276684) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 10268893319) (lf 918841537642201128) (lf 10268893319) (lf 10268893319)) (node (lf 102816351084699) (lf 927841584031383580) (lf 102816351084699) (lf 102816351084699)) (node (lf 1810587) (lf 1008918474234003532) (lf 1810587) (lf 1810587)) (node (lf 16980484285) (lf 1062952875682791438) (lf 16980484285) (lf 16980484285)))) (node (node (node (lf 2483134469) (lf 3359031) (lf 7674611236765148987428) (lf 2483134469)) (node (lf 95119098552453) (lf 1135030264486920288) (lf 95119098552453) (lf 95119098552453)) (node (lf 44535120437257) (lf 9298059819944828796958) (lf 44535120437257) (lf 44535120437257)) (node (lf 15906676901) (lf 1062965521945559082) (lf 15906676901) (lf 15906676901))) (node (node (lf 1138699) (lf 3514795) (lf 1071960076816597034) (lf 1138699)) (node (lf 59926403915789) (lf 810731499300290584) (lf 59926403915789) (lf 59926403915789)) (node (lf 8707800064226900869260) (lf 116560447045686) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 110016382146554406048989228) (lf 1044923083607834632) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 79724190736521) (lf 10201096216) (lf 79724190736521) (lf 79724190736521)) (node (lf 31339772796967) (lf 9298113859841822457880) (lf 31339772796967) (lf 31339772796967)) (node (lf 1728659) (lf 9298059833138968330294) (lf 1728659) (lf 1728659)) (node (lf 16443416757) (lf 747674507715854348) (lf 16443416757) (lf 16443416757))) (node (node (lf 10268893321) (lf 548928) (lf 10268893321) (lf 10268893321)) (node (lf 138551150149804) (lf 138546787123228) (lf 138551150149804) (lf 138551150149804)) (node (lf 6510321693) (lf 116009215295500) (lf 6510321693) (lf 6510321693)) (node (lf 3285391) (lf 1071946882005975076) (lf 3285391) (lf 3285391)))) (node (node (node (lf 4764803079) (lf 3178821) (lf 855787294299766820) (lf 4764803079)) (node (lf 100616656707719) (lf 1008885487810871312) (lf 100616656707719) (lf 100616656707719)) (node (lf 128106595131529) (lf 9297969753449839362088) (lf 128106595131529) (lf 128106595131529)) (node (lf 16040911047) (lf 122609505796152) (lf 16040911047) (lf 16040911047))) (node (node (lf 1155085) (lf 3342701) (lf 9003083062545895768114) (lf 1155085)) (node (lf 130304812884133) (lf 7822176175558769311768) (lf 130304812884133) (lf 130304812884133)) (node (lf 131405532684431) (lf 15033172032) (lf 131405532684431) (lf 131405532684431)) (node (lf 7584211047) (lf 765686707202113544) (lf 7584211047) (lf 7584211047))) (node (node (lf 114909770817673) (lf 100066497314844) (lf 114909770817673) (lf 114909770817673)) (node (lf 1107989974220062870) (lf 11274616860) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 581655) (lf 9298077849736501100602) (lf 581655) (lf 581655)) (node (lf 16577896681) (lf 855787292689154060) (lf 16577896681) (lf 16577896681))) (node (node (lf 156132597514252) (lf 819754099167117364) (lf 156132597514252) (lf 156132597514252)) (node (lf 12819316894) (lf 1135023662652096540) (lf 12819316894) (lf 12819316894)) (node (lf 1843297) (lf 116011094360078) (lf 1843297) (lf 1843297)) (node (lf 3211535) (lf 1044928582776586282) (lf 3211535) (lf 3211535)))) (node (node (node (lf 22541666230281) (lf 3391821) (lf 8781695104366632828964) (lf 22541666230281)) (node (lf 57728185999397) (lf 112159850332176) (lf 57728185999397) (lf 57728185999397)) (node (lf 13893197963) (lf 109962706092076) (lf 13893197963) (lf 13893197963)) (node (lf 128108608430249) (lf 130856850522222) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 112711552835717) (lf 3219847) (lf 936853188714823742) (lf 112711552835717)) (node (lf 92487031301390908245950482) (lf 113259898847256) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 62127843434513) (lf 15033303136) (lf 62127843434513) (lf 62127843434513)) (node (lf 1657386792662171752) (lf 1062952875280138248) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 14295670917) (lf 819744752982736926) (lf 14295670917) (lf 14295670917)) (node (lf 11585104751532957843482) (lf 13690830876) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 6510288969) (lf 113257214492736) (lf 6510288969) (lf 6510288969)) (node (lf 1135045111048913082) (lf 103364831592462) (lf 1135045111048913082) (lf 1135045111048913082))) (node (node (lf 105014166282383) (lf 102265520652346) (lf 105014166282383) (lf 105014166282383)) (node (lf 46734412161093) (lf 113260301500446) (lf 46734412161093) (lf 46734412161093)) (node (lf 1892581) (lf 122609506451536) (lf 1892581) (lf 1892581)) (node (lf 3440925) (lf 114361827065936) (lf 3440925) (lf 3440925))))) (node (node (node (node (lf 1335431) (lf 3326247) (lf 1071986464424575084) (lf 1335431)) (node (lf 1351843) (lf 138549404860480) (lf 1351843) (lf 1351843)) (node (lf 6912860231) (lf 837756399626174494) (lf 6912860231) (lf 6912860231)) (node (lf 7852630117) (lf 950352991003951142) (lf 7852630117) (lf 7852630117))) (node (node (lf 110511187370117) (lf 3490135) (lf 8707664936990316838954) (lf 110511187370117)) (node (lf 102815948431499) (lf 9298059812248247402512) (lf 102815948431499) (lf 102815948431499)) (node (lf 121510062301381) (lf 100067638165556) (lf 121510062301381) (lf 121510062301381)) (node (lf 16846250155) (lf 7231754255613330292744) (lf 16846250155) (lf 16846250155))) (node (node (lf 927820697673220230) (lf 9664225296) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 64325255864357) (lf 9297996766251510611992) (lf 64325255864357) (lf 64325255864357)) (node (lf 114912724066449) (lf 7527109351664846848054) (lf 114912724066449) (lf 114912724066449)) (node (lf 112434676543674628493180980) (lf 882793497290637324) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 10671546503) (lf 12080021539) (lf 10671546503) (lf 10671546503)) (node (lf 9224227824150620029082) (lf 102258876825628) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1826971) (lf 9298167936022699835476) (lf 1826971) (lf 1826971)) (node (lf 9335178535360133824700) (lf 8707800029585975410702) (lf 9335178535360133824700) (lf 9335178535360133824700)))) (node (node (node (lf 1122437) (lf 3359035) (lf 7231925407792333471780) (lf 1122437)) (node (lf 99517413499013) (lf 6641512492847125954576) (lf 99517413499013) (lf 99517413499013)) (node (lf 99135164195684672269221896) (lf 954849989938020382) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 9003074085041038983332) (lf 1099000916034355242) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 5033287691) (lf 3228003) (lf 8707800044979138199594) (lf 5033287691)) (node (lf 12684992683) (lf 918817891967795224) (lf 12684992683) (lf 12684992683)) (node (lf 1695823) (lf 12482773050) (lf 1695823) (lf 1695823)) (node (lf 130307900154029) (lf 6567779555349635563528) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 88520417992841) (lf 900827138058944536) (lf 88520417992841) (lf 88520417992841)) (node (lf 93696104730989123407855638) (lf 756691601501437980) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 12544308438262711230546) (lf 8265096208204882935862) (lf 12544308438262711230546) (lf 12544308438262711230546)) (node (lf 134705544077493) (lf 765688906225369100) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 1269787) (lf 13826023502) (lf 1269787) (lf 1269787)) (node (lf 4362592315) (lf 109958679560220) (lf 4362592315) (lf 4362592315)) (node (lf 8389369933) (lf 116011094343692) (lf 8389369933) (lf 8389369933)) (node (lf 3547567) (lf 91270202982438) (lf 3547567) (lf 3547567)))) (node (node (node (lf 11208302727) (lf 3293509) (lf 1062952877159186468) (lf 11208302727)) (node (lf 1035927981128999074) (lf 711647910256951312) (lf 1035927981128999074) (lf 1035927981128999074)) (node (lf 1044945627757707400) (lf 7822257249148155150376) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 1908841) (lf 134155384815672) (lf 1908841) (lf 1908841))) (node (node (lf 42333143965709) (lf 3408241) (lf 129754989428792) (lf 42333143965709)) (node (lf 11611218065) (lf 7379472332187444281368) (lf 11611218065) (lf 11611218065)) (node (lf 8781650092566125265038) (lf 138551887888456) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 13503521126143666995278) (lf 7674647250169005228040) (lf 13503521126143666995278) (lf 13503521126143666995278))) (node (node (lf 1204243) (lf 109964249595932) (lf 1204243) (lf 1204243)) (node (lf 31339772813337) (lf 92363272028188) (lf 31339772813337) (lf 31339772813337)) (node (lf 2023635) (lf 918844280247222336) (lf 2023635) (lf 2023635)) (node (lf 2056315) (lf 1062952875548573708) (lf 2056315) (lf 2056315))) (node (node (lf 1279072873654468620) (lf 1135006073083625524) (lf 1279072873654468620) (lf 1279072873654468620)) (node (lf 175926223028280) (lf 6862945487022662680606) (lf 175926223028280) (lf 175926223028280)) (node (lf 193520556802128) (lf 1062972117136277518) (lf 193520556802128) (lf 193520556802128)) (node (lf 3375377) (lf 97867272749106) (lf 3375377) (lf 3375377)))) (node (node (node (lf 79790579942186610048679940) (lf 3359055) (lf 103365233541158) (lf 79790579942186610048679940)) (node (lf 92919941079177) (lf 138548129792016) (lf 92919941079177) (lf 92919941079177)) (node (lf 42336231399437) (lf 11543642156) (lf 42336231399437) (lf 42336231399437)) (node (lf 15638012073) (lf 1062972120357503038) (lf 15638012073) (lf 15638012073))) (node (node (lf 918828891648401546) (lf 3441021) (lf 1062957276816310340) (lf 918828891648401546)) (node (lf 102816485367955) (lf 138548666662936) (lf 102816485367955) (lf 102816485367955)) (node (lf 62128917192781) (lf 7379517383576880857140) (lf 62128917192781) (lf 62128917192781)) (node (lf 7852679219) (lf 8560145008904202862600) (lf 7852679219) (lf 7852679219))) (node (node (lf 116560313335940) (lf 107212987432990) (lf 116560313335940) (lf 116560313335940)) (node (lf 105016045559963) (lf 917532) (lf 105016045559963) (lf 105016045559963)) (node (lf 1007709) (lf 123152819290176) (lf 1007709) (lf 1007709)) (node (lf 1711436586065756252) (lf 1062937482520002574) (lf 1711436586065756252) (lf 1711436586065756252))) (node (node (lf 8191210140627843104910) (lf 1135014320964337722) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 97926681115943859833552900) (lf 138549069316126) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1876131) (lf 134155385176180) (lf 1876131) (lf 1876131)) (node (lf 3359007) (lf 134153036365940) (lf 3359007) (lf 3359007)))))) (node (node (node (node (node (lf 90119) (lf 3522847) (lf 936856485370658884) (lf 90119)) (node (lf 123705863954577) (lf 112163272884288) (lf 123705863954577) (lf 123705863954577)) (node (lf 125908377247941) (lf 819741997895434270) (lf 125908377247941) (lf 125908377247941)) (node (lf 1990891) (lf 116009483042852) (lf 1990891) (lf 1990891))) (node (node (lf 79791760605869320014209028) (lf 3244369) (lf 855787294433984550) (lf 79791760605869320014209028)) (node (lf 11342749833) (lf 8264961079325340647440) (lf 11342749833) (lf 11342749833)) (node (lf 100344827939109294114947140) (lf 7379508371979579588652) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 7315742763) (lf 1099000917779185732) (lf 7315742763) (lf 7315742763))) (node (node (lf 9961376916589078724614) (lf 3383707) (lf 1062977068025610344) (lf 9961376916589078724614)) (node (lf 133602945163411) (lf 6863008534118911098904) (lf 133602945163411) (lf 133602945163411)) (node (lf 62127843385361) (lf 837768494254080052) (lf 62127843385361) (lf 62127843385361)) (node (lf 9224480056519836713138) (lf 8781587002582412951560) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 1677910023) (lf 107212987826206) (lf 1677910023) (lf 1677910023)) (node (lf 103916399583387) (lf 918833285130780700) (lf 103916399583387) (lf 103916399583387)) (node (lf 614427) (lf 7822347338732888768584) (lf 614427) (lf 614427)) (node (lf 16980599021) (lf 7674593210272011567118) (lf 16980599021) (lf 16980599021)))) (node (node (node (lf 1335443) (lf 3309867) (lf 7674593222366639472676) (lf 1335443)) (node (lf 24741763391493) (lf 1135019269370642508) (lf 24741763391493) (lf 24741763391493)) (node (lf 15503843527) (lf 954849988058808350) (lf 15503843527) (lf 15503843527)) (node (lf 6778560549) (lf 116011094589482) (lf 6778560549) (lf 6778560549))) (node (node (lf 110512261243017) (lf 3539291) (lf 1062942977796014122) (lf 110512261243017)) (node (lf 1053936882281627786) (lf 8265069165716397735952) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 130306155323533) (lf 12080513076) (lf 130306155323533) (lf 130306155323533)) (node (lf 68727060930661) (lf 738678308946083848) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 9346855575561) (lf 107212047908880) (lf 9346855575561) (lf 9346855575561)) (node (lf 12685058213) (lf 7822320290746845429784) (lf 12685058213) (lf 12685058213)) (node (lf 1008921229322190992) (lf 918834384642506806) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 139104664576213) (lf 6567779557548658819084) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 48932092846089) (lf 13087719478) (lf 48932092846089) (lf 48932092846089)) (node (lf 139100906021045) (lf 1135009369000722460) (lf 139100906021045) (lf 139100906021045)) (node (lf 1663131) (lf 116011094310920) (lf 1663131) (lf 1663131)) (node (lf 210014640652350) (lf 90170691354660) (lf 210014640652350) (lf 210014640652350)))) (node (node (node (lf 13221601413) (lf 3375425) (lf 9002812838871671652388) (lf 13221601413)) (node (lf 8412526037914533249156) (lf 774698303697944592) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 128106595147973) (lf 102265856147496) (lf 128106595147973) (lf 128106595147973)) (node (lf 7449927719) (lf 1098994319501459506) (lf 7449927719) (lf 7449927719))) (node (node (lf 13624254603) (lf 3228009) (lf 1062952878098710578) (lf 13624254603)) (node (lf 12684992677) (lf 6715326495137909162008) (lf 12684992677) (lf 12684992677)) (node (lf 12322920481182758518798) (lf 123157785346106) (lf 12322920481182758518798) (lf 12322920481182758518798)) (node (lf 1135037413930598604) (lf 8560027915313891016712) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 88520417976457) (lf 1135014318682636312) (lf 88520417976457) (lf 88520417976457)) (node (lf 100617327796375) (lf 900806791724777500) (lf 100617327796375) (lf 100617327796375)) (node (lf 729159) (lf 954865381221597242) (lf 729159) (lf 729159)) (node (lf 974903) (lf 8707664920497642422284) (lf 974903) (lf 974903))) (node (node (lf 3959676955) (lf 15033983072) (lf 3959676955) (lf 3959676955)) (node (lf 4228341815) (lf 112157702848540) (lf 4228341815) (lf 4228341815)) (node (lf 16980386013) (lf 950373879980359692) (lf 16980386013) (lf 16980386013)) (node (lf 3326217) (lf 1098969579281874982) (lf 3326217) (lf 3326217)))) (node (node (node (lf 11208417415) (lf 3408201) (lf 8781505953182282924068) (lf 11208417415)) (node (lf 31338833174565) (lf 94567664025616) (lf 31338833174565) (lf 31338833174565)) (node (lf 7181279307) (lf 92366493450280) (lf 7181279307) (lf 7181279307)) (node (lf 13282160193960349040680) (lf 122609506680912) (lf 13282160193960349040680) (lf 13282160193960349040680))) (node (node (lf 81000834017453136196747268) (lf 3178869) (lf 1098982770468175928) (lf 81000834017453136196747268)) (node (lf 1376400) (lf 774702706307989528) (lf 1376400) (lf 1376400)) (node (lf 62127843434573) (lf 138552156323916) (lf 62127843434573) (lf 62127843434573)) (node (lf 16040902862) (lf 1044909887320424456) (lf 16040902862) (lf 16040902862))) (node (node (lf 12013756563) (lf 123158389325852) (lf 12013756563) (lf 12013756563)) (node (lf 35737953542169) (lf 918828887084204060) (lf 35737953542169) (lf 35737953542169)) (node (lf 2023623) (lf 1135017065582231616) (lf 2023623) (lf 2023623)) (node (lf 1007723) (lf 8560226075896518934540) (lf 1007723) (lf 1007723))) (node (node (lf 1288063580369010702) (lf 900827140072210486) (lf 1288063580369010702) (lf 1288063580369010702)) (node (lf 565315) (lf 6862963501421172195358) (lf 565315) (lf 565315)) (node (lf 1013431976714698912) (lf 122607493185586) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 3375385) (lf 12617777208) (lf 3375385) (lf 3375385))))) (node (node (node (node (lf 1106053) (lf 3260709) (lf 1098986071956291652) (lf 1106053)) (node (lf 123156108132504) (lf 116559171977280) (lf 123156108132504) (lf 123156108132504)) (node (lf 8412634141899923931268) (lf 7822239229252087496734) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1990819) (lf 1004407181514620964) (lf 1990819) (lf 1990819))) (node (node (lf 92919001325703) (lf 3424597) (lf 1062952877293404198) (lf 92919001325703)) (node (lf 1044928033423917192) (lf 918813493921579024) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 100344827939107644646129676) (lf 810742498443296812) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 16040960235) (lf 1071972723750453328) (lf 16040960235) (lf 16040960235))) (node (node (lf 87420906365063) (lf 3506559) (lf 7674728344649111994430) (lf 87420906365063)) (node (lf 8929043885775664726162) (lf 9297978751853001097240) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 114912858317001) (lf 1135006070465888308) (lf 114912858317001) (lf 114912858317001)) (node (lf 64329148440629) (lf 7010402336126691033100) (lf 64329148440629) (lf 64329148440629))) (node (node (lf 3691241495) (lf 810740302842593320) (lf 3691241495) (lf 3691241495)) (node (lf 138001528610995) (lf 100059853537308) (lf 138001528610995) (lf 138001528610995)) (node (lf 1810643) (lf 1008916275210747976) (lf 1810643) (lf 1810643)) (node (lf 16980549853) (lf 882808890587643918) (lf 16980549853) (lf 16980549853)))) (node (node (node (lf 872488965) (lf 3195187) (lf 765702100364902436) (lf 872488965)) (node (lf 88255274414891845003001860) (lf 1135023665269669972) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 1646665) (lf 7600959365160463040542) (lf 1646665) (lf 1646665)) (node (lf 15638241445) (lf 950367284923760682) (lf 15638241445) (lf 15638241445))) (node (node (lf 7379454317793297612932) (lf 3440993) (lf 936852087995236394) (lf 7379454317793297612932)) (node (lf 24741897609229) (lf 1134986279256981520) (lf 24741897609229) (lf 24741897609229)) (node (lf 130306960629901) (lf 109963377180726) (lf 130306960629901) (lf 130306960629901)) (node (lf 68726792233005) (lf 103364831543304) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 1225023080250851340) (lf 878288798956634136) (lf 1225023080250851340) (lf 1225023080250851340)) (node (lf 1098981675319574692) (lf 9298086838244058185752) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 1745107) (lf 1135007169977516086) (lf 1745107) (lf 1745107)) (node (lf 16980549813) (lf 7231862344203410636812) (lf 16980549813) (lf 16980549813))) (node (node (lf 10330573028832560988168) (lf 13087752250) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 138551150198964) (lf 116553870213148) (lf 138551150198964) (lf 138551150198964)) (node (lf 6510321749) (lf 1004417075240370184) (lf 6510321749) (lf 6510321749)) (node (lf 3162371) (lf 936838893184614436) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1105927) (lf 3506497) (lf 1044925280483213348) (lf 1105927)) (node (lf 10847144912192706764834) (lf 837748699420655632) (lf 10847144912192706764834) (lf 10847144912192706764834)) (node (lf 128106595147913) (lf 7527082322370501181480) (lf 128106595147913) (lf 128106595147913)) (node (lf 15638257863) (lf 104459175182392) (lf 15638257863) (lf 15638257863))) (node (node (lf 11476885643) (lf 3195245) (lf 9002893911361545863218) (lf 11476885643)) (node (lf 15906349229) (lf 711652311524687896) (lf 15906349229) (lf 15906349229)) (node (lf 131405666967695) (lf 13690830912) (lf 131405666967695) (lf 131405666967695)) (node (lf 1135037413527748780) (lf 7674593206973476683784) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 114909770817677) (lf 548892) (lf 114909770817677) (lf 114909770817677)) (node (lf 1107989974220161190) (lf 1008893184392282140) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 974931) (lf 7822320309438543102010) (lf 974931) (lf 974931)) (node (lf 16577880247) (lf 1044912086343680012) (lf 16577880247) (lf 16577880247))) (node (node (lf 12550627475) (lf 1597552) (lf 12550627475) (lf 12550627475)) (node (lf 105015844192414) (lf 113257214492700) (lf 105015844192414) (lf 105015844192414)) (node (lf 1843423) (lf 1004392886386851854) (lf 1843423) (lf 1843423)) (node (lf 3293453) (lf 855777398426681386) (lf 3293453) (lf 3293453)))) (node (node (node (lf 13745036271623) (lf 3244363) (lf 8707800041680603316260) (lf 13745036271623)) (node (lf 57728185999399) (lf 102264245534736) (lf 57728185999399) (lf 57728185999399)) (node (lf 15772262603) (lf 100067101294636) (lf 15772262603) (lf 15772262603)) (node (lf 13282160193960214593576) (lf 129756533588076) (lf 13282160193960214593576) (lf 13282160193960214593576))) (node (node (lf 95117487743109) (lf 3252619) (lf 1062963868517138488) (lf 95117487743109)) (node (lf 63225878470707) (lf 10201071640) (lf 63225878470707) (lf 63225878470707)) (node (lf 44535523123217) (lf 123159530176596) (lf 44535523123217) (lf 44535523123217)) (node (lf 62129856913489) (lf 882808890184990728) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 12147957893) (lf 10940039198) (lf 12147957893) (lf 12147957893)) (node (lf 1531963) (lf 12482723868) (lf 1531963) (lf 1531963)) (node (lf 6510288981) (lf 1135019264605519936) (lf 6510288981) (lf 6510288981)) (node (lf 16980598971) (lf 747685508603494414) (lf 16980598971) (lf 16980598971))) (node (node (lf 88521357615247) (lf 1008913531129298998) (lf 88521357615247) (lf 88521357615247)) (node (lf 1630403) (lf 10603724830) (lf 1630403) (lf 1630403)) (node (lf 876647) (lf 122608298491966) (lf 876647) (lf 876647)) (node (lf 3522841) (lf 134151156957240) (lf 3522841) (lf 3522841))))) (node (node (node (node (lf 1597573) (lf 3211559) (lf 1062977066146562152) (lf 1597573)) (node (lf 319523) (lf 10939662400) (lf 319523) (lf 319523)) (node (lf 5302198343) (lf 7379535385880762466334) (lf 5302198343) (lf 5302198343)) (node (lf 7852597349) (lf 1062972118612672548) (lf 7852597349) (lf 7852597349))) (node (node (lf 92918464454789) (lf 3359063) (lf 8781587019075087368230) (lf 92918464454789)) (node (lf 10994736873683535806474) (lf 1134986279256588304) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 130305886871749) (lf 7822239236948668891180) (lf 130305886871749) (lf 130305886871749)) (node (lf 16846282987) (lf 630578718380752904) (lf 16846282987) (lf 16846282987))) (node (node (lf 113810124955783) (lf 107212047613968) (lf 8707800059272789360708) (lf 113810124955783)) (node (lf 31339638579237) (lf 7822257240352062128152) (lf 31339638579237) (lf 31339638579237)) (node (lf 114912858284177) (lf 1135006070466281524) (lf 114912858284177) (lf 114912858284177)) (node (lf 64328208916533) (lf 765699906978791436) (lf 64328208916533) (lf 64328208916533))) (node (node (lf 12282175639) (lf 954855490918711336) (lf 12282175639) (lf 12282175639)) (node (lf 138001260109995) (lf 954863182198259740) (lf 138001260109995) (lf 138001260109995)) (node (lf 1827027) (lf 954876378217087054) (lf 1827027) (lf 1827027)) (node (lf 16980353213) (lf 7674701296663068655630) (lf 16980353213) (lf 16980353213)))) (node (node (node (lf 4630618117) (lf 3424567) (lf 9002776810074652622884) (lf 4630618117)) (node (lf 125905692598437) (lf 138551552344176) (lf 125905692598437) (lf 125905692598437)) (node (lf 57729259970569) (lf 9298077834343338311710) (lf 57729259970569) (lf 57729259970569)) (node (lf 16443547845) (lf 1062972119015325738) (lf 16443547845) (lf 16443547845))) (node (node (lf 1006739467) (lf 3539297) (lf 7674701312056231444522) (lf 1006739467)) (node (lf 1351139264859291684) (lf 819738698689249304) (lf 1351139264859291684) (lf 1351139264859291684)) (node (lf 8707854109071898132620) (lf 123157516910646) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 110016824868412175078228012) (lf 1062937482117349384) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 88520417992845) (lf 13087473688) (lf 88520417992845) (lf 88520417992845)) (node (lf 34638441930791) (lf 1008889886931681304) (lf 34638441930791) (lf 34638441930791)) (node (lf 1744981) (lf 8265060179407863906358) (lf 1744981) (lf 1744981)) (node (lf 139104664461525) (lf 846767998806310924) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 88520954929289) (lf 1597504) (lf 88520954929289) (lf 88520954929289)) (node (lf 1564735) (lf 918844280247222300) (lf 1564735) (lf 1564735)) (node (lf 6241820749) (lf 1004392886252634124) (lf 6241820749) (lf 6241820749)) (node (lf 3293443) (lf 1098968479770247204) (lf 3293443) (lf 3293443)))) (node (node (node (lf 2617368583) (lf 3195205) (lf 882808892064038948) (lf 2617368583)) (node (lf 127005875314855) (lf 79172353622032) (lf 127005875314855) (lf 127005875314855)) (node (lf 128107132035209) (lf 6863008542915004121128) (lf 128107132035209) (lf 128107132035209)) (node (lf 16040911015) (lf 127558314950712) (lf 16040911015) (lf 16040911015))) (node (node (lf 15944059559947) (lf 3285391) (lf 104466221613112) (lf 15944059559947)) (node (lf 130303739076749) (lf 94568200896536) (lf 130303739076749) (lf 130303739076749)) (node (lf 8781650092566125297862) (lf 917568) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 7584211023) (lf 846770197561163784) (lf 7584211023) (lf 7584211023))) (node (node (lf 14026940553) (lf 107214597963804) (lf 14026940553) (lf 14026940553)) (node (lf 9076653868811560468630) (lf 810740295393411100) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 974871) (lf 9298086856935755857978) (lf 974871) (lf 974871)) (node (lf 2023657) (lf 882808890453426188) (lf 2023657) (lf 2023657))) (node (node (lf 1279072873654468620) (lf 837768497676632116) (lf 1279072873654468620) (lf 1279072873654468620)) (node (lf 12819284126) (lf 138546787516444) (lf 12819284126) (lf 12819284126)) (node (lf 1585320401323098192) (lf 122608164126734) (lf 1585320401323098192) (lf 1585320401323098192)) (node (lf 3244303) (lf 1062942981286101034) (lf 3244303) (lf 3244303)))) (node (node (node (lf 40133852274697) (lf 3440973) (lf 9003074047650059616292) (lf 40133852274697)) (node (lf 57727112224777) (lf 116557896908816) (lf 57727112224777) (lf 57727112224777)) (node (lf 15772246155) (lf 112161729380396) (lf 15772246155) (lf 15772246155)) (node (lf 15638241481) (lf 134154580099188) (lf 15638241481) (lf 15638241481))) (node (node (lf 774698310208405636) (lf 3375485) (lf 1062953978281427006) (lf 774698310208405636)) (node (lf 92487031319405306755432466) (lf 116558433779736) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 53331750395977) (lf 138553498501216) (lf 53331750395977) (lf 53331750395977)) (node (lf 1657386792662171728) (lf 1071960074534895624) (lf 1657386792662171728) (lf 1657386792662171728))) (node (node (lf 98966248243332) (lf 878301993499017246) (lf 98966248243332) (lf 98966248243332)) (node (lf 94905178124557991190806554) (lf 13825064988) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 6510288921) (lf 1135020364117164096) (lf 6510288921) (lf 6510288921)) (node (lf 2072701) (lf 855771899660582926) (lf 2072701) (lf 2072701))) (node (node (lf 105014032031887) (lf 102259078201402) (lf 105014032031887) (lf 105014032031887)) (node (lf 97926090784102505085681668) (lf 116558836432926) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1925349) (lf 129756533358700) (lf 1925349) (lf 1925349)) (node (lf 3473693) (lf 127555966599272) (lf 3473693) (lf 3473693))))) (node (node (node (node (lf 1597575) (lf 3162411) (lf 1099008062188847212) (lf 1597575)) (node (lf 1368227) (lf 138551552344128) (lf 1368227) (lf 1368227)) (node (lf 98531217785703672605851654) (lf 9297996769550045495326) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 7315693637) (lf 116011094556710) (lf 7315693637) (lf 7315693637))) (node (node (lf 110512261111941) (lf 3359067) (lf 9002812842170206535722) (lf 110512261111941)) (node (lf 129205167038635) (lf 7600977371862391160848) (lf 129205167038635) (lf 129205167038635)) (node (lf 130306155323589) (lf 102266661453876) (lf 130306155323589) (lf 130306155323589)) (node (lf 15772246187) (lf 7674476113383164837896) (lf 15772246187) (lf 15772246187))) (node (node (lf 927828394321764490) (lf 13087408144) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 12685058227) (lf 918817891968090136) (lf 12685058227) (lf 12685058227)) (node (lf 123709085556881) (lf 7600896327959819272246) (lf 123709085556881) (lf 123709085556881)) (node (lf 13724936101521842143284) (lf 1044923083876270092) (lf 13724936101521842143284) (lf 13724936101521842143284))) (node (node (lf 12282224791) (lf 12080144436) (lf 12282224791) (lf 12282224791)) (node (lf 9224227824150619963546) (lf 900822184887795740) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1728715) (lf 116009215262728) (lf 1728715) (lf 1728715)) (node (lf 7986864191) (lf 8781587005880947834894) (lf 7986864191) (lf 7986864191)))) (node (node (node (lf 11074084997) (lf 3391803) (lf 7674647265562168016932) (lf 11074084997)) (node (lf 125906229502117) (lf 6862873421732043227152) (lf 125906229502117) (lf 125906229502117)) (node (lf 99135754527523827993837576) (lf 1134993975838375966) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 1892455) (lf 116010422566962) (lf 1892455) (lf 1892455))) (node (node (lf 5033517067) (lf 3309923) (lf 8781587021274110623786) (lf 5033517067)) (node (lf 11611234445) (lf 927825091356753944) (lf 11611234445) (lf 11611234445)) (node (lf 61028331806735) (lf 109963645616186) (lf 61028331806735) (lf 61028331806735)) (node (lf 139104127590605) (lf 738665109437841416) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 9731956873) (lf 918841536568459288) (lf 9731956873) (lf 9731956873)) (node (lf 93696104730989123407757334) (lf 10603446300) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 14832804037) (lf 9298113876334496874550) (lf 14832804037) (lf 14832804037)) (node (lf 9298262528114529304756) (lf 846770197829599244) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 2080612379) (lf 14228676692) (lf 2080612379) (lf 2080612379)) (node (lf 35738356211743) (lf 1135017065582231580) (lf 35738356211743) (lf 35738356211743)) (node (lf 6241755165) (lf 122608164110348) (lf 6241755165) (lf 6241755165)) (node (lf 3178761) (lf 103365234393126) (lf 3178761) (lf 3178761)))) (node (node (node (lf 13355786375) (lf 3342661) (lf 1071960076413943844) (lf 13355786375)) (node (lf 1035920284480454790) (lf 9297870661063897497616) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 1044949476249747592) (lf 837761897184313384) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 62129454243913) (lf 122608298721342) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 42334217707533) (lf 3457393) (lf 130854501072952) (lf 42334217707533)) (node (lf 11544101008) (lf 7527046284777389129752) (lf 11544101008) (lf 11544101008)) (node (lf 8781650092016033906830) (lf 113263388508236) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 131407344877774) (lf 9002812823478508863496) (lf 131407344877774) (lf 131407344877774))) (node (node (lf 1237139) (lf 112161125400604) (lf 1237139) (lf 1237139)) (node (lf 35737953558569) (lf 918826688060915740) (lf 35737953558569) (lf 35737953558569)) (node (lf 1728663) (lf 927851479636181056) (lf 1728663) (lf 1728663)) (node (lf 1024123) (lf 1071960074803331084) (lf 1024123) (lf 1024123))) (node (node (lf 156136825397260) (lf 837769597188259894) (lf 156136825397260) (lf 156136825397260)) (node (lf 21475369022) (lf 756691603112132638) (lf 21475369022) (lf 21475369022)) (node (lf 193520556769360) (lf 116009483894820) (lf 193520556769360) (lf 193520556769360)) (node (lf 3408145) (lf 103366039699506) (lf 3408145) (lf 3408145)))) (node (node (node (lf 79791760533807327459983364) (lf 3408207) (lf 936839987327336486) (lf 79791760533807327459983364)) (node (lf 128104447402149) (lf 6862999522521609830416) (lf 128104447402149) (lf 128104447402149)) (node (lf 59928820162629) (lf 138550008840236) (lf 59928820162629) (lf 59928820162629)) (node (lf 1049465172316979368) (lf 1071979319612260414) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 918828891447050372) (lf 3473789) (lf 1044949475376562256) (lf 918828891447050372)) (node (lf 133603213615283) (lf 6862999526919656341528) (lf 133603213615283) (lf 133603213615283)) (node (lf 53331750395921) (lf 7527091336166825705524) (lf 53331750395921) (lf 53331750395921)) (node (lf 16846332147) (lf 8781505937789120135176) (lf 16846332147) (lf 16846332147))) (node (node (lf 116560313385092) (lf 900827138461597726) (lf 116560313385092) (lf 116560313385092)) (node (lf 138001528627387) (lf 16912449564) (lf 138001528627387) (lf 138001528627387)) (node (lf 761883) (lf 138546787516480) (lf 761883) (lf 761883)) (node (lf 1711436586065690716) (lf 1071944681774759950) (lf 1711436586065690716) (lf 1711436586065690716))) (node (node (lf 8191210140627843072142) (lf 109962102112320) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 117111747322053) (lf 6715425577628246376478) (lf 117111747322053) (lf 117111747322053)) (node (lf 1925351) (lf 950352990869733412) (lf 1925351) (lf 1925351)) (node (lf 3408159) (lf 882809991307231294) (lf 3408159) (lf 3408159)))))))
set_option maxRecDepth 524288 in
private def p36388 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x23cc47a8809104208ac2f5921ca44b3bc42f6c2ad0e3e3b1410a82cf059a3c142f68e9ea34346847595223819a134c08c922180c215b290fc163064a466a90ec0bb052d46860a191a08f631ec4404521b8e9a486633e875aa42f0af47785215842a099c127521381960a9a908c47b01c9483e2d59121093203fa906d1691011482e3ca83b490bb22a442e51bf8e3e3b1415791bea41347244045207893612bc2d552058846117a901c26b1d9d17b634380b90f6217b2900c16323ff010c0bb51fd893216aa8fbc6430cd547ce25585aaa3e31a1c35b51ed884a00aa466c0b901cd207e0b182230e3e3b1410a8f2f06220cc41b78381049a3b6440b91ad05251ece38f8ec5005a00e4780854302c605f23aac81f102a0a5414985ef000e09422f6c0b90e3e3b1410a85ed052e1a1c3aa8f048bdb208c3d988310bda3b3c404871f1d8a00d43aa8f050c423b0c1338ee48eab0b3c77845ed90aa202438f8ec5006a3bec10f91ed1e0619442f68edd0eaa0c548f88ec323ee3c044668f0523fa47cc78451fd9e020994380862907ce19fc217845b07f60fbc29b912f0e7d23361f3871f1d8a202401a8ec304ca233442a8687090a47141fc8f09085e18ac33f51f7862a47dc78491fb82c647e6025854302f947de38f91f31d8947d68bc867ea3e70c7477251f1862a1c7c76286130c4218943138f051e123c0438083ed225e47be2a1873e8eab194410f871f1d8a08546d68daf046208a430986250c4e09947848f010cfe1d548bc834700ce09822f6c8090e3e3b1401a821506e247bc11885ed05e60ccc77251ef8e3e3b1418b8ee4a3db202438f8ec5006a186c76182751dc947ae0348260a3d319642b648ed8096459a3ddc7bb11d9231e47788c6a3cf1a3c36451e583a2073c01547cb91ea1f2a8f1c8231032462a8f0c6070dc11ebe3d7800ca3bf073c1ce51dd8c961b828edc217066a0bca8ecc69d0b55475e47488f51189104e1f684ad0825475610e8049064e0922416c4a9092e16aa3f7c8f310591ef63de87eea3a7169425b51d1906223bc41151cf87da104a8e6c0690ad923ae325867e91af235c47551cb8a6e1c6a169c21d008a0b4c120519d80c6097a3d8c7b1233923563dd88d4a39323cc40a51c7843a013431d8246a38b18741f38037090a0ff438a86b6a387233435a51b1a362205240cc7b3103123062f987bb118147061f7806509aa195421651bfa32a3b628dec6c723771a4434985aaa3731a3c37051b78c2200ac12c861100561d448dac1a106a946ce010829d062146c63d888c30ccd46be40b91ad91ea20828d5c27b043a46a412285f50bee46aa8d4c00f0022097c2ff82a690671a5415347b58f6a20ca41dc82d11e620ea8d2d1690f91464e1f6804d0c76103a8c8c3ed009a18ec208516991e6207a38fd1a5043a012438f8f050c6a46a4124482f91ea20ba38fd1a90e3d454e10d826f066a45a238fd1911d3e01248d28ee5043a36b412482410c2618bc31d863904f63c0c7848ecf23263b6438f83191dba3bc40b1817d22a6172c1da471f9e12099438f80f7234f0534759471f8c8600840608ea5231631b440a87b11186239c333817d0d5614dc38f5193a34a087488f91911d3e031415351918d4601248d2821d01aa469c76c91a9049209048c985f90c5e18ec31c827b1e0212d4778848523223b947678edd066a12ec67f5169a2d2002417a51ab84be006415351a78566469c8d4c3271de1469e06a86a300924694772821d049217e4317863b0c723c047848485096a322418c8edd1e5e12ee3a6875a896b12ec2c884b4a34b0b1c77851a388e212da8d0c1f50415234e35b80e711a61f3e45487cea33f1f3442cc8ef10b1467640f8296a3371c041885199843a013431d8244a32f23bc406519587023bc28c9c049049217e431c8ee51e120c647788edd23230e040b18310917b1ecc45e85f2a31f1a6c153518d903e23cc46646cf8b86179a366c6cd0bee1b3a8c5c21900ae09428c4c9070ff904862ac880111e2226a08fc11f003204828c3c0530c8609428c2c0d10b55460e065869505551ba634786e8a303173c29085e6a2ff173c8bec52f0ad945ee2e7851108da13628a4c5d1229145e6223856ca2ef1a6c3714dc19b82370c2b6517587160c4c30382aaa2e7459436f5171874245be3b987710c2145b689b820122d7072c01551698c86094a8b3c3ed0a8618dc20951658d321a5c2d55163915a19be47d888c8cdb19bc2f4866ca2c3072c069515f8b7614ec0eb888f22bb23c43fa515b8b6a075c2ec91598fe6455e47d88aca2ab11942445153843a09240be86390a89454610e821f051d453e1e68cb6a29b155c3d1514b8ba21084236850f09b1452621084dca28f10842e7851509b145163b7879c8dcf1a6c15546e58dce17fc37251438ffa241c3f351418f4644fe40288b5121d44f60e28372a2771a7c2d54885870e033c154439b90ae23d44424399873616a41cc46b38d0e1aca89cc6410d161b7289bc1990392080289ac6b90d7e1842899c50101ba04ba898c1bf225544be35d86c10c2144b60e681faa2570efc89251298dde1bb488351278ade16bc2ed5125831e0792891c5b109fe1222890c0c3018e16aa88fc60b0bee01241244f2f82c60c3a761c21504593a76761803500623a72761cf2f005e3b0a88ec04301f1) (ReplayFast.packedGroup 6 0x4bf4980876f039a0e7c1ce822325da0c0c8d4819f260f1d341aa51a98196018c8d4919d0c0600aa980d2fd18f63104980930725ef31bc1e092f6a60f174c780930584060b7a97ed2fd18f54c0e2b981aca5fb0f340e68c4125fa4c061af8c6ea5f7064c2e9820303f206ec08592faa5fb0edc97b83b725fa0b7a97fd14919214bf60c985d3040607e40898c6f0e8e31e41f08847120e24143d386d718f94bee0b492d6a5f322cc45a884f07c54bde9368ad6a5eb492c42452f38b82076494281aca5e30f248a0515d8fd645740eb52ef82ea05b401552ed8ba6067c0e68200a5d715a42b38350a5d3172c3ce52e781ba075a972c46d0b554b8e2d384b8a5c31ff448281e5069f16243d1434d869a15ac1a752df8ff222d44805141a282079296ec5930b2a0e7292dc5d324b54b6e8df83dea5b3028c0dd52d7812a0224015483f91f620fa96ac52d07ea14e241ac9071069225e48388970ab14b4e2c4925ca5a3214c42852cf921a220e4708882a59b01dc0d752bb87964aea965c3b907b94b26176913c8baf15d428185d6a58f0be41a952c58a6616aa961c6510cfd4b06890802aa57f1d7c92e52bd80ee06aa938c62f04853c260df875f079207647849270a5771d7c951d2a322494ae6483890524c14ade2da9258a56b0bac1a85281908e213c48388b50ffa22cc94081e4a56718bc0b78244a56349640c288b703ca201e4298806a55f3f9c7fe831d1f514ab62e2851f0bcd20de4788836a55716d42bb9259035a4aa645792a791e21faa952c74b0e921842951d13f24b94a868f481e491f323ec47c877ea53f1d7c94d529d908e213c48388b50ffa22cc0f2857f0bb54a6e1e0925524c146fe8df8904a4db16d49365275a4ea1ff2935c04302ee008407f4805900a49ac1ef529987fe151294bc51308da12ca94ac84707bd4a4e31486c8a523118c25c528f8a5e1512946c8b511654a2e0b1830aa4db15dc93685daa51307140ec528783b24a1690a87e8a50706fc0c2919503c9450e8a181ac8167061492440b18162003c05952818a96176a93fc077087949f639287330c2148ae296922aa4f70be41cc52798ec61df293bc2f9073949d648388aaa4e7176c455890724e31ff4482922ea4631704918526f8396042c0fc52358ae614b491a526d87ba22cc935c8b5109d49a64559267920e2412932c74d033e498e17c8350a4c31d1c1e087a2a4bf22ac893525d8e8e0f2c3d1525b879a067c8965231878648c292cc5770bb5495e3d19255920a241c929c84707b949462d991a7247223e42a488fb249f22b42ed524d8842117a925c8fb11f149261dd81c703c9491e47e888f0a7949164569126a487224c45a89010ef9490606e86a91e4148fe221888d911a23ec43351578efa455c893488f91e2223a91ec5bb247714b42b7853d22c6449a91cc75f234e1e8c91bc8f911f6242291ac53d035a48ce44688fb0fd148c63af91a711f223ec3ff8909245f45340f2522d8ffa241c45585daa45714f444788f10fea07628abd15711f148a6297873122ca1842913c7210e561842912c8b51009487e8ac81d8a42b23ec3f951eb877e44c48f4c3dd0ffa46fe4838846a34f1d7c3be519583b2459e3fe8f09920e1fc2780c193225911de23b85aa8d9f173c3674ed9839607ea116c03904592056040881511e61efa74fc69b0dc1196610f865923d536b63a591e8990b181c3058167062122161108885230a0a9a621c04301fd1fb645a87ec901b1fbc40447b18c521b2a3aac21505e2001411845ed827203da1a2c3370c8e4852080c345020217b4778410182020de477841018f621d548df8e9f068a1c7c7628dad1b5e3bc41c0838507063b641588f05240e469c07ec0fd002204023d9cc8519020d7c62147558eaa0d1417047558f620dbc77d83451dca1c7c76282151b5a36bc13291951db2203476783370eaa23cc404921f05f2489418e8f091de21ecc1c28383045a189c3108f011e0a012c4169166a44b1c7c7628215045608a431287b31e11487e7728ef1063e487c640480d84ca0a0c38f8ec51e06186c8ca8ed90f620d14772880d05f23bc4636921f8e3e3b1418e8f090f220ed2406c36f1dca088c38f8ec5042a487c13186571e0e1a2c14a8c7318de208c1ac88ef101a08aa90fcefb1b5e018c0338c7318de0efc7788be5070608028cad1950f61207e34a82a48f633bc41a285ed863e0eb21a2cee50e3e3b1410a82ad1de20af416782cd1db23c1474f86210d0e00d405c83451e0609d43d8822c868b489477882bd1db20b3474f871f1d8a00d41678f050d0e188440f82ad1dca08546d68daf0bda0de49138ecf04ce08b440688ef11a20d1490f8f01090a48a290fd21f08f648a635b8777063e0eba913c22306861944141825c8bdb3bc415e85ed1db1489677882bd1db2088c3818163063e0c441bc9224868b064c1a283cea43f18b41f691790096103a90bc223243d483634782daa3431a2c90e481f9de2485c76c82cd103e02e474f4ea58ca20a0c8ce481f903e3b3c90b8ed9055a3b9438f8ec5042a0b3c16685ed1e0a3a7c1a186210d0e00d414b882311de2034118822d06ca0d6c656481fa42e3b641568ee50e3e3b14133922523423a9405d805710420c5418e8f091de21c0440f482180ae085441082510bd217bc115920d2439208610a8815102e)) (q (ReplayFast.packedGroup 6 0x1562438c8fb10e121d647d8874905723ec4154899920e226241ec9071079211642288d8914721144654889908a222242fc84510bd11ae454846a883f22a420f47d991521f623e2c8a90f8917ce47985f28f5f23cc3d747d391e61f4a2f9c8b90be5228645f85f2913f22ec2f9458b914e162a44ec8a30b15226e452858a9133227c2c548719142162a2acc89b0ab121be44e855890c722642ac446b90e211aa430c86f08d5107e431841e8f73218420f400d8f720032978c769038e4bc299ec64304a7085c12952998b924a6299dc19303f54c262e59308a55b173c9564ed98ba63b62945c22325153c062e98f00a34308648d052138442484a8cec21f2339460e1109182a337088c8cd46e784421b9a124c21d0491091e10e824688170fb4205441187da1042383c5330e0d090e10e8242848b08741224241843a0902130c21f04c1098e10f82628547088415145e78b9e179a12fc21f04bd097610f825c84b7087c12d447987e211e2206c3ed0819103e1f6840e89b3174426c442d87de10b2155c22105550a9611082a48553088415442a784420a9a26dc5d109b5135e2e884d689bb174426e44df8ba2137a762c71f1d893b760808edc8623088c188431384460c4a187c223061d0c2e111830a861b088c1864f2f84463cba99cc197037507fe2e981fe83f3174c0fc512d8ba644b20fdc5d303f507f62e981fca5db0f349764ea5843e3a928d5c2bb235544de2e99136a66f010405442018ba6080299ac4230ad94cce0f193318b0e130a997c4210a2e117a996c46d096d4cae937802aa61314bc39b9308a6531744210856ca64f20fc3ff5325837605ac96b526f8ba649ba991c44f0ad94c8623180d5096d491e38a9246a63f173c2e2851b0bcd4c2e1b1930aa63317049445315837e4aea97fc90110f722d443d52478a5a170492352e791262402923d2470ef92236446843aa5c3042c087802aa5674a1c0d4527388da171428884b0a4e3081492d523d8b9e0814780522d830a07928f4c5bb251136be10e927099374a9c0d747eb87b2495c42585570a9223c43f581ac8a8b15143d58c7a99334b441ed454598e615146388c978ed20ef464083df0a92214642887a310a6244264ac76d0ed61842649c7f31091323e2ca85a90f3921a64788868991b4aa40d44c8b87b24c340d74c898af206ba643c7eb11e2212c1ee47fb90a61fea482c907120a1e8a640c5b50bb6310645687f391f61fcc944483191de20c2573c907120a2b963b483c70e8e1e8a56fc5b50ed207141e48adda4e62b6e2a5854922812b663b483c72591110e1fa844294d321f44324a6781e200aa29dc52d0a7515163d5854493374854424499991b61be2498c41708811ff62df92e68f6708248c0454594ce310463985450f662b941b5818512621ff44838847262924c60df83c303c91ece2a28a6718e631042da931f0f66152c2a4856f0aee15d45348ae315ba172c94c8adf15ce0f0c97084fd120e22ce45585dc8f67299c63985450f661d34620931f0b6a06fc3b783c30bb64c6c455893115b2241c1d3872f05f21ff419781e50092060412283530bea18d412f879d0036172c0bc47b394ce31cc2a285b5037e0f0c2ed931b11562b6c48387fd225515165338c73037e31042a2899b0f6632341d392b319320d7c89583bf23d11ece1b281bf07864c6495088490aae23ec92b87f315c115166398a67188222cc2b78575263e29a43d98c930e9a065c4cc8c8b190e1d6c29785cb253205c42a28c890482114422a9179191e13f47098daf04e639523d9c8b30ade31045338c73263e16d40df83c325021ecc0b98c9718db0d7c1f047b38f660f82534c72f0e5a322a459ca6718e631044598a69190231b4649c3a705f24acc648c21d065d3206384872f0e5a48f46454a698b6a0d9497c85da916716d40df922d037e16d499093230ede32041d38173192e16d464d85db115e23c443488b3116a238c45688fb10ea22ac48389050ffa06fc1e1927303ca079c2c281810aaa155c08187a70da21b5c64a85d125fe4c942b384dd09be1644236879d19261a8c24686fb14d2198c28b8c90a64b326c3ad865d26494bfe270850325fd4c962e886fb0d461e742c785cd0ada324c2108c9107ea10ea991c72f190248b6916912aa6430d948f58c6ea63f16d40df83c325024c6298ec04902f14c3e987832e8f6f003445487b6a63716d40df92b0a6330d941ee518f8442463a98bc18503594c561e183dca627074423885aa94d329a406e8c92a6230f2c892453d8a5a14f2987c04904894c1690a87de94cf1eac5334893916a224a3f2c8530fc94bde7858ec904d63b4a43ec90710f946a63b783a724ed20ce01d80f68363088441941a98362152c0d44a6797ca46a41d38a6718d92b862c4857d03b1299e63d8c4118e60d942da8a67079a4bb492d92f70426044c1f1884f116a22cc95b85dd224e2b8427284eb15c62b7c97e8adca5ef4c1492d4a6798e631041b28a6725ed4c36953884a94cf16d462083650ba64c34780820307c6213c45a88b30bba299c2848c7ca61b16d46208365076e0f7442788b51166176c2a4884911f61fcc92b858903b14a66297929891bf238446f530b83124aaa984c4050a8946a663991a917c94c060de81d8a5671d3417c872f065e4acc3ad52fd8a5e1cb42e59298a353) (q (ReplayFast.packedGroup 6 0x49d62b4845ca24b49d4892549b8852044426c5327a64e0dcaa4cc1c9033207eaa0fd41f07f1525e3348081292b1f144645493899e149aa48c4e5291f1194262536d833a4db28bac4f908ca105c8ba51438ae606fc8a14ad995b220fc4848ae4a91b16240ee52358b76062491a548b8d461dfaa44c1bf2459521e35487630efd521630386caa90711e42d5489b913624028a1c18f22864492440c4171101490e921853c8f9b465c3e654818d5e1dfaa3fc04928fb18e4124547ba8f22fac1e48caaa8f30f1c1e58beca8ef012c8e7488180ee2202a3ac90b15c951ce2be85daa8e31e9c93485d88897112c2b6546f8c9e19342b6546d89f248faa32d4651ff951ae92285d8a8d3044c0fc41ad831206b2a33c3f50a754b9e97391a68e071c0c797429381760a4aa32cfdf06363ea2a31c29f0c213ffe1fa8ffea8c307142e081daa8bf14242ee545d8b6a4fe2a2dc0a726714bce1ae92f2a8b34a9c9815287a50e06aa922c905115505fe90a924482f705fc009817aa8af1b6c4505455a4961ffaa29c30505f21cfaa28c0110155513e44c87f0a6e715c49b9544da4961df2a22c7b72889003642f800ca897032c0154861917a2182a24c8c100de0032a23c6a90919491e3af9246a88b1b4c45054438862225aa20c5bb037e487e90f92b6a87f4c64a1ed159256d50ee1ae81aca87303141535437a71a22aaa1ac3f10b5550ce1f984b2a86316bc2ec5275a4ea449aa17d13f0f4d50b623684b8a8571a7c06882a6907320e441b922525a7242c96951a9839a46a298ec2f923520cbc0b0931ca853071c1e4876915b9509e02282488cf719d433d8610a84b228442e83f8a847161c24641e3820a078a9dec1c7277950863548b66a83f217c409541d8c66103aa0dc02b2833072c08a81f8a62306fc98853c98dae1d7c93393c90f4a040c1db81fea82f1fc40ec5415837e0792a09c42d0ad94d560c79354a823063c95f87470ab2242aa07c6a307e612e29e7c7f1231221f49e781e2a81b448407b4f6587ea3d92421c3731086240aa05c471097150269fc9407a2b2176aa02d28d0bb5500e028800ca803030407b53ff8a2e4ff621084d6a6cb48549259364a7f7161424653f9837e07629fbd28d0bb94fd62328898a7e71d2438353f18b4e12da9f7c63708214fb620b9340a6e316bc2b784f707ea4dc29f5c11100554fa62088633096d4f9e9d4879ca7cb1dbc1d3879ca38717cc8e153e3814206ea9f0c3050e0d4f7e3a3936aa7bb19e430853dba44e1d6a9ecc46d09bd4f5e31d91cea7ab15ac0dd53d3910622c29e8c19303754f3e2aa84c2a79b13949a053cb8dae131c26285550b0e078a9e4d26710fa1d7c36b87a10aa6131a9e3d21503ad4f1606e9394a78716943ce53c1910624343d353bf8c961b8a91fc3f50b6e48fc29d53bd879248b29ddc42b22fd4ee69738778a76f06243a3886f121e1e829dac4c1259e1e82440c185020a06ac9538880a7671ef44815233a46614f29d8c86908814ebe36b901d8dca40729d6c5b90e2a14f29d5c555035d4ea62d284b8880b1cc4202928ea74f19f433c840ea6ab071c9aa53a581564e8e00d8176a743220c401539f992a16aa9cec7090a794e6e3af87a0a7331d6c32e8440a72f010401d84b4a72b16fc90a887503ae161c2445393808603da9c8c46f0c2143c637290f085f71d3c17d8706a71f16143d0538da312499c969d2d326210e5e1cb85aaa71707341005389804205da9c3c415112d4cce065918e910320044409332a70b1cb494781ab07e64e0e2aa843ca703108426c537f88e212ca9bec04108194dee318875aa6f318c4364537788de16aa47dc1a111f54dd60c281bf03c54cbe052867d265d493e29d866f249d4dce1fa853b090e21e444853718a7619bc45685d8911b16dc1fa888d0a754dbe0b081f8a6db0664015536b8ebe1e8a9b4c1ff26cf07e40e683d0a6cb2b843be53638d521bda9b0c67d245211729afc8fd0ef94d7631b840ea6b73b7418b8ec4a6b31b449abc46d09ad4d563b483c522814d4e23284c2a6a3186c76151638bb2458c29e534f876e08029a6c7b711414d2e080871f065d4d26316840ea68f170493c5233a46606aa8dac25523694d16026863b04914d0e8c488ab0bbd4d0623284c084ff0c8413f8352a67f485445f523b85f20d32915c67d08be48a62b3875aa43b4a3c0ba840ea3674a3c8c3c04b081d45d636b84c0a2db19f4230515f8c5a102a8abc1a11e13017c2b64907880e4a3a47dc19b005523d624384c110fa21ca479c723245123c634786ca91df16cc8ab48e98b823c22470c5bb245523662e9916c919f14b48af48cb8b5e48ea45fc5c103b122ee1119174845b189c11648b98b82469a40fc221103d22d610b921c9153008c8d9485384e2461a126c21704990bd610d82f485e7086c17942f784360bda178c21b05e1094610b8250849f085c127429784320a5a149c21905250a6610c8298852b086414a429b84320a6a1fcc3e707f10fee1f383fa87ef0f9c1fb43fd87ce0ff2115c215045508c610a82308a7314b429c422f842a08ba114c2150451210e4298842913722d444d486f916a21ba3f1c8b50fc51fe645a87f890d722d443547c391de1f0a44fc8f5113d229e47a88e890af23d442b480b91ea202a452c8f5119d21e647088788fc323843f0455991e2) (ReplayFast.packedGroup 6 0x55525f3cdb12b122f9a6eecdb117ce56246f64dd78286375a5f3c5d307860ef45f3411f8286047a6e9c2b5055e375c6ee95831ba55636328825cab171bf417b55838d2a0dec15240e3806a038a72bce57045d54fe2ce859b064e0c84a9c83a12356554a6c0cd812b0d544e0e3922c851718bc145803f0489370e142953e9b0336042ce859b2b02370cac195390742554c8d5832f0f1a544aac1c5d32a72554617c83d69b4b36846d28e089ceb383415a8e709b87174cac14d819b02370cac58dbe9caf014472b88109b033604aaa4e578f8a01f26c0c5cf1b0239d472b87ad0ac615941d38327063e383c1a895509caf054c09283150ac6173c2b285d3006a1eb41d3820f03460c7c1a895511ca236ac139805100fa39e441c4da59b4a09dc72b558b8b9e49dcaabc3a70f5939d66c081591ce939e63e288109ceb36c42e8950b1cce39d425f8c789c9b17fc3654d8182b2054c0928e7d1c9a360473c832d1c1939e62cd858d0f3a56026c0cdb10ac6555c3ad950b0ba216642b0858d1b52399c7068e75051212fc8cc8e6308b612cc24084351b01393605b8315006a0ad47268da91cce39c413980512aae39e4312950b045e39d440484bf0fa6042273ec5630aca0c9c18f958106a20e9c3ca95511cfa0ad470755879bda5614ac39589874e5602ac3d2771bdd56162e995812b070e9c1ea55818b9e1eb2118c4570159038e0718230aab7309c1fa8c20aaa3174caad95512ab6174c603957f879234628e8d1d105e954fe328805d04c138b634382969b8354fc6f74db18ba636c41d283d5055a0c542b085630aca55fc93b82bd058e0b341678e2d1c1e370473e80b90d0e00d414b8823232e1884118557f8b9e174c5b88cd517de2b7c65e480d85e22034118557d8dae33b2abdc6d716ed553e031825aaa4749dc70ac5d31c2a553a6d8cdb12a46397aabccbef19a2041453855239b62174ca918e159c2a55d45f7957787822faaabac3c3079632b293bc5d3077a0f0c5f65139897e44e270ac59d0b3649da6d8d5150582544a6d0cda104f209cc70a4da19b6209d46d05573807a02b2ab8c05d04bd55be02e956d8ca2097aab5c1a300f955a6093805100f94d563a39354aacf10bc2915565a41254aaab1c5d307160f52ab0d5551bdd557e2ba8d60aabb189437e8718aab7174caacc3c307820ef460240e38f9a038a179c8090fde0bcaaabc5cf0f1a1eb2aaac5cf0ba60842aa9c59d0b36158c2b285d3073a0d4c1eb425984b20d4aaa8c3cb078e3052aa7c5d3197a55361e48beeaa970f541a85549a5020f7aaa3c0532a395516140805d2a87195c12f554186e20ccc179553f8b9e174c0a98210aa7b0cdc127553b81760a5aa9cc5d307a954de0298252aa27166c2e7858d2a261eb2a9ac125023d54ce904822aaa631a2c14b552f824a03e2a96c32f0e5e1eb2a95c0572a3954562e9951507ad54a612a92eeaa4b2fac1e18cacaa475494a919527878632f2a92d5230ba62fb2a91c5d32a430f241de8beeaa3f150ca76551d8c8e0942a8ad51507a9546e35e8610a77f1a6c9df551981961b9aa8bc1bf0b6a075aa8ac59d0b365452a18c56f2861545617c83a0aa271cbc3ce55118cd2543e451881caa1b016408d550b8ba21b92a84c657233920e601a8228824717442e980cb00c6048a1a0c18f079620e41a0550780623b0aa82c06900c61362a81c6950582484aa80c0351d8553fe04094fd90be1f1aa7dc369255553e610492aca9ef1c041874d8b9b1636142758d92a9e713f4a7954f589ce13b46c154f389e2140c6c04d8b89ca13dc6c554f18d1e1b1aa6bc05b036a535aa77c5cb0e5a4a3a8b0c11522c14e7e2e6939ea9db11543168041082117662ba84eb0bb153ae0b080c9005552c62ba94b0a9d315d42ef54e799662b9466154e589e21b5c9e087a10a92154c2ec93d309814f06486890f11064a3426085470bb1476e36b91750e8e4f02840c5750a0651aa814c6790eb53b9e37e91da9da301043168455081d3b1e768904f205209b47634ed19dce099c1398ed09dcf3b9c1349080a9c7237c45854e18b9617348e754df802a008c07b54dd802603e2a6dca7b01ba3392a6cceb51f8609a47d854d7807a02ba818d059055e3d6279fc16306253caea6b90311e7e0ac47955031856640c2a6bcf5d20ba0abc85954d584d608aaa69c2b32201534609c815109b1533e007801b02f153360f780c90231532e0dc80a8a99318d412251638ade458aa63c7e5116d531606e8132a0630ad481854c38fd2530690a81d4a97f1a6c152509da87a4a227a3c28704813cee79d909d05620abc7a3509da0860acc7934f3ba13a40b415a8f3aa97b00840be54bba2424e4aa5bc04302f9077e2df80e103b907560ea857f03bd06762b48199033a52dc26c54b9822e52de08a802aa96b011c06080f8a96717dc3715437a86e176aa58c5b30bb14f1e9e387fea95f161426054ad921a220c8ba54ab8b86529ea53928ea9534a3c0b194a7809605daa52c5930b2a0e7aa17c3cb285e4c4289bd137294a080446c85a708521362a52c569033a1364a23c47500554b8626e84db0ad2169c100516ba9324b84450d49903fe07f40ce916a812f025c045802a88cf030408e441f8a02511a02ac58108ca119c44b88a100aa107aa51c6692943228c409549f8b4a12c2a4ec1cd03f9)))) (q (q (ReplayFast.packedGroup 6 0x21e448193faa7db138c9f656438ab616aab20c3ff23da023422d563f8ec657343be563b8b8a58eab1ec1052b2958ee28885e6ac7314843675637880e54e2b1ac5b30bb558ce2de877f2c631614243562f91be23fa9e7c10508ca4f3c0ed562d82c60e8a9a9c4e526a555fe1e5957eac571d4499a56298b7a5202b13c55703d12b8e58b962315c5589634f8478a2ab13a48aa562385f249a2b0cd61911b958861488374ac3f237437d448fa5fe123ab0ed611091d586e210851508b547b61f791ecac33492c3bd5617853e45c2b0acf9f0bca3dfab09c6ad091958461f987092a71583e28c86ceac1b1194ad2560b90a6014c40a408b811600aaaa8c3a12aa20e7ab04c3bf196d581e39b86c10f39581628b9148811723ec12a808b022210a40355603808a576a421c84324f158066d68260abd717d4af5553f8c1a18241f8953ea133180c1f7860907e24262affc0c12bf157f60cb8354abf70b0436655f980b204629ebc04d27ad0dde02482468437086410d8376abef0124aef4f3f9e7e0cbaafac163062157ce2fe860b0d9557c612d825d00ce36b2a42c0d1055546de2fc94848923088c18191b68917122c2bd8490ab27564c47f534988a24d22af7c4cb0b5557b631986930d8d57ae2ff86c6abd3041426155e780b202a26dbc639059236daaf2d0f320a209dc77455e385961b32af0c5f90c0e1b1a9e0d3c10f4d577e31a8248a7d704349f555dd853a0e7aaedc639048d4b4e1e48cc69003200496955d98852137aaebc5d1084245f2aeacd1b00ee2a0aae9c63328ed57462108e92ab9f0a0402e80aca553136c26f84210a5549669549258a5e3061497855cda5ea0f7aae5c00f00220462ae4c5152499571e7f885e521e956e6adc8fe6ab8b071c1dd92a0a7f74fec3bf55bbab763fb2ae1d5bd1ff14fee2be93faab831d44213917eab7f1aa43bd55bd8bca4402addc5e521dd56e62f290d8ab6f43dc8598371218d56d61f785310ad956ce35686f681d303a4077802aab63065403555af8446087c1a955ad8aba14cc1888352ab57117c22d95a98c5a473a553c50109fa139c55355a7921220fc1b955a58a5a16dc438495792c62594015408792ae25540154085810a000404355a38dae1e9c967948eab43065c9f1497792ea25dc01549899312262c015559f8a2e4e02acec5150bcd566e28c85e6a8cf16dca3354f58b6a50daa43c5bd290d50ee0c4943aa8db15c4a36523f8ae248fa446c571111923be38a88eea4ef1a5493b4d8ba9e6362aa6ac4f129e9532e01e94ca9dcf0c6477351638b5e458a3dcc61b29a911ae1f5846a87d30fa43dc5231837e48c272fc6371cbd56663af9260a2c311d48b04f47807e3d1aacbc0cb054546a61e691a8a75b15cc9d6422d842a08b2a91c32d28fd52be36b94af0f4921061b98841107e48944849522ab2b20140f3544789ba136c2149446ab27237c37d559189d6105c26048f588ca23d2ac7c1cd0ba61dbc2e685aaab1307340fc52d78406064c0dd926f25ad561e2d7856f281156163b494e4ab0726dc1dc89a6aac715dc2b98a2aaac34374886831d20b9555e050867ea4871c5492155398b864a3a97bc3f10c120fbc30185192a713c2e78592f704e209dc81555538a3a4f72a9fc7750b5554e637084d6a1331b8426f5075850e0912785cf0b213209a483a552d87da0fbc22e5275a4ea06ea818d031215d548e0e39515879248baa64c55703c90e461c885aaa7bb0fb41f780a308b54ee6144930ea6c70a246dd52b18a620fbc3a681970ad949de16086caa193432486f831720bd49a61d28233065d3a4e0868e8788ea136273ec5b9277214f273ac50126c5397e2a1841091c319cc9ee47838ae623823bdc77b0afa1e0a72bc6ab0ded38de95b926915c908362e785d3041938562be85892561380640389110f49370620884b08827011c31984129b5716742cd8dab1b820edc1cf95229b83542c6e08e010dae048c66b4e01824617446684def93a2274c3084dc19b56545473f4db184c60a3a6d5ce011b56048c70a8dee9b5738046e08db105c255540a9814d024631cc70082210b3a166c1ce82ff06420c946d58695054e009471b828f0c5219cc3084e3785c2158c141875a9c2f0c841ce4e018ba60f54ab195531bda558c2e983d71b62048c639822123560cbcaaa814d1b561a54153802505c218c412b86110e521b226d5ce751b7d048e6d581231bd93776111822107410d063a383408247048c0a695549bb31a843084dabab1236aa429c21710a5375ea5086669b57174c1ea8daa9ba7158c6e7c78d0eb5372e02294c89b5736ac6e0d5231cbd36ce2b794369b57048c18a92771b82068c193832b02e654e47288e0f2ac236cc6e581251bde051c09b8dab1bb200c472b4dcb8c26189c31286211d0e3a4c02384129b8349dc2e785d3041e54e46f74dbb8c5e36de02282449b67383c1398dc11b5536066c08dbb0562372a6c0c2af056a38da5f3cdb71c020acc70b4123ab0e36042e885d30246047c6d94123ab0e17442e9811f1b9e048c6c08e7d1b62374c5f34dcfab0e36046eb4be7aa7e373a091cd8117ce37746e68def0ac6173c2b285d32a720f5c17c83530246555ca8a4ddd8ba2174c08f8ddd17ce3604ac28dd89bbb55545f38d810b9e050c6ec953f2a2a558ca964be79b0237745f38dd79bae) (ReplayFast.packedGroup 6 0x1bb425f850caee7054407e57719fe20dc47e646598d0e0a62130c6510cb20984033856caacb55941175367a6ce0f5abb7c019002202b2bb6c019002202a2bb5c6fd05e95d46019975101015da605d91a102121f6441357678c3608babb2c267045d001e1288007052d4b2e1b092caaec70f0c94141ad86c206b2966c57925995d861e591daaebf064c0dd92d702824dbabaec601062145d635485c10ebe45d447c887eab371464acd575b832a080c08781f8a6ff028c2e483ff0a3a05c422d816b23da03ac9bf55a389ce568a8f8c2b123e15d6623984deaeaf006c010811caeab05840e94bc38b5e16c42da8bc2aea759d42ee57519cf208b2ba7c5b52a2e485445685dcab6357c4ad8574d840e4602a63d4c7025d5d2e8e487ef2a6e17c417a54fda9fa0fe2ba4c1bb00b200f4a7557478a6a14bc0be4377865a0ddaba2c051005e049c04057438c2a190c21c86f10cd15d0630c885307f2215c40b573f89e6544ab9ec05901565cee008811c8883152c2aa84409c2f0c9c70b50e18af215540d28440a1971a741545061a196418418b90e09beb37cc6fa85aaae7322ac41e92b506e521463af83c3037e20141ef855710a15cde43e9267271d5cd61e1875f0f4a44fc91657338b724a0ab98d21526315cbe3f89318ae5b135c26d84290231504e6d69412ae571d1c19f57298d3a0a92b93c5b109fe1772b92c16102ed5c8e29785330e7d5c86102819326ce5c62b8fc67d014e57229c7c4c7098a154c9c7571da56e22dc968971b877a0f7aacdc1132b36081c2c8859509b215a40fc47a983d2079c2aa85570b0e162426492cf0f515c660c9820503fd5c5e0178615090a5c5621b83f8ae270494b618d630a0e35f29d7c3c118fb4b6cacc4c79877e063c63bc1bf100931d663b87ab18fe31f436686a9275e404c27c84e718ea31e499782e0a5f74bec0e492d6a75f31f463b86a905ca14649d78c78ae234be4a2f570f8e2a490c91cc54924715c361e1836707b95c2e02e828104bd5c262da85daae030f0cb8049e393c65c1e0cb874d2b5d0f661ac83d895b7071c3b48adb0bbd5c0693391892e015c1636b8d4aaa2716cc2ee457ba66222ac2bd49078e62241a9a1d3432a25566e103959aa7c31d3c9f055ed892e57b2a33c57128cd521634f9484a70b172c9c256fd89ea1be2a5dc52f29754bce0c492f2a46715cc9194dd39ba65602b33d667096557a623786a0aa2b071c93391890ed254529d0c3c30dae5bda2bdc10509e65bf42ef857f0af6151c0f393a12bd1593eb2788b691674e34459570385060b9ab80c1e703d216248a656ff86ca0f8ab7ec4f30bba4cc445556fb8ce25be62118458a6b74d6c772544da89a2122b7bd18924ce1e943d38589299151ce31c873ea53b0f0c423884f253a499c946947322995bd63af835925355bce1bc8354ade318c439f56ef86060d42b76c7710ee623848b796eb8e961d6ab74c3f107da12e2248c30509215b9e3af877eadcb14d4299830eadc7156c26c45f38be61c62b70c7a70aa652bab6fc70911955b760369360adb7109c26c41af8fce06bab58d1650dc1576623695d8a12b5ac484a8d64ad63140cb5856d780ea5b5a70ac577030a0f2c3a394371c2a15fc8a056d9a7ee243ab6bc363035d5b5600f802507de046426c533190fa462408281e903ce155499855d18a2e5742b69c47101a55b46b4087290c221ce4b4054358a6250d2b67c5090bbd5b3654684f31abd5b0eb618a8d0a123592b65c4b9096a11b429456c98a0a13ac54856c787aa0d52b62c1972a955b0e282850315295b062d991a6ad7f11b426d56bd8d8a1e72b5dc4b5096e150c9e1564388da590c26f56b98ec65ade355877ea5cb174497253cb820a4f2ab5ac56700d55ace42b88c4ad3f11b428793fca58b18448b792c4a12b140cb4f4f039e0641b41349094a81316d4a0454078b6a501ca8b56b189e2357a960c55f032a4b02b57c4270ad95ab632e86f2ad571b5c5d656a9802a009c0bb531d874e4c72b53c0e1199d5a9623e95a4ad4711b4a4d56a18a0613f46ae569f89d635d2b4ec633239d5a6e1588fccad3300c4310822ead2f495cb3dd67b07b95a562bd84c09cbf012c72f569384aa01aab48c2eb06a55a2e281968aad1f140c2ef568d863e552ab45c8ab29d15a26422881cad0f065c1e953cd882e53a4455887d27995a16a02884ead07173407986c52ca15a0617d967fa26a1e72b3ed12716f10d5e111821f06ad47f62e5852f0ede1e441c191fd251d59ee424921515c159e6a7186f88e4f1c9c9f05677844608841cc52e98e764ba2b3ac8ad242a5172b39d49b23c959c695d8d26ab5756ac96c566f882e138c21e566d8c6618c4947566b808605e2b34d285262d599e31986c8accb170435781df25be1dfab31c5ff0d91361e6c3850309d6365a6c3cd8d09e2361aad5c5692b55598630586c8acbf16e4921565d8a3a0ffc259522180ca4882b2dc059005559661ef899b03b5595e0c2818f161d233e06e83f5119d2aae018822e954b2aac54e83f5154959560ab82e6a7d34fa425947b98f72482499e56538a3e1b3a2f9c5f311cd21060e38840aca311b428984b6ac9f4b441ef564d853a0e82b25d30d07c5592606d81daac8f23e4424564580c60462b08c4872c221de2402c80503c94fee35485c101ba14040ed87f70ff6)) (q (ReplayFast.packedGroup 6 0xac415a8f1705ee3aac01d82ad02921a8c07b80fd28023dc423886211fa65f0cbb78265051a0a04c048fb90de2190c2a0c05723610bde15882b51e2e18843518225055a01b401882f73032605c13994ff00865a647e99777086a21747e5881101fa03dc117802108e20c740be84b10a823f6ab4cc04302a203f407b847b094a00840be81770a6e0ff40dd928f10ba065c40894f7045e0c5c7e454ff844a605c13986a305ee606401882b1056a3c5c31082ad062a5a64408885d2eee3f4c0a882e4a5870a0c9614fcb824a04e40a88f711fa60144a7f977685ef0ab4351969b05620ad478b981f3036011c018806d0c4208947e5822f1012203c46b981705ee3f6c195982085ef1fbc0d19823063e3f2437e981d0a6e05e4010815d02c2057c07b976b05ee5eac198833306de0f3c7e75823834605ec0bb853702c63f24c0ec6fd0e35606e15882b51e2e011c018806d0c421a8c156981d1f9608bc40887c5303601f27e5c3153042603c18e8fcab043011c2a1817d02f606440dd581f84e63f2ac0ec125008e03f4a0084a11ee204ac7e9581b80a23dc42f6c0c10bd96066c058facb02f3e9c1588fcab02b0ab4a91581390be1f1c041581190ae228c1fc86ad0cd15ff6bfe8f1ab01f3f6c158901eb01b378c1588df6b017402c1588fd0b0133f541589016ad375a6c7fc5075807e41d2c03cfcd055e3ea2c02c6070e7d3f1615691d5064e184c31a8fc4afff543c3354fc5855a36bc01780490482099413d98030566405c80597ff1f8a190c029866b118a232442b87c507f2037c04058039fae3f547e88fb92e2e10dc3218754b0030ab436657ffa02e10dc80557fd9ff20acc7e656b3ad6619b28f8c2ad01f9463621780aa86530ca4a3e4299853218848c691f0aff705bc015541b832605bcbe081bb0a4a023c0b4941aaff30d9c95555498b6a5522bfbc20724b545061e196f68aa315442a79140a71f201c48888031106041436b938ea49324243ff8769229a4922b9cc1c52e715126031811c80e701cca2452ffa5fe519a8a1c2130422064c9c543bf877e0d848a157f58b760eec94157f3a6da15b2bf8c3c32fdf545494a57ed838e2012263c41709de131a2acc33906761562bf5c7690f494a069409430afd306fc40283df0aae211c4249267242a5f9e57087a2ac3b1dac17d54818b825202a63c5b501b6531a9f6c3c326354bfe445887d27d91dee97f877e8b0b1fdc3fd887912061dfc3bd85852c390e5e1ca8396afcb16ec29e535f911e16249af57e386ce5f8c0ea921510920f8abf1c12d261b0f8c98681a8afc300ec055801901f15f7e2dd81d6afbb19f422f57dba60a0752a27c5bb0a5a07148f48769289d5f662e585aaafaf4b7c45c57d58fe2485493388ad0f4615242ed57d3839a064c10181faafa3064c1019588af9f1734b2149058fe21d0448257cda8de19faa63d4c70bb95f2e0818201076e0f7a9e7c1bf01ba13a49e7565d87a23fc23f1c7e3109d5906be585a70b2a1474b2e937f02c25c94075964125dd5f2e2d385950a3a100c07884b2a7cf173436293e6a96b1284a5a57c9899e1b92965c19325950dde31c8376af8f15b422781baae2b1864b8a40078c8e1a2c00345efa39245a48c585ef1169409ebe3902704e23c0abe3c22504ee3c0a8d8d1b104a13a760198e9caf8b18a436357c38b920ffc258436d86320db2be0c0a70375323664685daaf7f149c94c8528af7b0c5c86957bb803a008c08e51a588e20472073c6870172039c8d28296af7314cc18857b7890e1bac21d57b58e2a210ab31c0cd0239467e8cf80e6abdf065478452c18bea598a63dc44d00be10b2555c62515550f1665e8bef078a32b25f2c191258107de0fb95ee95af31ec63a8be515ae08241724be598f631cc3d58c7f16c61704bda976317c95ed663a820705c949961e6926498eb31d495682e498eb31d417257b384125682bd8c74d0ad95ebe24f804b28395eb6bd6912921fe1bac88057ada2064424378910aaf57053409c81f8af53064c0dd92d7027e4dbabd3c1cb03f15e9607e85cd22414306139826d204940ee8608319063a40ea860d049063643026d7c2891b5d577601591e52bb947ae1ac91eaaa6f16ec0ec483b8b9a1b149f2480d8c2245bc39282ff27e5047e0fa811e86db0db441d976a8eab5acc335400b8eaa208c14c8003001620323aad19710621d52904c0312a6e482476157a3858e3d1a88bc621056a5402835d11720de187c83551178c4e188488b57a183260814ac454238b820374b7389010ff221eca1181daaf3f1b5c27a875f1cea236cbcec87d24ce4d04bcdc5530f415e663a68350af2f065c1a856b78b825adabcac4fd0bb95e4e99c803d02f95e46141956cab4f48dca4342ed8ed20f1c17695a715c944f63b1913caf1f5a141ef54058a925012bc6c75f2f015e2e9bb8610af131444b5f52cb840a4b2cb8c52638e9a498abc3c74707825a5abc2c7692f015e0e034825ea5975d240fd529d8b6615dcb4292ca90871d8c1768842a5035cdc455434f908e4a7494092670a920d3abc0c36125355dfe8df8ae495b72b6ca8a88aaaefb0f0cb7b9294aef703b407a802aa84b0f9ca1251e3a3c622d2ab9c05d08ae55ca6ecc5310a66167c2d08dd8aef318b4208553b8d0e54eabbbc47f086a0fe2205c45108151b2e15686caaeeb) (q (ReplayFast.packedGroup 6 0x68c03f43b3808600cc30f812502a23ebc21a977710b6217c46b87c700fe068c8e581788433010c2f68f6d00a200346f080330c3e0fcc3438dbb034605f429b821910aa217c8b487c70766172c947878b297604940a8807f086a3eba1d9cf6d01763aac1d942198066187cbbb8f4707f90036019861f07ce0864010815d01ee04e40a88f6d1f5e02ec028800d2eed36ee021803307ce08640bd926b02ee14dc23d802102ba0ff407b885f02723db405d940299fb0944019806d01f6089c30f82f705660ab46dd8f1f1fd60114194901b23aa0c9c2fc82d304ca09ec7e18e951fc20c6419a8cfd02f649ac0bb853708f605741fe974b10a933f67e18feb1fc20cd480d831900da0fcc93a933919fa10d480881511b6d3a560b18f2f2bea05dc1bc93d52bf936ee113879b855a18bc8ea4719855a4d8a128c0fb044e0bdc15982ad04a2115c74a93631d69115e19397a284a3030c75380c301f63ec415682f705663c4c146871881f7089c30f83f307ce0bdc159868701860ab407d842f086e10cc10c8dbb1bbe37847898ea71f5e115c02180fd01ee50042528021016a5dbc7b682651d52015c3218251102e46b444f829b06de3a84195879b07653a867db928f0dfa05f418f8fa49b770c9ca9180492f463a5475984571b6f03f407b84a500421996947817c88af05240a88eb281f7115c11382f701f60acc1568665064e0904bd18243001e3a542fa825f101e3c52332c32705a50b8e15682de81f7115c17b82b301860ab47898db71f4236ec32e80fb04be195c17140fb87e6003c00c805d01f605447d7846108fe336a171cea11f6a199423f8faf02a20b8a332c61f0cca0fe2750c0331d4e052407e46658c821bac42e86649b7711ec17b80c3055a115c1598f131b763db4750812502923a9c01980512e2a217c3e3808104f23e9a755c36f05353a86156845705bd36ee09c82de9b6f030c6db8ea7101f09c44074db79b6e030c17b82b31e2605247d382b31e2600ec32182ad04de3a848c594011ed936de32180c305ee0acc789861f055a00b40198ea7029250047b6981704de36da22bc61f05ee0acc06182ad04ca115c01680331d52190c6dd8f131d4e0524a008db71ed937961958fb69b773aa432182650c3e0acc1438dbb1b6f5ffc8c544579bca190c2f8822705ee0acc06182ad1d563aa46db827b1f7a3c5402283291f8e115c18a8319284e3eec2fc81631e5e4ce40bb4db781860bdc15982271bca36dc3218ea900a202ec2f882650c3e08641568f13302e3c5c1fc97771e8f11ecbb98fae9e2f0f9c42a885f0f5e1f1c0ae80830346010c0bb83150656115c7db4db78c82190c132861f1d5236dc7898f6d1f423ed409c806308ce133c7d786f12d665dda6dbc643055a09ec78a8db71edd379678b8de504ca187c17b82b3055a3d1c13d8f151ede19ac02280c10272231407d88571f953d1e0618f1705ee0acc1568f131eda04e41724f1784ca3a8430f82f70566030c156918b1e2e231446488570f8a0fe423d8ea900a202040928f4704f603f47894f4781fa3c5278bc2650c3e19aa754ceab1d5209ec7534eab85020a1c7d04ea18c3e205cc08881c9bcb099440782f70566030c1568dbb050e3c4c7b68dc380760524a004dbb855a3a9c74a8ea11b6f01142f6422781863ea41138265050e0a2413d8eaf1fee3efc407c643086e00cc30f974110a61ab4a8842278d46030c7d482272ff919964648664844f36dc7fe82ad008a36ec7fb8241062a0c847f38fdf101e10bc21b82271d5d203e37e82ad08ae3abc38cc14905d1115e30f803304f2115c1fc86af0d5a1c648eb866c88af216c42e88d711921c64355866c85ef030c7d182ad05ee115a1fdc3270092090217bcfcd04ca203c7e8861f05ee10bc0618fa30d460ab41938daf2f4609ec7ea8eab1f72190cc01866b1e2e231402283fa901f030c7d182ad101d0bde0618fa3055a0bdc7e8880f8c7647547e642f781863e8c40782891faa09ec7dc864305ee18541328fcd1d5610dc1f982ad064e01247e2866b1e2e23141fdc85707f5203e0618fa3055a115e0248241064e3f32227c0530c8609c412943fb806610dc1fd97150a6e11ec0be836d8042310a17bc0c31f460ab401f86a31e8e0a1c11383272ff9089e0a491b081870ac415a8f1705ee3aac0a4803b1bca1a8cc06969b044a0ab4c0b8f71062a030c0028039044e602c195831f01fa03dcc078fc90942006401086fd1fa6113cc0486f108ae10bc94c866d02f2230c0d181b5014e47243f7836d22a60cc4b008fb888af0064bb780ab0502068c7dc833506d9113e14684552edd030e7b88315044a605c15882b51e2e0bdc75581490076379431086a3301a5a6c156831f01fa03dc23880c3101e3f54146976f2eda115422b844f1fb606d42b684b110ba164c2e688112eca3ee46e1834b07460ec2407c6a32d363dc4158832b301e0c7c7e486fd056a3c5c17b8eab00760ab40a480f7062a0894c0b862104ea08bc404880f102647243f788d71146454caae8fb90d560a04336842f2edd503600c80f6a3635dbc07b4fdb85620bdc7558621044a1a8c217845508ae60647e9847f07f13f2e23d83f88f371e2c3cd940c9ee30ac415a8f1705ee3aac0a4803b1bca1a8cc06969b055a03f407b802102fa17248908f7109424a3c3c583b49ee3) (ReplayFast.packedGroup 6 0x27ac3b483bd248a449a4abc3ed29de005c0148025003e46c44ab85b515ca243c946913b0bb946c61dc964f224d462e1f68a2d29de28da1f2c3e5137915461de92490aa221c289dc4f11459244e3b486d70f490f960d183e5077602cc403891112265fd498d88e922b21da43d2901b0dae28b2489c3e50166201c48883bb0ed21e9436b896887cb2544489913b07ca1da48d8971d22b30fb48ac43e587ca1da48f487f10b7614b40e2889908d2485442487f5111e499c41e8573077a1e9410d87a307ba1b6c3a19140922744ec1f683e5002e00a4012801f122625244c481c50ed20ef4a7789830ae616ec3c191e9289e1fc43fa921508d220f4933888f10920dcc3d283dd0dfa1b6c8a0c3671e3d44ee0d1918b22762524b988983115a406c95b8984a2771d8c2e991b12276067c804513b802e00a4012801f22761704bc69140a363068c80d8fd32f0227aa8c5c017034600a429b8178a2cf1d041de87a2930325cc4c089850246171417b5159946a53bc515496b87da005c0148025003e255ca77896aa2a70dac1f15141802e00a4012801f13de4274043513b92ce4a74043501b87da005c014953920231cd40bb4fe18e9a3f82803c76f200d403e2b9965ea0131d34ada50078ba60734a1a4fe18b9e56d27edd69b1f513f5657387f09fa71d342e9819f2b693f467948f3d05623d427e5c5cb251d086634182189f9346ec94948bd85760b92342c31d1555197e0fa95f888d70aec83a4419882e106443040bf9212492c2dc96b9121a237c41f87690a5a071489e9347043621c4a43877f06ea1bf438883eb0d0a02fc14b8823104e22f423586db0cbe5bf2534c17d001e5cea261c41707ea1194b378a690985122643c84889f8f58d42a4936a918332449874217842e191c4604fc5937213ac4de4fc3a4aa1e9a7e0c5cd25c93eee0c993e29f73499c90a8ae124c13ebe36b979c9f5b13c436b92809f47062403b857906c2322a7bcc6d713313dc61e08eb324a53db608191328e531ca4b0e4f47aa2a1fc49444f1fafca17ce29d86230be53c763b48de49187230cb934f1781ba5c9c8ac81d49e2b450492f4ecd80964d22755c4f51d553ace933887d0dae13d4b704eb18dae0edc6f24eab87861ea2754c4e70d521d7cb7386d71d4f5e7447b489b9136521a750c19307a207ea3d4c6d7271e04143d44e958d521404a114de5a5b61e926ddc367262d36de2bc92bc99fb175456b4c89a39a504a46bc361246907960df945d22ce0792461d1590ff9215689d83a290630a14ab7482f9f8609d47d047bba7720cba3dac03d27491c768f486b1a50a4c0a336c0332e2918568608ecc8a8301ec64443b383125b5a194c5c125050bde012802903a650d2113c07b247d041e03a92b281f716ec94140c38b7e4f3a006c0572316041c3ec881a800b0ab406182271f52001400683b4810b12849a4400d800a030c17b82b3044e3c4c0068fad302e3ea415680471bc2377c34385ed01f60eb4092814902a21dbc7538faf076602143cb81cf808e483a042cf6d06de014405d8383039e0df47d28fab06660a6c41188190f8609347d08541010a068c0bb400581860bdc15982271e2600347d68047302e3ea434382ad05d23ebc1948125029204e47538f6d0f6a0dbc1d88777076600147d886150de210e43cb871d01fe11ec35888d1118e19b238ecde11bbe1c72002c2e91f5e04940a48ea702723db402387b506de0ec41d98de11bbe18b4a70800501fe1c763c49120800b011c31694e102923a9c09c8f6d00a20dbc05d81251bc2377c23d849901d600143ed8109020e12f425f81e11f6a192c38e40058eee0dbc05d80511bc2377c34388311f6a192c00287d50212041c25e81e10e3b5d548b940058eee1eec1b780bb062a37846ef882f10aa1e243c885ab1f6e1c74002831f1f4a0dc4bb58fab06620f4238ecfb700a20c5418f975502c23e940f086fd020e1c743eb85370f86216eab5817890ab18746f24831908a235437684bf0dba17a435847b581760144343832b1f6e1ed41d988310f7e45a414d4831906202042a08fa1063e3b9c7d24831862a001418f958b1f492096378843904f219b23dac0bb0d0e1ed4412829a8f170a0c1704541885e10e47d8862d25850ece13282e08653030c17b82b3044e3c4c0068fad008e605c7d48de11bbe1a1c15680fd01ee12ac05a91210f160c541b7838506fe3e947d5829b104620c4aa086fd1bc90b4e321826f0a81089e00682f705660ab41d988551e3a089c8038151008a0ca41938db6844f0ab41598f1d26c640240228329201e187437883270bda0b4cbd18f7904f63ac47e08439044d21561d982ad0c7647521d9c00d0d460ab4bfe8ff31fce18ec8cc9075284e0994144827b1d5e3fdc7df864300a60ba47fa974311864724129833506423f7a174c151094203f2128d1c910a5089e32182710cd2543c8c542198dda191c25f81090dba21143ed40fb808e03f41d683b501ee12ac3b79120818f054403fc2ad05c9003607d80c319fa3ec4c0b82f705663c4c1288227055a086418f832b1f6e0c5415682b31e26010c2f68f6d00a200346f08ddf1f4a1bf41d980fd01ee031c03f84a522420ba413282831f420cd41268817105e3b9c1b7878b8f120ec203fc0510066187c1f986a31f5e12c421a812b2eee172442f81790f8e))))) (q (q (q (ReplayFast.packedGroup 6 0x180c2fd9131100e2444acc87ab1bdd15ee27a938e85ef15ec17b89c69243037c7b442f792fe0bda48ac96b07c516361b0964b03590bde4b9858d0f563f4c17b891513fa4ebc4f04915922a1eac7e989bd0c12180c49689210dbe24a44f88923128d24a600b801f2f3e24a498f80ab0dae13d41f6900d1d7224fc49c893d078210dc7598998927f01dc49189e6925324fc4f4892386c23dc2490c7ab146e32e4bc68944922b1eac7e982f712462484494892d2f1a24524b9c58d12e60bdc4fc897f125a25de00b802912ed25fe00b8029040a25de80d817892e715ec509458d936e15ec17b89bd0b1a210c3d589cf13a6250e2de8ea8908715ec4e3458d87e214c42c68207040627ec512894312ba210cac79563145628d43af92432f1a276c93289ee8b1b271c3d592ad1fa6289c4f4858d07822444968978d127e31b44b9496ba8b2212a2bdc57b12d626ec4de84e50b6211944bb897f0e8e4f0436b89ce92ff3f4c4d349779fa6269c1e089b692db040cb9b496b8af626ec4e789bd12e213942d885dd11564e844db49578eee25262ea87ac925b064c012801f12d51636acc89e88af7163448f858d0baa25244968211137a24b44ab801f0b1a009408d86031b9a4ac41318f6f12e2269c2798f73066e15ea4abc10512e124b64968957137925ae08e958892af0fc4298958f13a613cc2ea88430bba22ac93385d3032656d43a08fd30ebe1e8436b8cb924c2286a4a4c017005225224a0c6d70e8e1e822c6c58d125b0bdc4d747f3876e50522c6c9510fe624b44a092b10b1a554c1f683f112ae12cc06a8fc52e9d255e2ea884309c25d4a4a0c9bd0baa210c49689512cea44ea496c5d52362210c3f989bd002e00a44968941129325740bc4941aaa64ce4ad0897f00da25b42ba84eb0bb222bc4348987125f198c498492da3621fcc2ea89bd07da0fc44be820f125a554c958814f01e625fc2c68123096213ac9058e66925b175442183ed002e0fc4014897d041e554c958897f0b1a048c27594e9097222b4351924b02fa5b9ca77898a8fe717544de80170052009400f8843125e1fcc4a0808707961d1c4a4875f28d615d449649498baa210c6d9896a8fe724bc4de89490baa210c1f687f3197227c436b94ef13ca3c544f547f3837e0f2ca7a938d1c2a44942ba88ab12ae554c3f94949925e06fc95d89a6925f46c44de80170052009400f897712fa175442183c1125e554c4bf841709d61764455887d24ce52bc4c3492f929224bc808c189239925761f6801700521724808928e925b25742bb9553125947361b092aaa36317541f885312317563c3d65167802e00a40bc513ba56e255a895d2672b3143963a087a0a12716d40ec50618e1228ca4cac5cb07da005c0148994a077080c0c992d8a00b50f48f44a338b824c643fd890324f128b63b483bd0dae37924cac995251d288e2789431115e21a445688750b5e15d420b846507ea5edc9e64a2185ba0ec24cac73b02ed262603b92b2930b48dcb734969840e594a4b3d5232a710bde17b89b6928313c44b44919a1260cd48724917a0764182477d6d915c9226e053867d2a59210e2a889670b8216ec8ac47f387da2884a778a228aa316cc89d43e5840e4ab2188d01b14210bde1f2831105ee15443d589468aa3154417b83110b9e4ac43d589f08aa31fcc44d884285ef0c443f983e5137a0bdc3bb85cf06de14c401480250aa224fc2e281d32a7d15462de8ea912890bde18887f3108626f417b85cf25620dbc00b8029004a007c0e980870b821d8c3bb85cf038e0dbc298953f0b8a154423289e885ef0c443f98843137a0bdc0c781c7077658f463b896129f2245a17bc763038e119417b95a50ffe44aa17bc7770b9e0dbc304860d0eea23bc2e182f691df16f47548a2c86230f9447789430fe6210c1b7860d0052226c18889ee9137071c1dd818f10091fce47783e5077a226c4a28a3312d2174c95887ab146e32e42e095990fe6242244dc8ef07ca26f448c8943203624b44a081c50a5a16ec4c28915040e4ab43d5893f128e11943b1889a930b0f7c75988469233174c47789bd0c12180c95886df123227bc4c1d2db15c926061018fba92e70814a7c8fbb1329259698c8953a42a21241ef4919840a0dbc2e992b10dae0f44802484391de26143d588ef07ca24bc4a4801f004a005c0148989130a173c95889770772261c421898306de182430681c512325734a438775130124662dc97b490870fb4a9c894902e61c240e285c1108625ca477c9bd12a6259447783ed1232262ca778983224e22ac933898715b70ef44894919877626f44a9896511de2b6ca1484f10b5e462a188d2b10e9a048c18896c491df1d8c2d988ef0776071c56e48ef8ec60fb400b8029004a007c48c88ab077a4944933870915ca25dc958858d02464a3c4b988ef130524662d985d90bba5cfc4bf84e127ba2462557c3bb2fd9255e4ab85dc92cb0f9449b495789e225124a9c3e512ae24dc3b185d3032656d44a989651155254e2e981932b6a1d8c89389530fe22596933916692a7174c95889530b664a224a9c0170052009400f8965010e05ccb7a895292af174c1f28957128e4ac44f88ae5121e4a34557913b8b6a16bc4b54aaf937a176451185dd09c213cc27893dd155d255e1f28937137a174c0c995b50e824ac41f694ef12ae) (ReplayFast.packedGroup 6 0x99c297800100a65d94bb38da30c4e38cca768e2e9377015c126498d862a0c5cb728e22928b38ac19b8267049e389c715833704ce17c44a28e2305ea002412649458aba157c12583550a6614d418f830e91fb00ec29885350182596a401c52f0a6a1b760dc81788a1b14bc29a966a87370fe41cd850c8bf704ac2fd4219825208622fdc47f0bf516de323952b2d121b7208fc4bf019b54ac40d87d90211007e0a1807f019a07d41eb814304160b9c0cb811f0422570429783d5128a178c00f85d1037245443ef8a9b0eb6360c398916e8a73190401882770872528c76141e9863a5ef2066c1f5128a03343ef875a819b07d40a182110f5607d40a1811f128a082c10885e51b0a0edc06695cb27de1c2408182e505ce2634060853916f22dfc2db81e913762dca0f4c75f1116223c8c4926711fa4dac3bc85570d5207a45a845398b7e14e466688031376334a401c88b2312079c5f7453996ce14e4ae688b88a7333e429c81e714be30d406e85011ec914e62df847b0ffe200c33787e122662a7455285710a712d9e53b8cf324623a5461e40cd83ea050cae5811f128a082c10885e51b0a1c242f18b6705ca0b9c4c680c1019a4fa46678ce724622fca5b3c11f03ea050cae582110bc617944a2820b1b0a2d9c0a18def05cd2d9e2f68b6708da4fa26f7c14303ea25144c681f50286047c4a2820b042217946c285e32b96030406693e916e926364c695cb2bf25914147823302f936164dc82e69b0715b42d5806529992a6e2e8859f24452a662428e8293a718c4b9149cf8bea17dc37049c789063a124dfc5050a12361200fc01f004a04624ddc57125a926e6053924c936f26dc28084fd153526de54c85091b05134e2e8855b09a616aa4d7c59f09ad262e065811892a30f848df87a4928b3a944a2895106f2262a4d3cd6509f62a524c6c01b004204624c5c14303ea082c1eb81970fbe0d4a4aec6e11d3e48324a2c951028607d4173828905ca572c08f895d0182032c06480cd05b618a448f89450b425544ba3495d828607d410581b312a20844752895d1316157496383d6931707d40a1811900ca047c2e887df0ad925c673c808292bb0464032801b2b9605f43ef917e92a307d41ea4945842217444a286bd0a2217144c584d72e5a109c01192c507a9251610885d10bc616ac8de876f07a924de3239208923f1a3c8ee489b885e5072443c4851289182634586088fbf1d341eb4609aa8e46bc14b439187260e42301c12d0101086602b82188bf736cc21a8859110e5dd210cc0b7043117863d687590f3916ce0b181788aa30b3c17240178aa21f7c90a8017144a273c08d83ef07e2182430186e109ae14444dd891f003e009451381190c1a17ec4a885bf1d2a37bc2f09007251226ba2a8c017144a273c08d83ef07e2182430186e109ae14444dd891f144e040c8998950802f273c08d83f10c120fbc30189c7002e26dc3708a2709ae040c089851712e226e4b80968a802f005c4df89510aa2257200bc537002e00a44a881790aa3180c2fd8609139e18344e389b70b6626e44c388ab24ce46242a889af023617441f8853107de4ac44d3913112e21b8426b95990a56563c6f745b3938e26dc08d85d1113626fc89388b725a216cc4db89c7113626fc8938951115e4a9c456866f0ade24dc51a81ad0e120b9c90d89a69137271c48f89b7139e14241f694ef13a6544c45b92d1113625761f694ef13a6247c4e780170c1200942fd895112ba084c4dd86c701f2490244dc11b0ba216ce958889b134e26341af83e28aa3271c48f89cf0a1216cc7b885510bb93dc64db891f07da0fbc012801f116e4b443f28a27020604640988fd300da269cac1845d18da19f44c645b3938e273c4dc8987115a485492585b3137e16bc94489508b67271c1f694ef13a616cca43927913761c247b7c5c9251d3a76060813b099e51221a7c3c3069d38560199740928b00e44a24dcd805e55a26e5c5c12dcd197e065865e89df15e42774dc18ae614ea6d9c61f2eed26f629a89bc87fb189c1fe468584e61a12554c06d1d3928de09d94b4826b04d4aff4a358ae65f924c5c3f113151c9e3b88726944f426408d4a25a5ee046a509c2c926c527f616b8dca81a30344b1249078b92241a02ac3eb00a927ee2e696d093df1734b4049eb8af24e124f4c5cb2d75279e27a93ca93b71744b2149bd8abe56b24ccc5b726e5262eb6a811a930f15d4b47497f8aee4c5a393c74f0e4d25de1e1957e87fb00e41fe44c78f424b3c263497381ba53024b5c1bf2c91256e0b8916a928f1dc49f049458c4e507c116493f927e1f3488b493f806a120c09480e4927b413c1389022927317dcc02492d89ca2aa2494c2210022009406588a092471884a834881885e10b2421d6530b8a4c7c6e047b38ace117a0ebc5bb01b2075a277c4ef110104be06d812e8623172c80342f7a286527208dc2f712e2210c08d85c5124626f4503831109ce286a188c9231086046c2e18a1112b606fc4de85c7143e1d7c2e28a0708ca5694484887f14361b5c9a085532735046e491884305ee26f430480250c06007c50d86df0dae0c4408d8927020a13d4b0a43118b9e0c4495887b329f227945009761140d0c46188853722cd248e42185cf12464ac44bb49239246269a3d4c4f50f51079e0df81e69247210c4a886090c1a)) (q (ReplayFast.packedGroup 6 0xbf48ef525f8ede5ca2929c0390c4e5592358c1bf030a1ac4bef5251a5a62fe211cc751118208e412b81792493066c1a9474f8a5e5f62183c60f0e9e00ac1838706a48b0054013817ca487006c007817ca483483cbaa448b89f20fd42454fd7800a3f5a151c2a32b2e033c0fc523fa68a51fc7e5511782ce074a42ec0b910ba445a07bc769038e0f2499393bc8027008400980f6a46b0614a7d523183b6488ea8a87f0a41f0044a5e520d818a310a701c3191c05482e0dc803d02ed405e31c9426a01700fc120499988ca26627ded017201610cc8094fb18ca255c499c482f9f6220bc7de4fb1a4163fac1338fb0a41709ac1378fa68887198c22151e188a2397a8eec5c50bcd46be01094dc9ffb3f9c7ef831706323ff41bb8fa8937718048f04293852646bc4dd51d78ede47562e696bca39b03548e1c9010ff207528d8c2ff0e0d460e28e86c50969459e36285cd2d95454630e91c2a287569c572513b87724b245a883d8a24b20fc89e4a69aeae29a285ec5010d521dea85cc0a526c141962da964907be531c0de8103269d3f1e1ef8847109e499c9468fc6a06732241a94f6382f616cc19742a5854e50ac15281d10b5524fe15a893e9e830584baa83a702f93cb67b18f4120660acc7964f41856a0ac47a04f639ec6419415790b8a13b3f4415982b5205d42668908c42a0df1afc25c504f8b824d92811d1872a71401e2bc8869254e4eac21e414180b2133c0a08f7886470c8caed4fc58c3e00dc1fc4f79819604727b9c0410bd13dc61e18bf09dcf133c2924e4d8c6a0b2c83a849f1c99336e18a817c9007336c0a1856d027e012c0dd88029c9b0b2c8c891990512117a6f9c61b04ee3b0a6f8c2af1c15336e0a181450ada336c6f94db58bea39326cfc2711dcd336e2b68db5027205142cf858f096604fc22d81431b3e37c421a848119b536d609c81431b691c8639087069ecb173425b4ee7805e582a745c13908cd0c0618087069d0b00147908fd7055e3eca741c5c92659339631782890cfd29ce5398ce50a06336a539c4f709fe29ca73cc5cd096538ee85e8f69055e41ba16ac63505aa47523bdc5870b121dec2464e39838a4fea71ad4a702f50dc67768ed706e23b6a719d5f5122d38c6bb88fde9c5f003c9d1410786d2041a716c0f3096d38aeb8389ec9c4f5de425c4e25acda1b1a711c01127113876bad932a9c2b087431d91912c5618426ffc62d0c564a3a6f7c5b52139378e00980ac9ba336b4b854db9832608140fd4da3a89a0f8a6c2d21503b1360e0318dad04bd2d9eb3386cc96a320f44234aa58a6a5ee254ed3c91ef12a6e3549593290d2a66644835494bf53249b549d38ed20ef44e3c3dd24ae501442748fd91fa2a6474549bd86de460a205c62d08152636229937c928b167c297858f27ae464422884b68a63088429985310d2a18d430846678c86199a47ec481138d217642e8808910f09b4304485da2d238b2401c52f0a6a05e236ec13d2bcd00060008dff0dba00046ff9523000237fc2ae880310b70a243ad4803800237fc024855d048a18bc3ad47998c721d6a36ec2c71c4d180e020969c864b10bc058400180023892189c2692ac9020e21b8e148003389c000807d80860b34297853502f20b942af8149029a06ea000c07d00021574189402d809605e2000c0831b4609cc6dc807d005a000470e852f0ca20a0c7528dd1064a37340d185f1a99e097a192c7c110162aac1958e3a86270cac3ad424b8aba1d6a03ec02d0a5e14d403e8db9006a05f40bd803d0096068c6d18e2f04e6189c11788110f8a37346e8824b1c5e189c0168db9006a09cc117881110ba000470e8e352e2e3a94719424b859e482a016c315063a0c5c7138e3b1c461d64719827500fa36e429a91f9064a38bc0168da280fb010cba3402d805a38d43ac8e33086e0ad4443402d8f32274a000c24b000200b418a8317131a26f471383791c4500b600082670a5e00b440887c500fa189c31086250c3638bc71a8e3b1c66104ca768db91b4600d4029880301020bd62178e5e80fb000403e83351c4614cc198853506260de4713407d80fa36e401688090fde472413382f51b46014c12642f5849e09342f8800900ae0bd46e88e23044623f203ec08300f90c962978535007a0c940be40839bc614bc29a803d0db901f601680831c5e00e440887c510121fbc0008267049614bc2ae855f1b46014c401807d0346389c0bd832b063e38ec1a98e231dce0dbc1e845e98b3e14bc2c78602810720443e280831b72012c40988a304ce14bc2f4885b1b4653b4229937d1c66104424f86430bea17dc71a86670dd61b8471c485b806a0004133852f0a6a014c42d8803824e374400f8de28bd3020c6dc803504ce012c7188db91026228c40887c50b3e14bc2c785e91c66190c335842f0c074fa420645e98a5e53b4bbc8da3085e014c30140839026228c40887c504ce14bc02388031c6217a471994ed2ef2368c217803100a6020c0d1850c9007011c2978085094238cc2068643085e19aa2f4c52f082638d432186f10ccd00b62f4802c800300042f4c6250c3638ec3ac8e328003000440b880b0aba157c1258355131a00b6bb2802d0062368c4018de2800315742af824b06aa2634715833704ce14bc4a287ef1012000499e82531c6617a4bb28039006238bca768da28003) (q (ReplayFast.packedGroup 6 0x1c5491c9246877f0f0457540fb8a6e1eb41df97f7122a03ec0cb94f904125ecc0dd92d925ce01b41db97e9186b30fc61b8be328da30d207dc91501f64bdaab5c1a111f64794b2640fb878603ec57e52f78f5a0efcbfb891517f936ee0df85731b7524563d683bf2fee16ec29b8915032e53e410497b325b24b9c1db92f717f606fc0ec8a5f8fe246249338a5ea5ef065c0dd806d10a22fcc5f8946d17b14b9e0cb874d24c64bda48ac3bf0f5a289448a88512fee2fea29ed2e70a792456428875f2fee2b142b9965f17d255ac5ec836b07c6245442381810aae499c93183b726d555ae3af97f712de16ecab58bf30d523aa4b738bf512024cbc449946717e155ae2ea85c50a3e55ac35582dd15ad55ae2b9874d0b761dfc73e89010e121fe444989470eb607546e088e101aa0fcc23784b282431d1c988818f02410efeab583bf197555be1e197e8877f1eb41df956b2ade4e34423957f87820f7aab7cbfd0f4f0824b90813f27a10efeab58cbb19f21eb43d3956f077e2bf23d3c7470782566cabe87a712164a9c57e95718ae606b2ab7c3c1190e2b42ab5c7ad0b762144ab4d3af19722facab1d59b040e4ab46598ea919613c7e3b38f1eaabb0d64bc34c7f874a31fa643c573190d555e06e97db2265554e38a904ea8db198ca364b5196a20f7a0f3c10303cd233e2b888cea7634ec4425551b8d86546a446c41709c622326ddcdbb250a54da995d21524964caaaa4c5c52a83144499644a5892a12942d5553f960a0d6458654f58c0253d26e8d793267214d40b18dd106a5314e1af835918a554b62838130a7830d54b81875a9927324c1ef49938406260497d93d10bfa181410f821d278220bc9448992aa47168c0fc55138b2a07e2a88c3a905c1543e0ab84b4a1c336dc28390e0a9ff0e9417254fb9aae354497f8d54a9eb181c371471d996e06241b0871d198d24be276892ea9d349940bd54dd958a561c57c54c98ade5c24456921526322bb2643c361190e06b29d9d3b30efd52f68f48beca95f506408b802a991706241b083c11915528e3a395a2a92f22b490a8cc528b307140ed50ed8bca43b2995c5c126554c863519320a89b5e3469e5449afee33baa1ecee90ad950d62cf8e650aa20b3425b542786a20d541408100a84713b46b84d8d89fa13dc6c65413832a06ea892d1251211488e91194609b3713942738d9aa80b14842739014a80733a436b8cf095cf0374a308e390fe22b9c65c5401a54e0eca02ac64500a94fde2d285a707394fbe0709612a7131d1c2c05305a62a32e28c1d6b72c5e395a6c3c1d5260a04ca635c5c12d6e4b7cb24498398d633849c491831b0e260a5a8cb5106e54f86089811a9b0f361c4a44ffd8ba65c1c95892fa9b0f334c6c393e104060dbc2e9970725624bec4c092d7075a328c0b18ffc9b0f361c9f0ca77077a4f762da93dc930731ac4c18cd2a7bb4f3c6784983996a0ee61dc8982a7b7036cb2c518397ee31ac8c18cd2a79f593ca2f53cd8b261694259518387760714aa44d878e9a5c1c07981970b9a1b14b4196e91b0e14748c18f650b3e1664237962b22f24f6a6c3c5b51b0e310662085dca797182c0154a318a2612d2517ca2f14624bea9e0c0a32aad4ee645592670ed20ef43d187412e714eae0e29648a7471b6c3419150a71331ac6f78af698d731ac5bc53418406496a635ccc5268233849c48c6b0baa1eb43a69707032e2fdc00b81cd24b60f341018355271f1dbc17282e70752475c12b839f053e489a7e3c3a923ad31ae6358fc719a5365e6cb867d13713f1e7e38cf298d731ac1d3938f27564e8c17253ab874e4e3c1704fc7a7563f1a635cc6b19a6328c9d2ccb52dea33ca635cc6b274a334a635ccd318d64e8c17053ab878232d2635c3a923ae1d6463593a594ee328c2da8cf12e220d6465a4c6b8b9a1b1407996832dd21b946518c6b274726045fb4c6b98d60d947f390db21ba437c10186eb187931ae5f08c6b132e080cbaf97aca7434fdc42747998c5e1e6213fc27f074e36ac958538f8e5e475a9c4ccd3270b16d49b9c34f26c70f0c1ef5341a6822de211cc76f0b9a0be41d3872f27ca20ec4f7832f0d7e08e29a0ccc515ee4d049b1926519a64adc45b92d119464d961b383e2a6c72bdc66993ed17ed4d3e4569708a68f1c248eb534195ee32d49a08b7894cf03ac5335341a56e22dc968932719a54caeb2485892d6d4c5e1e08361262d4c9e1b083e2a62f15dc96d83e10afa5a12987c3e310964a9c03b81a884ff1d340cb876f05f20e9c3978353065e1d6c328816f0c5e09fc40682450d760a7c3ce85952aa14bdeb779792a4af0f0c3af970d06ce212c92b92a70a924c5a96dd26106c2495264dc3df24ae212c2ab854919354b56883905b056a3d6a969c2771dc13b2e1358ecaa58f0d241a58c8891f31d7c92e88f9121116069da8581276d469636b875f0b7a1aa4232979d10e623dcb0850a78792244a497c57900f624ba068c0d10b5542762e292e49dd301942ad85ab09a6598a626c5c52c7646942d54c4b80f64c325abc2b31dd12b4e6258ad3189a2d5c629836124d94146a4d846d258d27561b2835f13a93f4684e90a71fa20abc82852cf86da52da964c52f21314b1e007801901fd4af60298643292d4a763b783a0a50316442ca80d2a4f310dc6cf527587de0fc426b811aa3bf) (ReplayFast.packedGroup 6 0x47546a948d7a24e22dc96888af254e22b490a856f024a084c2dd8745190e5e3c8f4909322a60edc0de8a2111ae07ea518d1e914fe557454149d18ade16ec1e1978e92a731e4bf78d20906b1dbc3a482ff0e411d162dd87450ade20d46808b06906b449c45b92d12afd1d1658c83b916191a36543900515050dce2e69296843707148f4944f077a1da43c187f10fea485441e9267111e21241ba868d06e503ee397931c81af035c07d8cf882432b6468b40fb8242035c2dd852d0ebe33240e283bd01f64f6c10d40fb81ae03ec53d4689ae62242210dcf1d07be5964b1f884710920374385883d24ce2264925821b26d60fac3448dcb0e8a454206bc12101ae254c66540d782421eb407d875f106a3a5442880d7135633045f6801713a22bb4102963b25963ac466149d18ebe4ebc06b8cab0e9a21445f6819f1d2a33042e285cf0baa15cc60e86491a3e311c3848ad70eb6486c32e8cbf00ee141c43085e50a222a746614861a86a509c2b683b7082a4ec41ef40d79d2a1d7c2dd852d038a0ef478e963f2cb20f7c36986d50dae1c2c38880d7108e20f444c821b07d6218246bc1810ad606ac90c95d4906b048407d834090030a147d8434192ca29ba0ebd5232bdd048646b8cf911ae20d43d6812103ae55bc5fe41d7a4e228c465d412181f61eb441a88d705ce29f44e885cf0b7604845fe81bf07862bcc1d28cbb0e9a065cb8392b105f205bc1a9926904ae0954399927d23ca585a090c26514fa274418a85bb0a5a0cc41e0874723860f5c156823317fa06fc400938d285e223c3f8957d03ae5c7c66e85710a0e0484535841b05d60d04a8e8817101608a47d585e520c52bce9ed8cfc93a305a491e97a1032608141db93d102de01b44e88af1af820b9a4e8c103002e274466e94af0a0e33b40988eb30fb929ae9ce9268922b14449ab48d7906a1eb446b891510a22fea48ad2712065235e41a87ad01f616ec3af8af110a24ebc46b891515e62fa438a8a6b1b460d945ec4af3a75e21443af85bb17fe1c5492395531b4615242b8890906ca1e846048bdb0dae2bca48ad23d24e20edc48a8c9c91af4ebc428875f1d2a16ec46b8beb17e6065c93183b71bca1b4436b8bf52c76007cbc44af3ae3e3032578cc6124e2214452d4a6ba4e2065c3a685372aa6491c424857107be3dc41db945b014e48641a885e522da18dca294a3b8ada36b4bc148d7a47a0edc1ef8849265633f462b82e6906b03ec3d68fc3106a2bf429b817b01f61eb47e188350b764994bb18bfc906b20d457d875f201e329c2dd976324ca2fea41ac83514763a5442888d715d22bcc92395530a9215c44848af127361b4436b969f15e9235e9328ac4906b1d7c3a685bb0ae65d8c807853d0e1220d460e8d1f11ae2fa41e6819f2781235e93282f9041631d49348bd8906b1d7c80785bb2ec629ac9328a5a8c9316ec61a433d8a5a06242b987472ae21f9c44b83c106c220d4b95864911ae0cf437e87e90cde499c2dd955d1e3e49827e1cfc3237e2bf28e1c3c119fa0f7c9ed88470b124ae28dfcfc3190e32ea8a0d2a50eb5321e1e08c869f873f0c819d3af19713f0e3d680fb0b7614dc3af8c61275e2bac2b9900f1a3e307429e8c9d18de311438483a504663d8c01e804b26c232bc03b85071e8f3abc2f28ef09a3f036c8e196b698c34ebc5364c5784660e949259215209e2b840ea87090efe035493486a307160b6a61ac78326be28d260ec36b00ea4c3260cc3bd19952f8e1de8cc694c70ef465545f3a24e22b4337856f0be528c6aae8ca88be717cc4654a2198ae298c62c87a7877a4f3a07dc5bb0a6e03ec51887ad29f2082460c87a7032e5ecc99c8c1d25b201b461a8f471ab63554630946d1aa11e9e10487a707a655645108be298275dfc6364be39fd255bc5f1835f182528861048a211fe1317e9e88095248a30de1e8916a983f355c6308d230dae0d7c1e087471f85307610485cf2b362c4a60cc0fb14621eb44b28c1f041253e461b81972f664ce496c806d1832214460e4c1990a230645ee946d182d30de5f693151955307e51285bb0a6e173c104959b1626259458ac75f13022c5465c8c5f163b0d7c94d4b159302566c0f094f9189e5bd4acc83c1121230dc90a89929627064c3a68ffd2f2640ec29a816320652b4658d8b13159128c651880fb1a3e307c59d8b1d038a0ef458a97ef15a12c563b4959b040e2cbc9568adb162a2caa60fc0fb1462347c60f81c523d20ef43b4944f0f061fc43fa921507d620f4933888f10920dd41b9821b0d1b1a3437e85730b761e8c1ee87452281307e07d8a311a3e16ec8df9763183d46fe6ad959b040e55f46ab92ad0dca53eca028d549a3f347c4b28aec962b58344844b13ab36081c58a92ad1d522c4a68fcd1f12a747a41de89529a3f33242dd976317da3446acd820719864ab47548cc0989f3014acd82071a3e4ab47548d1c946303ec5188cf7224e22b490a91e9199528c62dd8a3119ea15bc6278b1b1a030ef4bc74c4fae3a3322518ca3129922be4518c75f0b7625946639127115a4854337924b212607546e08dcb0b0e03541f986a30d5253946608a31198525961de8964987f4ab4acd9721247a040c1db8cf919ce30fc3a38cba987f568c6764c378ebe30dc3548ea92dce340489588f6986f34446278cff128246fc63649158b76)))) (q (q (ReplayFast.packedGroup 6 0x29eea248d3c94eb28a451592fb24ca51345984a638a5e59b48de44798326080c93785d3039a1dbc0c6975b0b564f2c23c48358ede07341d38ddd106928c627293a0906b174c2e581cd0a5e53bc025872d106a4f94a0e91bb2cda4a9430886710eb52886b8392b1264927469e985dc939b496c0a192ec9397120c0ea49c989b2046a4e1c36106d631624d6d061253126ae89d8d1293531474b7d499f84aa28ea4ced1bb0d91264e23d898319dd1ede1f987b6926b544c2f344c38ae2138c26148418412064c937959b02365fea3dbc46309611e9e9ce832e84b30a7c14e861100561d4412c4767874a0f523b2c35f15851c5e6298c5906ca3412387c3c1196d1b661e08a628dab0f041de8d208d1b080c9e89245012a05f4014823918bd0b7e1d482de8be70ad478d41d78326174ca0c94af03ae00aa29dc58f0b3e12e2264c0170055062e3af8b1c81af035c3d5818a843750f4976418d82265f420c5c18b01ae16ec29b8cf51396005c2b79127115622b443e92150cde0634653955d119614ec944958703b2075465c87090e2e1c3c1f98cc917f6161c0e181c101aa00dc3a6819f24b60f349768947043608e43ad835529b629a432885cd226a50b210dc10319ea27244e68afb04260d9c08992ab19d615540c384c90f6e1b64a2b418da24e22dc968856f01ae16ec0c68bfb28822b7ca1b8afb199209fc65c418d81ae55fc65c91a92e3633220c5c18d0316086c19e91270d1a065c2f983d52772561c5f645f38436062c0c680d7067a1a34b83874d224e22dc96888ad0cde48542b780170eee16ec2f996ff1196075429d95872a6e2b845ec870901aa0fcc2c3921b0eb6251ca728bf10ce62fd49b88bf30b9a0dcc89a96ca8be716ec4cf899d0be62fa2346c56f0b761a34aae958717d51a365f4943719390cf6ab78bf8831b062c10d80d7031a064c2dd8537002e0cf42b79127115a22dc90a866f25a21a34b8382390f4e1b54b7f88cb251214ec0ea8709188e29bc1f980d501ba486c8b38cc08dab5c6c64f468da24e22b490a88ab24ce16ec1e8868d1462142436a955d251232aa36acc9d11de327a346c193040607fc08181131f5a539a19ec5bb0d1908e60c985d304064b5c58981c928d1063610d818b01ae063411c96df0e9a4bb40c983cd06aa3a943ad423981ae086c0c5818d0ade16ecbc79127116e1f941db97d314f62d441d4934711950636652955d1386005c0e68193229e32dcbe982f70e9a0d5453c81032aae4e3c671418b843608e419e884107aa449c45b92d1115a19bc90a88ab231215bc2dd8935032e4ee45f689a9135a232c29d9517037e0f0c56e8f152e0250543118037016e1d9c3b286d5031a062c9a64935a8f60f7a420c33d01ae086c13f88410471246e1e095249083449c45b92d107be2744abb433d867a086c0c98239224e22c446f88b70fca4b44456921501ae1cbc2dd801713261e9c1d59289135629bc2848a2119561d34394875b0cba24d437c86fb19821b4436b86a32266330c08192a90b224f0a3d3c8410a1241943d38c7090835c6c537483b90825f4219ec0d70ede0e9c0e68ddd043608e4397801725f646a489388b70fca0c543bb85bb14f620ec5a893cf0ade449c456866f0a760f9c455926714da246c53a874724c213f419e947096a30edc1e082f714da3db46584a7ba24e22dc96883df13830edc1e082f714da31bc0818509298d254e3a6979690834f8497d423981ae086c11c89c107aa49445fc8cc70ed2254c420874d032e4ad213fd70704fd27163a3942e9383270c5fc827f078632dc9c692948473086c11c80d6926b1cbc8ea876d11c20b9a499c8350e5e17349f286bf226a1ae495286730eb508e62dd82390d1b331c1de8c928473270c00b92fb14f21cbc2dd91a9196e0f041ef88471092499c90a92610b124f6c3fe8ad71076338a10dc68d29ba086c3468239224e22dc96894410e8b4d945f44239994a36ec5fc421b8472035c346821b062a1ddc2dd8ac5126624d42f9c1bf07862b7478a833d8ece1d9436a85f284732be410dc68d0472086c8939441115a4854a5e421b843608e606b868d0eee0cf41d3872f024616ec29b80170e8a449ca2088ad12de2fac337874d04720be46e08bf3065e0fd40248bf102f2486c29a819b11af28ec1a947458b765d8c5fc468d8d1a1c7629b817a8d1b29ec4e289c10d1a086c2dd9127115a48548f4819f04262d44537421b84362712346ca7b01ae1d144e289c10e5e1a3446b871c938b2be489388b725a25c6c57649c181ae29ec3a2821b224e22b490a91e919561cbc2dd9127115a19bc6e083f3242a47a445b92d115c207640ea91530b0e035462394e52436330c65f837326e2330210dc0d70eee331c4e289c104352d46a2f88ad242a4f3c0ec83b7037a07ea57ad62b225d1d1619880d70eee0cf43a24a7b81ae46a453d8af501ae0e9c3978cb714da0b9478b91d719612bd606b91a914f62bac06b91a914f61cbc2dd8cb7224e22b445b92150cde4b4457081d903aa37048a9858701aa0fcc62294e5217232cc657837326e232c253dc0d70eee16ec19e83c114f62be219ec36103124aac4e289c106792bce32a9172953b2b6465c4a7f838a1da41de8b50944316ec1e08a2114f715bcbc74a2187561cbc1e083df108e2124933921524c22b942c4875d0ffa) (q (ReplayFast.packedGroup 6 0x1a342d596a91c46012ca53936d0036562408e8ee908e615b4952874b0eae4c24b36863b04c602ac8a2828f05bd26464c8821324b632d24c8c21324b61dbc0e685d30782264429783110b961cb4a77868d0b565aa4711804b294e4db400d95892aba047477484730ada4a943a58757261218ec13180ab105e0a3c5694991878229dc9ee8cee931f29dc6778f171305256e9328cb492270374b9388c3115a161c43a912284371d3410d4717a8de1c3e29789070b9213968b7978a88f31d2c952916f26ed0f7627289d129210f662c3933e877f4b943b9916f254a5aba0c1c0dd217a4fea090c5d301ae060c3d5959b040e0f941df83dd07b258e42e1812108f21d340cf883b0e2e1b9493783af1ff62884abe8b3a88f3081cb1c959b03c21c3a090c2072c720f94acd87ab122611e459d8d5b02e6048223cc3c1066211e44c08173183e2b646098c5488f32cbc59584791651244e1988a2503c21704acc89092e622c5456843d981ae060c1f2959b0f560f621eec3bf07ca081cacd87ab03c20f74b1c85c314ea1c3c3a6883b075e566c37282070e2e306441a8ffb06ce55f468b483b8e6a48746ff84ba8e2f174cacd82072c7214bc0cf8c890b821c5c6888cc88e2f0ef4b97883d2d2244f2387ccb90e1e348c69d8d391a6a0ef4a5689128e1f17044b28c4e87bb566c1eccce119e616fc6788ea919d10efe1f282072b361eac0f097f7077e0f64b1c83dd187e2cbc59d8b2b16522c3c23cc3c123b50f762e0956887b30efcbfb83e5040e1eac0f08ce10b7e0f64ab48c3e87b355a459a43bfafee1eac53a8cb92fee32ec2e0956283170d8441a41838ba6035c1ec8183031611e4a7783ed00961c3c1df87170b6a325c41d81931302080c0b5926f1442277c4c7895b00560edcbad83dd13364c0241dc717192e062c5764717877e53bc1f6818b0ba62be40c9820324de28844f6883a877f1c3ca7783ed03160cc41e08717077e557457f89d7040620ee1e8895a8e2f1c3c0c583c10e8e1c5c4c08c532d2d1c5e58c8ad916091c3ea7783ed031605cc442870f161a325c583470f83160ee41e0870f077f16d41df470f82e62bb22a2c8471f7221221dcc17307722c6223cc3d90316174c387854503262604101926f0e2e288441d85b508f2348c4f8898f13a511e62da8193040649bc0b8875f08f227844ef916b131e0edc4e3483b8ba6064c101926f14420ebc10186d52cb91c5e10183af06620f04b2e454595fa0f6457c818b0a891c3e1ec818b02e62be457e854595da11e63af85b5077a5f5498c43bf8ed25f54944418b83160efc34694ef0096174c29781cd0ede172c2d5831103262604101975b02d6471c9378479005620b424c82211bba3a141d48544877f062c34681cd0ba620ec1e68ae92aba2baa0c5c70f0b6a0efc38b81931302080c9a0818d1e0249bc08d83b70316263c4e3875f1975263e99289d51321062e0c9820324de062c517835913ba4c920c5c18b2dea263c9924717877e1c5c4e68aea8e2f2bf4b7a8ae8877f05cc9328aeb02e62bf41df8c7c8e1f1c3c9a08af88e1f1c3c4c9898104063c0438b83b707ba211c933914f2b3233da4c9cb392a7e4a7c586470f82e62be20c1c0d70306068c1ec870f0b6a4adc45692150f5a172c3968995251224140cf888529525e641db926d06ce327a482d3172e3a32aa387c3d90f5a1c3c27bcbe309ee20d2387c1a3132a1c3c442d4ef0e5a172c29785d30e9a067c39484bb28de56bc3169179192a184433f921d13de11bc18f939f06a6072ca94470f8daa20d41b08cb68db71da469b93a70b7e1d6c482928889ef0d9c652418381ae13dc0e681a307b2174c98b870f030620ec1db83cd24da0d9c64e4183939a060a0c3c74d0a5e486c54c41838e1e4c5c65d9317256e22bc95388ad2496485445592670ebe372cb60861d110a5fe41b388bf0e1a06042ab8187030645340ea81a903861e841db802f0d064e2c4d289a1269a044c36d8cb2910b4c5c64e470f87b21eb4346c311074e1a3227bc4f7139a1c3a41dc52f0ede172c39685ab29524fdc1d1885507522212387ca751a0a0d9c3878835acf61faa346c735039a14bc2e9876f106a172ca77882d228913de9328a75196d0f661ec883b09ee1a3457b44f7907613dc65a8ffd15ed23be45b92d10aaa0f741b38ca2907733bc1ec971d198915561de8cc489ef0f642aa883b06620f444c185b507821d1c27b81931302080c0ff949902265a5c08d835f132e4b5a27bcb1711de274c27b84e506be2b5241dc55507b228ac5148b311ab24bec3b489aa8aab0f041b0926d07b25e146ac43d987b215545898cb48aab0f6441d899319c2272c65a92ed0206044c2aa49cb94f60f664e583c11076264c6708cef15ee06342df8ca319d228c41ec49cb90760d841e0926d158520ee4e5883b235232d241dc9cb0ede07341d38ddd10762bdc53ac3612f0d28be3a396969397264c67089cb145e29d45818b13a6822bda581d3a51a0529d665a92ed0206044ca248555a56e22ac43e8ca319d25fe42aa9352945f272c1988a2f14ea4e9468a4a7583165bd46288981160528be1e083612f1a49b46ce49cba4ca32d456e89cb145e2cd24e5c3c1132633842df875f14ea5664bea8909121e492c946877f1396177256acb2d15aa4cbc5934addaf1a33ca561d55d1a25) (ReplayFast.packedGroup 6 0xe9c17c84cb118109fe0ba872f0976172c6ff8173132a53bc39485b5274e19cc13f9373132a14bc2da8123192e2b244bc92b70c2222b4237921526024e7a13fc72f074e0be4648893281f70cf41c885b501f62fdc13f9429198903ee1e0833d072203ec9f68af681f72f8456680fb12250f0619e8391130616d4397921b1b1a1774456921507824a2413f8cc4878316d44c1872f243636342ee88b725a222b490a83c1037e077ca1493ed15c50f061ef80fb876e0ef407d8c1a87230cf41e0854b270a05cc48d85550e8e0e44b4b4555958e244c5ed454ba70a55dc0b9854b19724044567454b992e53bc1f9817502e626542e585b50e5e152c4ba8ac7180a24cc2bb92b727ca4e9c60588ad0d461d6c27e88750e8258c4a35454b82e6404456243c1867a16d44c1854b0782155467843c1981e30f45f084fd07824e84636454b867a260c2da8bf707864c6c2a58555197222cc2708d9b1b2e36322aac5b5130613f42ee88ab231244c465a454b96662c2c27e88b289971cbc17c93e51f8e0cbc35d941d043a19c440641e58e6a251c0f2448f94ee230c4c1444d8d4257a42c891b28877046c2e8900887731abc07096652902161c247439186c21d921a0ccbb23d632a20fbd4a72952057cbcc41e592de1c3c5f94121a8ba079490a854b269d03e627e9752815702ac3d580ab0242035c07c8341040a07dc0b983af071e0f4436c8ff0871f08140c981710d9e05cc29785d30e9a3f84b83933922fe05ac0eb844d191231ecbae835283ef33cc0fb8a768683035c09080ab01f20e3c1a0888520362bf460c8ccb0722151465443918e9a067c8bf85c30a5e174c39a9539097656bc0ba816d1bfe111ca378a7f1e3a20ec33f82eb0da20d4c12a8c8900560454bc4434181560e3c06b812101f20e444b2834115da0ee41d78c9f06ce5f8cadc43b98e9a067c8bf84150b8614bc2e987352a7212ec0ba83f30cba37fc223946f081e19fc664875f033e17542e98d1f197e2b5c03b85790a0e10ec43088650bca14449e48cc2872325949d78caa871f035c67980d7024229dc05581f781f207dc1c8838f0da233c474a8ce1198a58ecbc4891514fe07d417592ea8723500c1c7c75f0aaa37920fbc0d7106903e62e981cd0db614bc2e183b90326081491e97a102e21b3c1c7811509961334b1d959d03ee03e41c8917f14c60dfcbfe875319fa54e48c982da871f1b3cbe48af1016b5eec08d86cf09c2170c0b8852f06de1494483847922fe3224032842d1dd23de408e863f28de0e3c1bf8fcd016a3fdc7ef8ffb1f7e1a2c14d88231032214c75780ad04ca093c19a95b887731b6c1dc88ef2036170c29785d3120a22164428afc89ef406c27b48efa4ca2bf439a953914fa23bc65d83c106c24b6c1f08589109248543fe8ce691df0ffc65d83c11f463372442ca7519750ee636d901b0b8614bc2e983b9110a2414477495b884e45ea442c6db0772406c2e1852f0ba62214482c74d033e0f341ab8904910b5e3436d83b9110a406c0e685d319723a5464e8cb113460d9c0c5930f195d0ee693283b911df4ebc57543b98e6a4994442901b0b8614bc0e685d32f1a32e474a8c1d1962268c1dc8c44910b2214477874d033e0f341ab901b0b8614bc2e9890584365e64a54873122de36b41aa48ef910a29b4bc696f5147922169328c608db71b6c6799271106b4ebc65a46db8db62cd4a748add1a7d1b6e0bd93af12b51b561e683bf153113deb54818a8773241c23c875b2dda19cc8d8870e8317146c1ff92990e461d64b7c870e8157048406b80ab0f5a062c1dc84f7192e29bca7783f30e5a14bc0c985d30daa1d342b6875b082a19748bc8cc9192e16d4284945f115e32fc434857508751b560b986d5192e32aa36acc97078255742da93cf1a0d13de0c585b514ee260c06e94972e4d0ee60c585d304260ee429785cb0e5a53bc4ca804b192e13dca5494a71c465aa4b92801b02be07e436a874d0ada047477484270eda325415589072cda18ec3c480f928ca3cac16d8c828dab1b5464b8905160d1b5664b955d20222bfa27bcc9729de0fcc4ca888509ee1b5458392b7115a22bc43492a7197214249e28d1d25fa346caea89ea8dab325c80883c10b6a4f3c58d44f79506404451f43b9831616d453b898301ba5c9c456921528b22c5c47785b513060374b9388ad242a516458b88b70fca13fc3979317196a531403a807718ba486c6a7418b8eee174c8ac82df0316064c6778cc70ed207145f1817129de1cb42e5852f1c5632dc3a6856d0eb6111c3278dff14fe3c741ef8c95081e0bac36888470e0e44d441e861106ea0a44af4418b83161ddc8ac85d3042605ec29785cb0e5a529c71196a9003607240af949903f20f4408e874d2bae15b42138ee92382133464a8dff2cda1e24bd684f7166d062e0c5817319dd062e4c7872f0eee45640c58cef110a05d436a8d21161a20d4a7789c319720f7c36d884b25fa21a49538d3300ee141c4f5418b878226440c583b893233564bc28b30931f1ddc8ac8a77151605cc442876914865e04543491386d649b22a2c367106902ae09080d70f5a1dbc055819305be263c29785cb0e5a53bc1f9821b196e32e42da8a6d12264f3c6588fc71381086e0e685d304350b7e1e0854507bd02ae3b781cd0ba6084c92d89910a5e0c442e5872d29de))) (q (ReplayFast.packedGroup 6 0x170405584f71a5235a42c0d43b0d524eca27bc5790ebe02ac36b9175082e349c9db858325e5106e2e781a3015625a45428a9515b22a240e684f7151a15e420d45478dae105c2c0441b8ebe17042e180ab28761f9c3f49267249653044a0877f01aa264c54840d98b8202ac06c89cb0306333a06cc0ab138603641d7841b135a146c94c83ff1a321d6422c835d2b72108427a8d44883702ac20d8d2515b2350220dc125034601dc28383d90f6a179475743d98f6a3bc206cc9070346406c2e1852f0b9e073427b80d9213a1dc41ec96a90e1d0f66b1d846d0a2207342e78605084e0efc0f984d881b31d7c05580d91a4a357c3a389410dae13d4484890b07b24a9c9da8547287503663af80ab0af227546948a09141a06243a3943b25e61f9c3f485830382070c9338897209e53043d0864508361c3438980d9288927562838077024a068c36b89d50bca1b943da8eb893ab1b943da8f0693871d7c2e781a30156286450a89c3197207340c4874709ee35942bc8db725e61f9c4ea858324ce225c6ba87a1082a277e288935893bb15cc92346d5920e1d340cf85c30a5e173c0e686d493af1fa46db49d58b821f9c3f492672496413c4b987a10efe1c349d149d38fea242cbf340b5816a27463d589c089a313442b649cb8156335a4a3cad9180d02d605a89c1128e1ca24e3c0ab1941251e0558bef040a065c2e7874d071e374238bc74d0ebe17040cb85cf0a5e035c1db87a51212485492591a70e12251c98087170eb5035e3a6819722fe14bc2e7835106aa0c146d6806901ad02d605a89c18156335205ac0b5015627044e38c07182a2b6460049c787a202ac6dc81bd195a32f41768ca0938702ac68680ab153a352a4e0c0ab16222c0456c8b089357343438a8d78816b02ac5f780ab0e5248f4bd08205076e040c05a959b255a27044d58cfb1a1a342ca518d08938335fc6978d77294635ba4d5c2052b365e8491e80ab195a4ab408183b701564f7c3a389092aa626ac6bc8ce12b4635c24d5c1450d9d02d691e83b7040a064cbd081cd0b9e02ac6568ca119b229c466b85c127be060c4848ccf2aa64c7cb1d8cd30dca02d24d2c0ab17dd1ca60558aee88ef0be439483ab25d205d423b49a385f229aa4d0c11b0226289a4cdc0fd0b9252ea417c1b9105d265e3af96b6932b16ec2df8ce093271a8caa04991a8c60e7a4c7c269241125e693a94468e671ccc814438fa4e20e3a4bac5cd20dd2176158885c8bf700cc2fd493f816e24fa4b7c145292525ae377913892cf0b149064965806237ca499c4851f89244e3b891b08e431d24390465f827a197a482c5bb1b8123be0198db2810b011c04244199f76506a1f5c3eb0831210e28f884291870a14ab948c18aca2f92006c0bb00192216036902690cb1744be748618b8225aa429c5cf263e58ec6444851a3da117a41ad12122391fce1959298835301b40d445858d5e16123a8c751277516de25f85b68ecb074423892c48e8b4d144b3473d8e7a58da36dc68915c91a8689f90a68b0b1704070858503bd132e84e842923c911de3b7956b15e909fe2e887512d5d062e2c388be81f31b3c0ab933881af173c26540ab81ae03e4055827f2ade062a16fc9470e9a14bc25d8dff08ee1a8433f916f0c2245e40d082df11f51a86a37865103021fcc91d4477a74e19cc3a682f9128e1b640f2c1a104aa0d4a0c5cbfb0d42079423b87090e6217042e792b12e0e065c0b9874d0b8614bc8278a33109222e45f48bed12025bfc3fc8bd903b25ecc0de8a5b03060f7c5f983b7077e062c54c44cb8e1e05c48f244778eee1d340f281970b9e05cc2e1852f2a721d6c0b88dff28de45e4811867f29f22fc452d850708ee0ebc1ea8bed077a571a23bd2b12e0e065c3a689470e1e47948da8255071a0d4a0f2c6a103ca11dc384904f10921d14562447783ca170ca5394a902be132a19ec5c3294e52a492441e592de1cd425d81752a72406c2e785d5067a082c36793490ebe2b140f2896517d90cf62e18735097605d4a9c85c120361d3429785cf0baa1d7c4b28bed158a079441d934917e645e42238ea911f63a4c5fa41e588f60ffc5f881e5067a2f620f2c73509761704b11867315ae0794b5b8341a5be4c0216fd1e508ed09fe07c80d7015609fc16f885106811b668f2870e86831eac0b983408d431eac5fe45558412583a2a5d641031509fe07c827f0f562144b2b83c318ed1136052916c84ff02ac13f8bea867b0dac625427f94ea2b1206bc0f90f56035c67980d7015621445fb40fba1ce412c18d90c281f31eb405580d701f609fc07c833d270a11345fd4545a2f25f32226cc9717da15142da83c105c21c9c3b785cb0e5a1d343ad8dff0cba5c1c0cb94ef00960fb49d3867d0ce6238489a8bf1228a15d428189872f1e22c41db88df06a21be41c086d1089915169c296a929de0fb40258e2311f61cb42e594a909972fa43a68351076e151456243c18b961cb43a6875b1bfe5c1ca7783ed0e4e0ea47e39145230e19c489740f999e233bc5fb89830b6a03e213fc0ab0f5a035c07d827f270a0b7a1c8d3eb2c090b7e16f8bea84ff09fcb0497e884ff3044aae8c0281f7048c397833d0b6a0e443a680fb0a5e172ca778173097626546ff817504fe0f049b985b5192e2f74564836b0aee3234955807b030245e460b43c18e5e) (q (ReplayFast.packedGroup 6 0x11a401b9424899b3514266885389ce5e721abc0770af221a495383568f6f214c1a9458b8a5a24143db858a917f17142f3874d0976230c1a9489f8156081498a8c1490ff14b40e285c1290e23dc48088990ff2224c0ee847d12090fa629685c10fe21fd43fd8899111e240c2318905281e1dfa037c7470312222c44a9267112e1ef44a087a10c8a06ac6db86d3113e01bc1f44751815630ac8a18c228e8b2b941e39124817f2b941e380be8e2721c443f89092f3613022f9c0ab182a352c5448d4d1a8a06fc2bd436d800a3fe205ac0ab016a1eac66a40c39ff217cc7d440b5816a030c38787ad015632840d1817b055a068c055836d12e61b3493596a71eb90db63a8871303460ab42e185cf0156241c28f874506da33623a2c2ad0e8a170ca54891686db1c241b691cd11711c4e15687450346082c7119393055a3ea478d82b5300e3fe434a9379255d0db629787090a861c4c1b684b48ea30ab4055807f12d2566c4b986cd09a61b948854713afae22fa387c0c313820ab43d583b48a8f4d14a3f928e86db06f44ce41df8a2611b4b3992e481af222c44a92670ff652343d140b59382030c05a87ab01ad03e67898f251d0a0c6c1c08f1881af0ab405583b501ae151c366897301f205ec10481df1a1e342498a80e119f63d741b6979283bf0ab41da854701561c3c0ef8d6f01c24b3c7ae41df932a06fc3af877f11f224043fc81de8e1f0824bd993392f26437480581630b0b417418b90c683bf02ac0ef8d2681f302ac15683b50a8e25cc3668e6d0b0a155407c870f1afe1c4c697470f837e02ac2e0875f0efe23e447b8d2927ea349a2c2c1bf01562c942c28b1e8a8f0ab4055899081af02ac06b94f915dd035e0df80ab0ea2035c2a38a810e1e2a5a2a3c1bf0156151c66c470d82c652da2a3c75f18d61c3206bc0ab0a8e2a5c54a85c10ebe1aacb5b88f911ee2a1406b95151511151e08381bf01561d7c2a38c6b11d2035c6a5475181562c9459187511481264607e88c10d9a3d744b9c9730d561ab46b749739afe1abc6b648c18156036c0708a8e8db3417c7af82af21690ca62e4852f0ba2144c236949b1d0647944ce41f7ae9207fa06cd19526e9030e06c80c30db227040558ca103ee0ca43d58106865302ac4ee8cd283ef02ac3d58cd90346170c0df8329117e0edc3fd890311721c240fb46d981b2030c05586d910f234b236cc6d9015621e43d58d2e8db355d4194427f8ba2065c3a6852f087605c413f899f0db121e60df8867271a1fc457040c393821eac061486787964a8a41ac52f10691ed60558cd08e2f35546a897611aad030e06c89c70a8e1ca408380c30e2d1c3e3878a768e2f06fc055870f19a51c360558d7913561c32061c71701851df60c18d42818703e405580c314e103e610480f881871d340cb85c1037e030c3be95d70f6a1c2445c87f792021fe40ec47b58b86408c6ff875a8efb17040558d75030635a2061c1bf0156030c2bd8d6c8e2f035c05581e791d232f206bc5cf25625c1c06b83b70b8206fc05587171b0a1b4426987ff03ce5e223a8c5c1037e078405581250af6060c1058b212c762c7a20dc47108361d44015477186fa0e0c1a84713a9f235bc10485552c72359cbb08d768a8f02ac2a38cd88e1f1c54386d7d72a6d1b562e282cf059a55022bdc57b0dae078c4f38557110624349cd4547837e02ac95d8cac89ef23040dd40d993a20362269ccd70dae3342266d7051a89106eb1b9390880b02ac65e43d9a2de26421abd3831b6d036605a80d913810cf6276818a81b3269406c89c6831715e43a3854681b3068c06c817a830f02ac66940d981b2041e0558cd881b3170c05580d9033e1d34083818b1396061cba695d7151e1604548418793961d343af80ab030e0cf4acd8cd0867b067c3a6917f0b82170c2e780ab151e2a3454886a909f21dfc48087f9251222fc54481bd25da496c1e68a6309a65e641c295bc830f12f436b8187040e5fdc1d786e51ff5062e055896914e1061e055819f0a5e173c0d184bd19120f6419e8a88820f067c3a6917f0ebe17040d1901b0b8614bc2e780ab18e604941ab841b0306062c202962b2bae35a42668d43038a5cbc51981071d661c2463183b7030d13360558a05039a4bb48b78ee8831717040c18125033e1d348bf8415034602ac3da8d5d00ee141c0c58d69099a0ebc7a344cd833e4bb41e684cd02025e6220dc125082a17040558d6d12e6037443381d50fee1fec43c89030efa1c24a9c83f322aa35d42108d65134e15e493f4357833e068c80d852f0b9e241c20d83572c56146c94c87232d52546c308846f2f850d5e055835719990f660cf83cd06a90d5e092819f0e9a45fc20a852f0b9e068c05580770a0e0d5c1d783d9031614446a28c89067b28cc384833c8317141c36b84f70aae36dc3f387e910fa48540c584c089ef1d7c9da87a10b0e4cfc48443578e9a067c0d1901b079a0d5c36a441b833e068c80d852f0b9e02ac50b841b135a58ac94c8d4b0e460734387441b8156285c09285c10346406c2e18d6500ee1b541d78d4b038a28cc9598709063252a43da8eda81b3170c05580d90836272c27b974d14e113de05584f7151a3574acd8d5f0b03139c8d244f78ebe1704055857909ee566c5428581151d160e2bc875f01561b5c8ba84172712349a27bc5790ebe) (ReplayFast.packedGroup 6 0x27465f88b7d015627c455980ab0ebe29241ef8de5109a1b4436b87e116ee5a7cbc48c0116e503f65fe89d101f92e16104933893a32df44e88c1a9497240c96880ab26c62cfa4e8cb7d12432fdc0d2d59b0156250c5bb40fd97fa06945be80fd124202ac52480ab13a2291c60493af1725291e05588f71206499c968959926c62d024e8c0ab16ea1aa4604850111fe237c37d865d065612ea490c0ab17e22aca07ecb7d034a2ff407e80ab0eee2f9460797f113a21aa41d28ba081fb2df40d28bfd0eee02ac3af8a4b170a0e9435786cd01fa24845238a51149a302cb14492181564ebc5c98b6501be24842f28f20970b02ac4f88b849817492c60f4b8581560f7c9d7884918062e4a525d26501562dd40558c0912064b444f683de90df067c3a685cf0a5e20ec39a831f2432235a3cfc74d0b9e14bc2e1883b0e6a1b3c22584ba834b2ff43bb83af16fa306c0d281a7834e15466018909015656645b692711565069e0558abd170e49c4b7a8b92834b2ff43bb83af16fa306c0558bf70d520694604890111fe240c925889311be4b4460f8c1d24b617942a88943034d15466058a4a834f02ac28083e30df615441b3865d00ee2e24ae48b84834b2ff43bb83af16fa306c5fb81cd0b9e170c5318c031092237460f8c1d24b6067c3a685e522fa10540558a4918122404354850107c60f7c73a85511d12069c0d2879f10dd307e4249326983b02ac9b28b80983702ac5fb8b3f183330241e195cc97f3173c236954116ce1a3c5fc91ba982f071c608c6d72e69303e3af83c3030a20141ef857f2c8d15462a88f04981b21d4925963287131d6414740d187120342605d3ad14ed302635489dc8f431b5c27a8e5711b6237443e926724961e84b7385532d29300e3548c02980b1aa44848c03a4962772600c10300ee54b25f4c5b917d12ffe27a933097fb1eac5ee47eb8786061495085890fd52fee803884a97f3156c9ab4bf781562dd2490c5010d5a24825bec0ab16f92fd60c28aae97e717040df81d90fea1fec44789032916162a5f8c20527a12fae3fa87fb111e162a4a0c1bf0ebe59944a04be98ebe5c3a5f2c0ab167d2f8e03b8ccc8d63036c3584b5796ae3a5a5f0cc2d25e235325eec0ab16fd2f6e1e18b3e96af2d5c76a4bd981562aca5ebc4db0b22179a5b4c0ab16a92d460558b7296772ccc788812d1f3d2cce09581271ed508c6253823095932b245994b1da25e2c72556c92d15592ce67c482af1f052cbe5978e98966f362c6c78d9509c6366259ac16506152cce87f8ef1086e43e2598cc950e0e44ba4f5d4f313d52cbe76b82af1d8127260cc936e87e30fbc1f889c896531a54594881e965b0064a284b2b815635ca2f4c455008219fc2f494d728dd2ca63b782a4964f00046f88dbc963b537c89a80fc9637416c7ad82af21612c6682a90ab055e3d5258bd8071e352b76ac6956d00d22b7258ac4a121f92c4e007940c854f0ab415345ef856217ba587c56b2d692c3603b8eae961742bca698f58960f10bc2954b0582863fe2581c1591ff12c0687b801f1ff12bfe0a68ff8924729c40558a488bdf17bc40489229397272c5be4afd80b63c2210cc2191f1929ee0298a7a95f33cdc7a5826d1d312bde7578f1b025a3fd2568d42b0dca3a7c9998ad095eb164c8e94af18b264ea2576c59527e12bae24c91f295d33354571c0ab16f52b7603397b095af18bc4754ad59dae3bd41598e9895a7099c86e46978d2e1b8234cc64b0dca1b844e78699270223aa568c65509b12b3e18e9104936f141c4db4615959e185483e4acf959e09a48609048959f3b041338ee0945f003c5174acd80c63a2a564cac921f610e47774ac9886610d47794ac39586441a54eca9d22012b1e563905b1d8209e48244ac7958e09cc13a8ef2958f4b4c86d4ac59f2a3c3415a8f829587416c15890b09547440482c82b51eb12a7685782b120b12a360db856c9517192c74f4a87803200440574a838ba65fca540d36d040129fe47d835293cf279c59f4a7d808a013425c4a7b805e020253ad169000d197e87b865f1ff129be27f8cf494db1904323908c94d710bc2074a5b824a0462521c22d21f928fe34782c1103e0a943b789cf0d9128f634382b323c528c634d8284919b014409581088f9b23343e69500919b00d44664285857e50e20a5c05d050a052a118c15105a203f20a5c03b029608c24dfc4ff137d28be2fa825e925b24b45514a2bae8a52543344a298c6a0b2c83a4a278bde20241164a19806e467c1fc4a1582ae14aa507c33726792836267917694132eac5c78bad23b62ea24f8cb7113db0ef45b749eba9aa362427c8d9093cf29240828b7693c30f0c5b840b3a90e515405949dd8b7a5b9a4eac3c907863532357c9d116d22f1c3578bd693a3274467e86ad179127463559420938752148ec49c1938258ec08d49c1a5965c64b1d97ba935702ac2df85c11add269e055899fab36264e269901c9323082405185212b5511a6104817302d24bec0e6846914092506b388d6e91f3556c61148c3aa720ffc1f98d670a0e0d5a420d59b07ca35dc6b7871388ca1b5c273871289871da4b068909214d03a62c8949b27d600ac07482bd250111a681d959b03264f44bad81f900da21040818a0f13fe130c505441d8ae614b40e28ae5276e242420b841d242a19bc43881dd120a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x76a16fc7ab19b1076e3d580fd19b104de35882df0b0603f40ed94f9026e2bba172d4f911d22c4209bd2ad07ca170420d8137113e06fc98a88831a4904de28f85c50fe604dc3b383a518e6265c47b890124ce1fb41729315107e34aa441c1d90af259a241fc18517e64c0c9428ae08837170420d83a518e6265c48087f927f2227a20dc883144a20fc3af83e50a3e17042e28777076203cc45a8bf3182e1a8c25b8af508c611c4473890d0e6a23a40ba816d05f627d447d841a921b508c6b048e7837e1d7c2e08e531132505a45acc21184a1b5c27690f09107147c2368883074a0be4639899711ee462444f93752912040c1db92eb09b1227e1f28bee91071ddc36a83b0907f1d7c95683e50a3e17143f98767074a31cc4cb88f71202499c3f6813705ca2fcc66942e5984a309c36b93030aae4e6a09bc46d228e04dc17247678ebe147c2e28777076203cc17283e917e6351c6b886a18d424ef21f4c75f182a0b6461342e58b8a59442108915123e57220edc6b105be160c2e280fd03b60b942f3963b09c20fa42c58767074a31cc3af8997230623dc36b9189184a4c44694476787a61ddc2f98fe9079251e460343e9a6722bba172c0fd0bca0b942c5820b0ece0fa452e47678ece0e9441bc37518e51d9e1e98767180e34644bb922321c604b477147678b8a51e4727889f0e371d7c2e081c515ca242490a924b10e2518499096e685cb1d342c5820b032e09fc3b382e48b172fc457743e9a62a2a120edc58303b603f41f444c59a3235040c58d4487d3248c98f8be31d59076e0ed82e486eb1d7c68f41db8bca1ac416f858301fa0e941f481db15121b6c54241db81fa0e943af85e503b6162c6a0833f8db634920edc3a5055a17042e283150fe626246a38d2b038a1d1c0c48ae50e8a0f1c484890b121a0bbc90a883f249620dc44181db06ea22e4b73833f01aa187438d86a30d4a550425b88e71ae2118c8b486d709ea22d426249898a5a15cc32482d90e161c444f989f71a3201bc3a38189120a4c0c1f987e7270e116a1f4c75f1246162c1f48ccc85b307142e082d887d31d341d287f319a617042e286490e1248644c481c505b34c645f482d907d1262662d80751dca13d436a8d448d6303f45b8458b8a0e01dc77242df81fa2ecc2e085830b8a173c50d8a170ebe2fac61581bf0b162a54a7c851f16462fcc6bc93150e6a23a40ba95391972352c8ca82de8b1706fc07e875f0b824c5465c874d0b162c8c0cb827f03b20edc52f458b837e17042c5898918e61ac46bc4beb81fa1d7c5d985830eee0f945f88a951646162c63983b101b6499465c818917d635e43f994c11aca1fa49664beba9864c0a2c5c5c10b8a0e946a581c5131235e40ec92b30fea1fec1f48077111e0b646b2851b0b1526263f989891ac92fa65f581d88b07160c5f480fd183530f609292bf062a0ab41d2874316222e1468c4743a57e1d7c0df83c9214e44f49b587a506ea155c3a181eb2ed2468400491d09837306c6674c3591d2350a60dc5bd0d522dc460bc1bf181f1d7c600c7f70efd2fa62c180fd1766269e07e8d6d0ebe06fcb328c73074a214e4748d4a8b07272c2c180fd10a621ec5658c23181205cc4808c2702de224ca338991184121ee5f8959b163e250c590485381fa2dc42e088531846060c52e48538b822fc458f81831481160e4e580fd17d2214c2c18bee8d4f308c60489010ff24c622c1c7770b060e9463986ab074a1b3410389a68b073004103959b0b821ddc1d8875f10f6280c6a18d271ad21d141778ae50dae242492596e70d4e10740c386cf2c7213842c18d5c90f71d7c103959b0b821aa4266877f0e6a0c9c36795392c7224040ba84e107e650749a4887b090e579423282dd18c9300610397f713bb067c3cf8ccf099b1d7cacd85c10d521dfc47b84cd10fe061a429cb451756566c35489dd0ebe2eb4b55885311ed2fa607e835116e12d9636d8d2694932a3c544914315090d4666785c10306248a175cb49290e2d0a13fc31f06a103f65fe80fd04fe0baca7c80ab14922aca525c6d7157d29261f28a4781562cfc92b8b6a85d753e45be82eb0ebe1e824e8c75f01565e045a08b8d182e2e523d0c0ab15665e045b642eb87ca53e417583a50ee302ac5b18ab314962cfc35583c3030a5b9c2bf880485d753e407bc0ab07aa2dbc5598b3f01ee071c175973525d61b4436b891516ed09fe5fe80fd16fa274413f830592361d7c05593af183637941ef8b410da2211cbc4918924ce040cb13936a84ff27445be8bfd0f4203f452381972e0e1d343bb83af01562cfc5b58a490ee20f0c3d48be906f20c145bb8b7904fe0d52523c0ab167e0f0c60049d197fa1e8407e8b73070b1ddc1d7927101562acc3af85c504371ddc1d783cd033e02ac5b5900f16f214bcbcc838504351e865fe80fd16fa274460783a5183e02ac9d78b4116ca1e8452383c32efa1aac288846d2dce1b4426d857f0206565260fc2f90ee31d342e280ab0b9e292459f83c32efa1ea460086d116ee065c4a989152f121dc41bf8ee8981f2ff407e89d1181e307605593af16825fc45c64c1b8ebe02ac9d78de50dae2e52607cbfd01fa27445be80ab13e20f546008c0b863e254a600c75f0156082cb1d957b1bc927464e8926516e51e863af80ab149a2d9435587a117292dce05593af16d9) (ReplayFast.packedGroup 6 0x3f41948357017e0ee660380ab16810d5e52e80ab14890ca661080ab168d02fe60e80bf168903f607e81e7a6aa29340558a84826f1c44385852d0ae20faca0840fd838e4d542bd8c1d1a51035e3af8ce11ae21b5c7538c0880df03f45b887ab00de04dc10385e30bca035c07e85d5016a079c1d28c730652336407e897313560f2c6158c230ebe0d5c07083b90ef60fcc27c84e71842586c61243cb81fa25cc0df83579356303a194ccd90baa02d41d28c73144a173c2e08357185625ec4cb875f11ee240493387f910d6224c1e58c270a5e1cd42a5963702ea4c04610847903aa1d6c48980d509ca0ca43398c25125e2f7a1e5cc2b0b9e24140ec81d507e606f406a8bf9096612d4612859f11061b5c87243578baa02d41d28c73139606fc2e083278fee265a0f3c06f026e081c07e81e685e706fc3fb41e799b2079c5f7413781ae01bc09b80fd0baa1eac05a92ad06ae0dbc1d28c730d9a25cc193831f0656267c9568c7312e61b344d585d5016a0c54179841b185a0f2c94142f386623f8c7d98eb7203e1bf41798684883725045f7435780de4ab43d580d701fa0d5cacd841d1afe35346b78d7708361da436b846509ce153220ec06f01ae1eac1ab92ad0baa02d407e89cb13ba4ab44d58a250baa02d417785c30e6a58e40ba921d0bfa30da177c75f2b3613346a18a031a4e35a467087450dae15cc177853d0e2210721abc7ab255a26ac07e833306ae1a9e420928286af06fc3d592ad1356175405a80fd0ebe269c61a86a918010cce6158c2d0d4e305206bc06f01fa1eac06b820727a20f94591887b1649035e03780fd0666035a172cb1105ca545458f88f71811035e07e835715de03f42ea80b5074a31cc3d5806f255a26ac5c2817302de26443588d6f1a5e35ec6b383cb01c21d1c06b46b1a7aa175405a832b0eb619740378173255a05bc4c881bb0ad203f41d28c730f561fb435889a68fdb26ac61188f90ebe0ee2358c5d5016a0e9463989730d62237437d86f509c21b442f3859109ae134a358d24b132d0d5e03792ad0baa02d43d580fd07620d5c5658b23164a2c7c60488f7231220f49338c3c86af175405a87ab01fa2e140dd832703020b3416e8cd901fa0f141e987ab255a26ac2ea80b5026e1d7c2c58357134d162e60a8751180d0d5e0df835702b6040c0f587ff100e492c488877f0d52497469343578a321b942698eff20ce09cc624433384122bba06bc0d728cd01be35889230baa02d4a7f89cb01fa32f43d580fd00de33620edd433120901be0ed87ab076201bc19980fd06a21da42ea80b5026e03f42e283570bca0b642c587a98e6a334a2c5c769038a067c3a695af1fa6173c25d858b0a5e0c7cb97917d0fe605d4a37816d04fe0d4c41e8069005610b41db81f103ea11d4076962101a5162e3b485c505b2334a1abc5c5033e179c98f963b09c2418425d865d26321fc43fa93c910d24a9c8708d5e86672fc407e8aee80df1eac07e858b00de35fc6a586db197101be2ea80b50f5604dc07e806f0e6a54e41f987ed0bca19246a68d190b82060c3a38d430fe6350403b85071dba0d5c1994649838a1ea42ea80b50fe60cfe3248507067e359a3f6c6cf09c2239c0e287ed0f5326ac3d447ed8d9e138498f8649aa720fcc3248d2f118651d2324d319067e0d5c3fa406f8f5604dc07e88610bca178c3f68d4d13e627dc68c8d470ebe19240c483630e8e14b42b9870b0e22316c037890507e645b46a080770a0e36dc76e92a706670ccc4e947ed8ffa1fb46bd86db1a551fb63b481c50b760b643f68d2e90c3218427085010bce17143fe8d4290c32184473cd4d0b821d7c0c18d43263e58ec262486183161ff64d581c50f5307643f8926715ca34bc5738d2683174c7cb1d87a91a5635846b8876903151ea60e285bb03b21fc43fa92a724ce2b946978d251a5236dc0c093c88e372c445728b0883b703f45b881db0ff9078e5ce89e12a2a1ea447b8bad181258ec5d541db8d62078c0ed4583837e27546a687a92a2a35dc3f8963b0b05078e07e8a710b821c6c0d1820b01fa078c615818318464c7cb1d8c21184a01dc36b88538dca3ae20f1c71b0346082c07e81bf030a214c1d28c7310c21fc48c481e311ce269cb1d8d7491cf21843fd8903132d214e38d81a3041603f442985f38eee3a5461a963b11d217ca44fc3a719b120de0df8c148e37076c491889f0416178c2f280fd139617040c18837074a05cc38d88b58e9a065cb46471b916a30546138c23180e14b438d48b5837e4aec45a489f8f56076c07e85c1113e2434591489fa672227c9828c2a913f4f54195875b037606540b7933902d205cc4738927124a227c01586a30d561aa46398a8f059a247a473c75f27aa0cac3ad81bb032a05bc99c816902e6239c1d28d1f18e5239e1d883c5059a0b3c47393df121e4894988897d12f630543a8802b123f171498f84711c4d24365658a41030606fc58f857b2c762c82473cc07116b23a468c489f94ba2a5c5428a77257e16e44c2471789862b9495f8716898734a46938d19098634aa441cfc926f626721e5cc2d079634ba420c9d51859152e2e7854a907f1d1c9b592bf076e3c045a241378d6204dc3fec5d50e1d1fb67ea81d88ecf0e9c65e45838ffa35ba2a7c0791d6915362a6854f2769106e1f289ab038a1da44204137826e)) (q (ReplayFast.packedGroup 6 0x1fcc19485792a96060494341338b821ddc037813306660bbc10381570d9d04ce1f28132830704140c18351197a1ddc1d885c50ebe02f403785cf0316067c0c785e505b2078c4d68cd283c72cb466981a78e9a067cad78fd30a5e455c977418fa63e58ecb9e84d303fe0edc34487a48317082c98f963b165a54341ea95792a9a3dda0c1c1050b82062c524835703062d920c5c0bf0eee0ec4099875f031617940c78cbc834b15cc0d5418f8b8a1ddc36d82d9150a34ac39a8648831717143af8777263e58ec2f384e1098a1b6c542818b0e6a0cfa099cc150db6301a082c0bd15dd03de0558b6e817f063c05f8133020a04cc0c780bf01ed04163d580ab17160d9c3f540f783c2291a05fc18f017a02fc09981a701ee069408241a797fa063a07bc18f017a03dc0d2c3a503c21dc207bc18f00de147c2e285e7027a078405e80f70ebe5e0405581e113a22e34bc481c70da25cd2099c18f015602f455940bf831e02ac0f080bd00de01b410587ab034a02fc0d397f114b22f241e18ba7026631fa0d3c18f29fe041605589e107be21245fa924b18122e8205fc7ab03c202f4105818f015658ec05f8a591d562f4205fc18f03c20c140c7806f00da02f40f087ab041606942e2931f2c76179c2708c1f0156278408280bf2fe22e9a05fc0ab182202fc0e38b9e817f15e40558c110afe16240e380bf149d06960558ac1147230647558abd2c762afa0c7c7ab034a2dc40c78cd9074a069a0eec579250d069e2e081bf064e31ca0c7cb71017a063c05e81a707620ab41d7831503ba078c5928b1f1622302447b9189107a499c3a141e3935607843538c3505e630220eec3b1075e078405e806f00da03cc0ee8b251a9a06145f095150a921f9c0d541dd8a3e171451280bd00de173c2e082e50ebe4c541798bf311721dfc38486a3096e12d42cf846f08e2077439e88e913ea346497792a522ad077669594ed0975069e1e588e9152d063e0f081250416069c0f1818e834f0784092820b024a07842f985828267140406f83df0fc604ca05ec7ab0179041605597f1174502f605e83af03ba01bc08280a1012a028c5ee94f9015624840d38b3d168e2d2435484f90cc6300cb0f41a7944a0824a7c80ab0b9e1d7c1e181a70a3215542f3858f0b2216b40f38c0911ee499cacc87a526d61b443a08bd709ae2db44a693eb0ad20c0c46b41e781562e1c5af8ce106ca1c541ed92f5234d069e3af80ab034e250c6048b8916c2240c1b28c98834f02ac5c38bc116be1b5c1b28950820b02f41d781dd020a079c5ee81a3034e2f920f3c0ab16fe02ac1e183df1092492c6048b74820b077405581e7040a2cfc491806f017a0ed40ee806d0daa04120f5c0ab16d5041608280ab16ed041627a810483cf171405e83af03ba02ac037806d2c76179c27081e703d60c145a98a59020a2f420f5d63b00de173c0e6923d2f420dfc02c811d189a0044ba341e7a63e58ec2e781970e9a00f4ba387b719125bca082c10502621f741e18bfe83bb02f40d2cb71026f175405a40d781562d0c5168b4a817b035c05580bd0f562dfa06bc0bd00de01b409b80d70142028ca7c87ab18d2359ca368d6e81af02f444f80bd031e035c10281370b7601bc3d581691a9a287c50e8a97259600f43b481c5076e06946b780dd03ba1fc49338eb30f4635dc3a081d6834b2a5cb1d8d771d66505a0c7c7ab1769035e09b85bb113e035a09bc7ab02e635ea06bc0d70f5635346b78a97185a071406e923081af035c3d58d4d185a4d5469740e981562de206bc06f0372065c037831f065622fa05fc41707be211c424884b109a21f492588690fc21dfc21e893102661a8c1f986eb01aa4a4426040bd80de05cc05f8a2529f2082405e83a507d6035c97d8469034a079a06bc20929f201bc05180a10eee01b406b86af0772246c07485e70b5a5b9c47b890124ce21acacc936b16b22e445cb8b930a9213e422140e982ae01ba06bc777015631cc4a087ec817b05a40b9831501ae22d405e40d7a9f2289497d81e7034a278c8a189f4817b1ddc1d8806f29f2028c9be8209012a028451283d3017a27c406b81570bce04dc074895912aa304c4a5413796aa04dc4a18ba318262e5209bcb9318262e8206bcbab175e28245d483f50a3213e488740bd87a61ddc1d882ad041201bc04494f9014602540508a25024a02ac2c583c5017a179c06b88f71812079c6a18d2701d21d1412d86e509a6246206bc0ab231220f49338743257e346205ec1bf0b8202ac3af877709c2146426180d70e2e063c2968909121e492c4389225181222e4b7381eb1406357435280bd026d02fea7f80be87d71d340cb82f906560d4c40084ba87732e3c5d58c05107d02fe03781b9017d0baebf883df25ea0baa1abc0ab0b821df205fc06f017e064c18f832b06ae1d341a9883109750d5e1e88356817f22d405f435782d201bc60580bf2e32064c01e80591db227041ab8c0911ee499c1dc8ae52b3227e44fa92ca8773021c0558e9515090d5e0f392cb140e02ac4b041e7940a02ac4af40bf86ae02fc07e8c1d26aa34aa07ecc2701562d3205fc35701fa02fc1dc875115ca48dc17540bf86ae4c7cb1d80be81fb0d5c07e81e706ae30749aa8d271d2a2e3a07ec3572c7603f21abc357182a02ac5a143cb951202ac5274357983a2e7498a8d18817f) (q (ReplayFast.packedGroup 6 0x78e05583270052041c0c985b5080a040c656938b0e8e0edc21d418d8052041c055818d0052041c2da80ab212a078c50589ff124a1764be884d312da22aa0f1c47d020e05c408d8029039a05ac1e281e2891f3f2c1f9939488fb041c0558029031a02ac5388029020e5f440818404887742542699470880b02ac1dc43ed94e20f160c982031c390bde2b785d51f5a1b5c278810328e20edc17b418d831a29c2014c0ab005232f20ecc9a125f505feb6496cc81af13f42788a0b26fe35a2014c029038a16d4055894902fe0f141f692fd01ae07620bfc949020e07140c985d30e9a0f140bf83c78a5e1cb4a7791790eb5035e3f8921524ce22b41e3972701ad0fb60e2817e87b7088c10e832e87971d5c991417f8b6a07640bf848e878f2b9454243c58b6a02acb618c4083ef175c28186632cf100a64a4836f020e02ac014821d0c1e5c1c4f18ad913b21cbc2c140299292041c1b785b501560f14014409584063a82014c23904064f4404a802907a207da014c02907da53bc0be42398326080c93785d307b64ac411c43c5840605cc7fe872f07964bec508903b27a22794500856f00da0f1c1e243e98e964cd2172c01729d5041e05581070e524adc1f4857705c90fa62ea83e90426496c2f743e987d202ac08387290aee4adc172c8af254e0b921f4c9cd0bdd041e08389c685cb50ec6564107820e252439491a9256e22bc95388ad0cde22ac2bb868d0e5e0b9498580ab07d23122083c1070e5210140558e371959041e08385d30156067c21d847d197910ee3a6852f29de0bec21d85458c5a151223ec5f30e521cbc09180ab19a61da495b88ad0cde48540e285b5015614b4bef890510e203541f9847d27ce333a083c4050e5250fc083423b8e5e1dac3b6858311c208ec8a045f38bde2524346926505c21ca495b88af254e22b433788ab0aee1cbc1f4c0ab195a334c0c48747120a0fa40d583f32dba33322f7c5ef0e5110ee397921b0e9a56bc2e594ef08760bec41d84070ce6325420d45ef815637bc65e458b802e4bba16cc5c105b116262738fae8b07048c79f457b80de570a2b8c06f2b79155e03795b887e30fc489b455582464d2a12dc0ab04b5154e13485ee8aa327ac59b454d824a26da2a5c1a12d2514f68288b12899b05cc91f44cb82464ba2262c12324f50cbe091832e876b048c1da43ad82460eb21d7c123075d130e3b587208983048c6d54259844209621dfc5d1077d11e62ae847889130fb470a446980461d921f7c3ef0995110e09187ba887b080cbd4441d824627ea20dc12313dd105e091955087d70ef460943dd82461e9a1edc197144108e6b838238878709c495e43b18ee621521d5c06f2b8d0e9e2d883dc860f1834183433f8ac23ba2199ce4d27ad0c7e13489368547244c470875a824701bc574812302e60f6c15180ab07d60f7a151c3db065602ac1d389ec84ff0f0c19f412386560eac1ed812301560e9c4f683df07d60c7c15182fb04fe0f543c5834c854702ac1518ab9262e2e32151c7690f4109fe195831f29de14bc1d583a700de067c3a6843b05f60ec413f878922f2084c4cd835311ae079415192c722c20cca1d8c32b0b9614bc3a694ef07620bec8bc883a87d7213c946967c87630cac2e6874d2b5e14bc3f9831f02da09fc3ca835307624b1a1edcb7106561d9c1ed8adf17dd0f6e19583a7197a0fac0e283db065605cc2da83ab18e6123c89388ad242a4eac53843eb87b605cc81d832719010fa62968905112e10c40d543db86560e9c65e85b5038a487c57743c58ed20f121e5ca1b142e4bea1e2c5030bae420445787410aa621a49cc43b99396334c7d68cd0876311b428996512936299a0fbc19303ee4cea1d2cd2d01562e621c2cc7301562d8a1bfc4ab039d0d5e61480ab169d0d462ca92e2869f01bc574433f87be211c1a7918924ce15fc2be922e867b041c5bf43338e9a56bc21d92ee865701bc3d643298aee2aca193c56f2abd0c1600b88e085f71cd425d42f38e4a0bea177c06f15c50bae28284ff1ab90b960558cac81b306fc06c42d98ec60b6216fc8910b0e122216cc1c51131096e12d8ab506b22ada12dc36106ce2e0210dc0ab199d079e3a6819706a5078e0558a70838f071c5ce41a797a202ac6bb418f97f60f8a0c5c75f067904ce1de8f1c820b5aac5d940e980be45ea06bcae51a4d02fe01a9564817b016c02f917e80df272c3d5806f020a02fc5ee8be507ca2482037c0d70f560414055806f00da02f40748b8b06ce4c32074c0bf020a0ebc05e818f17ca496c2f181050ebe086a05ec3af020a02ac05f80bd15822ad455896f5156e0e142a88abc81af1eac08280bf017a03a406b83a5031649940c740d7817a041405f806f01ae04cc0c7cb7317b904ce2e185cf034e21bc3f98b2c81d304cc08280ab017e02f4037806d01d20e940c5926516e62f545cd85731915062e055877116a503a60828bdd020a04cc03780f701d215cc1de806d07be211c4259267254e4dac2ab81aa81af02ac5a9820b16860ef406b963b05d5060e4c29598826702f45ec810585be2dc42ea870f017e04141d2813318e61aac3bb8bef040e566c1f286cd132504ce08283a518e60dd449141058306041405f81330eee02fc0c58333040e27720c5c7770e9a0ec42e080bf00de01b42e283e50a3e30541f481c5063e) (ReplayFast.packedGroup 6 0x207e156881e92fb0ab48db497b855a57ca145c2ad051525de15694be92db0ab48c74961855a49aa4afc2ad242525661568c4292ab0ab48cc48a991520e12478c2ad11e1213642683848d7b1af41c246bb8d760e124a6c2ad223d0b5e16b838485970b2c1c24235846a0e1211ec23d070909261568248858f0b1c1c243a987520e12162c2c507090b261648384859b0b341c242d185a20e1207ac0f507090b0e161838485770aec1c242c185820e1215fc2bf07090a7e14f8384857b0af41c242a185420e12076c0ed070908ce119838484870ab41214245855a0912120c2ad04810b8615682e081ff0ab407f42a9855a0aa2361c6c307091b063608384846f08dc1c2423f847e0e12364c2ad0d910ed615683b4875b0ab41d642dd85ba0e12077c0ef07090a7614e8384929747541c246c58d8a0e124a1cbd3015635e20edc66f03b503ce079838492834e4c03e920f0b92448249bd7a7099124be182892d91c21d6a419c1491065249e17c832e924b15a42b388d68f771eec8169037063240ba490d1c914e9247e13695468d371a6c308443b8e9a22d41aa4017802e10ea344c0170d1100ae00b802a9237005cbbd4107802e041a48cc017297105fe00b817e8477005c11d42a3802e0a8a488c0171661243e00b8b1c83bf005c0ef490d802e29fa485c017150523ee00b8a8088ef005c23b44e5802e1392234c01708d1075e00b81d684b3005c12c48f9802e546a479c0172ad511e600b8478877f005c1df48e7802e299a470c0172549025e00b80968833005c20c48d9802e4faa461c01726d910f600b843c901b005c40648bf802e5bb220ec017083922e600b92c48837005c20d408b802e022a248c017092122d600b88fa9143005c9cf489f802e47920cec0170339224600b88a08cf7005c33d4885802e3252441c01724f921ee00b922690e3005c479486f802e45ba433c01711b1218600b917090ab005c89a484d802e44ba308c0170c21210677886ef1de520fe2fe9660907b157c0dd44f7802e052407884f6907712e40a884b0900f0524a87417782ee05ec0258fca859f1e5416747ed862a245c0b187ed02ed20068c782da8ffb2b3c82c47f9997234bc3548d268fef308c0558b488fe710bc33f47ed83664aba3f5d0951ac635cc2768d7c86b71fac5ae835b171d1fae1b2835916b10b3e16783b48fcf1f8c7038e5b063638fa3f1c7e31c0638623f1c317063a391a3f0c7e11ea60c6c7a247e1862e0c747a447dd8c4e00e413a8433283e5d9a3ddc7bb21520c5c84f47bb863a0c6c84d47b79ee233323d3c28315b91e9683b82b31e651e867088e130b5513ce81f907306324132274c7a50f421e9c27484f31b291e9e55687a5954e1e9427884f515411e965538a9f0a1236423d0cd99125a13fc6c9478b8ace117424f845e87d3005c1f492268efb0014809477b8e9a0f42043c027002a008c00e892b2e0e021a3b9d2f92d9d1dc64d980ab12991da67e383848ecf17d4a5947658b26527a3a8c0170442512a3a2c9c716d51c1690b95f50e0a1e723a1ced3210a09cc815474184223a1239bc47d0ffd1c963af8e008e4310cc77e47179786177216dc2db1e560e12387d52717d91bce3b7872d29de1e7490d941c8db711242b6466784de199a06bc0d70dab1ac427386cd96562f32358cd6b01562f1206bc4f101ae13f40558bc08d4f13c427e8cde880f172c39b8dff080e18f2352c5cb2c0d1a2611094628c9303ac2388f648c1b2da462445f380522ba22f7c1590bca14aa2ecc8851e06480c76245d79b022f9a2eac31b1f4d15360028fbc891f074414e929c88fb19bc90a97df2d4a24121ecc1bf278e52221c8c4e70b121b5c46d86f2844f13e4331822682370e4408d851724e9078e1ec81e2887716842cd946f192910168e380492bb64a3a1f6c57d10cd0f664df854d1b1e13ec6ca43cb93860aaa1ced28b122d00ae8b791e500560e7418483d8878b023ca0943b9831248ca193c163065d0c461e597cc85ef00a405a42eb95ca5004485421b89b2136c2138e9e83c729cc53c4025a4b225fa010c02500320044010817e831b13c42848a5282ff59dcaee406b80d61322097c01b1bc5041e2e6967e80cb048c8ef4029825e00a44a480652e4e13fc06e832711590196032812f129202ac97e8cce805304bc0838029015625240b8831102d626cc0e683ec825f11f478b821b08fa0194014847b130625240bf914b0ade02ac66b8509025d05fe0558cd108f6260c23e8125005216d40bf8cad0e8e0bdc66b417f81564bb408183b880cb00a40c6806502fe078c05582eb0b6a177445680ab199e252406e83278e5a123a0f1c52f08da563c4a4417f82fe02ac66680ab19a64dc4667417f815606340328029020e25242e6876f039a05fc23d89830b6a0c9c0c9812f13b64bb49c586d1076e51c43a38cac825f16d42ed88b70fca040c0978fc70e12458a097c0ab025e31ca0bfc5d52e250196014818d024a02ac0bf89490ede16d42ee88ab10fa07342e985d50a52078c3a7846300ca282c4ff84d32b21019601481cd12921dbc2e9874f0b9616d42ee88ad0236041c0c980ab0dca134c80a94ef07e6012c0b581b9278a3c1c6678471120e12640158479167601948be41e38baa06340928529015605fc01481070326174c37284d31d1e078c3a683cd1531)))) (q (q (ReplayFast.packedGroup 6 0x410416990450dd6272a169c5fb208e1adc8208917059e410c42e87bb0d0e187418a84cf05a63e0432c84f309061ad446888c7104a199c75e9545204119660378145127d0b4e167904305a64084aa28ebd04f202e409386591b9a1efc3e09169114a1aca32cc1a306ce27bc16e8a94899f17ec35b904110ba1eec48b82cf208601bc37884f3099e11ec242896f207a3e0432c88230f861bb42f78fa48ddb10bc2298ebd04f25d1232cc96f2a763e02267c91700de17ec167885d0f761adc82090430de213cc26780b90d0e411c30e83150cb21bb2267d043005e00dc75e903d02ae551422990210a5209bc32184cf147a3e02376c0b910651ade48b82cf10ba1eec2fd9043208e01bc3f183150dda1f2446a90450d6e1f4246ac0b90d0e54c441188291032216446a91c5207a18b422892c32042247c75e828d29ae0c423e8c0b90fa240f401b883381ca049449f8f81024e20ca49fc4cf2f7e29a23e8c62d08a223ac16e828d0a523af4267802f1f02049c07247c98bf6245c16790430dda21743dd80b901aa13cc49f86b701ca00bc01b8ebd207a0a342f4c62d0bd11ade2fd8917059e410c376885d0f7602e434390470c3a19663e487d122d2235432c89410d6d28968b28610927f049409681291d7a3e947c0828d00b2532a376c47b090a1bb242ec2bd122d20ce7d28a091d791bb6241903d1d9a13ca2fdc917063a0c5c24a85fb139607a415e909e83d3284448b82cf03d20c5c18e806f10663b7c376813f10b91bb67c58a2502ae434449f86ed04ce4354aa2907a944b28247f2485d90ba259e13282e690670b3c41981e88d671964359894186de2502419c27310b917ee48b82cd092b0c7418b8917144a010c2f68f8b0fc60ed41d6876f143e07a4158909f0f2e03141c389671462073c41985ab092a43548678edf0bf643424e6c5cb1399289618b831d14220ad450f90d29443288418e83171c91288670d83191c0928463f08a10943f0b3c48b4a1d9cba0c6c70440e980b203a250dc3a90655285e6568bef262a336213fc0ab04fd02be21780ae94233c9c18c8f32873710cc01b8619073528260dc8212873712041cd4a07aa421c3a13fc27f167d27be4f78afa940b2a943f345d59fde17547ee49e182460e0c0b3830a930b4454831831b219913fe27f8a930a0233d227fc4ff09fa2a524c1c9831ae613d454949838a1213c454847eb8fd602ac151496980de1fac13f896919ea30cc2758c3a92d301bc4c1896909da30c24c1c50309e230ba4b4c06f187209fc6b942efa14a43cc1598f4e84ff09fc17749418eee0eba346c16b099111362bb93428837048c3a243e9806208a21aecd4901562e9212dc25b15762e0c1ae8b8e85530aa40e688fa87cb0ec415243018c6a20fa151c2a3179a13b45dd42a38a0613c45dc423b8df6538c2ef413b809204ea0ecc6d7179904ee0ec813b0a3a08ec180872f05462554052922a85471474180872f043a0a8c85c863504890c064cd844d048108ee28e85cd043a174c36280f313c2192457a859f08de230c1f482c7129507661f287ac827708ec10e85cd02761b1407982a315e20b1c3ce82dd2bb504ee11d85cd043a07641518985027611c407584b8827704ec2e688c3060212e425a85a7028a230c0ac81f886030eb40e697aa8277173409d42a38b9a048c397813b8f3a323c3b28af10276053c07588c303f1076611d94ef043a18d435c878d0f0e260c12288e10b1607642d384710602132404b810f08360a8c3464301843a260c31a82450d722384180892e8d1b0f4447d41d98b9a174c0ec85ab03960724264458b8a6624ba0ecc1d9299d106e20d842b0a9508ee2e991910a5e25a42e487ad047611c4075810b03965b4c2d587870c92281415d423ba32225a43d6863b043a174c461858b1412281c4cd89550d1a2504190823b0986132c42a86b9141710ac4ff4a078e5a172436280f3140e2bd426591c694131cb42e4863b043a127c5028a07238e048c26589ed002e1d6a503c01b04662604a534a058a5e124cac7849f043a174c4cd89550996250411d458b843a464431d858b13360b741234a038bfe11bc4504a0188de27fe470917c93f7196c30849f9843a1324473804d096527de30c8437078527d62af82a493e7131414e88b493df0da463349ed8e921d2c442884d0f39250648387350a5e067c17d801728de106a156c2ad128120ce156883290030ab440049e5855a497a41fc2ad23cd123e156883e870b123c1c246a58d4a0e124f0ce2d07091a263448384805700ac1c2491b92360e12010c021070905fe0bf838486ff0ab41bf49dd855a4b024edc2ad15a12446488838493b30ab45944547855a151a266c2ad0999275615693928d5f0ab435749d3855a4b2223bc4770709268e4d1838487830f041c2425984b20e1247cc8f907092746b11838491e723cc1c2499d855a26720d8c2ad0361273615692ce8a7b0ab429e49c7855a36d24e1c2ad2f4927061569098937f0ab480b42a5855a0a924dbc2ad1b8526b68b3838480270ab400949a7855a4a4a4aec95d070926861568b6687f70ab41fd47b1855a1ec22f6c2ad0bd9267e156907485d30ab417441cf855a073a4cdc2ad2689110e1568442932f4f9c1c24993855a36ba4c8c2ad21952626156942a930b0ab4a3e4983855a577a4bfc2ad2bed) (ReplayFast.packedGroup 6 0xacc85183332141137e7e88f4d1e7a0ccc4b0447f9fa23d4486e845716ae437419990eb0c320fec21b826504f6420c06fc6430cd610dc46288c910ae1f1433680df14f50b56105836c8107441c04190fc80d701642644001933e14bc16b919100020b542cf858f0972338423f806b050e5952035c04909be14bc16b919100020b542cf858f0972338423f821d0a6205640358ee700fe0b9c15d823704f61e62035c21d0a4a22f4035452584f60b9a26fc52f05ae464400082d50b3e163c25c8ce108fe137c292815702b2012429844df89be14bc16b919100020b54144859f0b1e12e4670847f0a320b9a26fc52f05ae464400082d50b3e163c25c8ce108fe165c2ad855d0abe14ac291880309be283c2ae82d70a5e464416a80010b3e163c25c8ce108fe14ac0ac8a15107a1d6c3d6850d8e5e05ea23fc8fd1b8a372423f8dc687b70a2417042d585961574468981510b5092e0a6807e80030004514852f0a6a012412583db0596234413d828904ca0b54514852f05ae4644286814d23e2068c23d8e611b4e39a470f8053125914c6297853507b720f40bc424b8aba000410e82cb11a209ec2ad855f0b2e28a4024824b07b601ac401807e80d7168c2cf806a87b709ec14482cb0ab6157429889770cb5092e2ae855f059625fc19088d104f60d4c14482d5009218d416b85a30b42167c297855b0b1e385c1d095030a62196c47893e900fe05649b340018a5e14d4125800080d7034c035428b937e0b22125c049064205f2000c0011cb23914125841b058e0c64c0a8e90849739bc000c00104f60ddc16b824b0ca23392000c52f0a6a01244c9828b133e0f6c6de82bb0a5e0b5c8c880010b3e163c25c8a110172387c6d38e611432221c7254a1985ae10dc7348e73141f0a2456b43db851615742af83530b3e163c29782d72322267c25c8e1f1c86392cc0a83351b7a398473b8da7090a0c646988cff086e0f6c734428b8b3e163c29782d72322267c25c828706ee283c145824a941f115c1438a190a5e0b5c8c882bb000228441fa855d0abe0d4c5074a198a5e0b5c8c88e60941f392c7218e1f14320cd45074a1996be2eac1af8b9293ef2af40558b1e933f0b24509855d302a1d6a3ccc55b0aba1e62199c12313360b1a16bc2d7009a14bc29a83331327048c0be49458c76267a199c333065a0b5c29a91f886670b5c4a2852f0ab60ccc737494585ae15744a2921912a9251635182d70aba0b244a2875a8e3302ac5e442d78e32264c11f82330642012409182d7085e087416482bb059600044fb8a19142239ba50cc52f0a6a156c3288dd92a8a0b9cac6845b02b24ce40bc4a118aba157c1a98e611c96390c6de8e1f0c3e02e424283351432283e0558d2693ef156c22c845d02ae1c644c9823305cd0f6e31783da9327157438c832d0eb61c6419680490aba18bc90c82448f33196c6ec43cd8b4616842998535073e0e841e6830e8e33156c38c845d08b6264c14482c71bd605641734719807e0a1c123855d0f310b5e4fb82d70a3a167c2ad858f0e3212e45078a2908b9283e14482e28e3327dc38c82d713ee14742ad845d14070a1c17149f78b3e163c16482cb09710b5e2cf855b0b1e12c4259845b08b20a2c16b49ef89fa142452847e194221f8479449cda0723814169499d922e2732257c4af237626743658787240d12be3c984af300126668a589992291279e26c84db084e1b824e6c32f0e8926664e788f092df1bc4377910a92c343741598f4a925b10dc336803330250636496818d09ea2f324a0c53502c220b249fccf50d5a338a494d12d1252230a496c18d14a901ae2af855b0a6a01aa492c27921b9247e59c8f0c922313a46fa48d58f0e2672468c635009209120f5c1eb17051cde0df8737291115061b58540917f16c4bca4097a4de272404b46b38ee222fa307c60f0d65231e2fb8a028b171dc42c547cd855e1f32460c561124922963b8892c90bb0c547194833824a279a412c69b16e10e7618a839c8fc700cc4fb47d184de283a3e4c4e31331101e35f84068c3b087c30e44838442120a1c2c3a907091f0e11187010c2111de297847681f303e420d44798d8224421f7c55b07dd110e2b1847887b70f6c22147b9aaf6272a3a7cbbf0156359a376c06f122e05ec0b194aa8d6f09ac3dc46b5800239bc1588e0a825f452409789788d67220c489469b81562f6a346c1710d19199e36284b48cb30a3409f82e68c3b030403184c88bf7227c1d044cf839a0eb2241c64b0d350ed64e689c0855b0ab48f8437f84223eda068c917075a0b4c18c85fb122e01bc18a848301a2496c154c2f704b5034648b806f0426056448b806f04260ed418a817b0ede17ec1698319090607343a785cb1c460dfc3f182a90f2a1e940a1903712da0dec97080d08553245c237879506321dc43d284b5028640dc025837b0551120e1078fb686ff1f8c48b831500860ed44b083ad02f65c943b7837f1edd0b4e2fd82d3099e054c7d242d38c3a17ec24184f31d7a0b4c48b8315076a0eb43b786590b9a287c1568f3b131212da32cc91700de47c4508812d1182295452884fd14ad187650f85fb1f4a053448b82d3076a3cec3cb82d3122e0eb41da876f0fc60dec1f2c38707c9120e24184cf80fe0b4a241c5fb02b23e92169c91705a60b3450842d38bf6245c16790430d6e)) (q (ReplayFast.packedGroup 6 0x15243d140058f2203ec25d8123016a0bdc20d947b0242251c60a4001800a1e543c480fb02460eb403e800101a2090403f814304064bb415440d18ba6048c0a682ac800301f426785d3075a1e243cb879101a200041f240d186f60e042e9841b02461f9c1d8895f0332080203ec00500de08440a687950f121e5c3c880fb024601f42978547075a048c3ad84bb0ac61d241f28f2f01a101f60378005042205341d687950f121e5c3c880fb02461d6c25d83d70aba158c3a483e51e5e01f4068c0d1048101f6091804903d23d04b16817c800b08e403e8123129a00140f482a680fb01f411c87890f2e00146ef8de1020901f611c82b10f2a0eb415e823905621e547eb80f9075a1e243cb8791083601f41f28dfd0636379a15ec3811fad03e61d68239056a08943ca879101f1090e05093d50eb508e611c87950f121e5c3c8841b0246407c6fc8df71f660c6c7f182431d0a4484386895923fa0eb2121c381075908e63ca87970f223fb480f81231336106c18c8fe30092058c33241f980a6205422741e99c46133490741e3916615fc1f641d999aa00a45b841c7838e071441b41c7838e2d120e7c2691dd5063631691f4829f0584a5b410587ca0eb207dc7590e9e03ec082832b0f2a1e5c3c4814f07060e041d48165031a15940e781b31d0906360918176829f05940918b35032e05da082c06f0f5a03ec082867d0eae1d643a781e302461e543cb8789029e0ea40c6928b25865b1a0c6c3a90dbe272c33e867302461dc403785d305ee15b40b195f5251605dc30382390dc2248c0c685ab067e07e490582cd03b210a443284750d1a2dec4f88bc3279e2dc20ecc9231396106c03787eb0a521ee459d935a831b063421691b503e20f120c6c1cb0b4e10a418380430136012cb6581bb03de4aa20a7c67d029e048c0b18177130201fa0a7c3ad07060e044e5841b0246058c0c681770b3217442eb81e912d24f8c0a787a11caa0e8c746418d875a0de41c18381024601bc0b181cf02ee3cb43a093e302b20d3c3db8503048503ee082867d0ce61d5c3ac874f03c6048c3b8841b0fce0fec0ec832b0f2a1e5c3c484c313960c1407d83ad031a133c1c3837d01a23f441bf82ac831b1dc403785ab09ca1a7c23989eb0a46270412140fb82460cac20d83a9031a0bdc16289f1057a0f4407d42bd88360fec1fa82d3062e0f4415e42c585060d4a15ec9f120d106361fd954b07a606320ecc759024601bc0ec81990f2e1eb20ecc7590e9e01bc0ec81b3041d07662ea841a820b1d643a7841b0246221c1d78797020a15940af81991c6a065c274830b031b0c34a3d83f505a60c5c83441058e9e1d6444386df075e1d5c0f1841b024601bc082818d07f6125418881bb087a08420c6c1050e9e1d6444386df075e1e243cb82cf03c6048c0ec818c83d3106c03782111bfa378418e8de883b3106c1ea8a071c1e394418e8e80831b57d4300867f0c0e1d5c18883c722f2112c90792410e1a1dd2082c74f0eb2221c36f81e30eae0ebc3cb8789076a272c3bb83ad059e106c091806f0ba60bdc24a84d10cfe0f1c81d920f12460c44be3932922f2112c0c6935b03d257d438686070cce1dd40f78b3b03b204145e187172e2222ac1b2926716b62b6c5b041e9859e1dc49f986110d0207a416295e9223907a620d84f3059e1f8415e87bb03d202e4874848521dd1b7e20d81231409134620d81230c0251bcafa87e6892b05dc0bd8535078e5f321dac8eb0c960ebc09183b50b4616740b08e35092a134427483c72f8e07c492044e983265a1a268c41b12a613440d985d489a305842ce85a3075e0eb420d812300de0f1c8bc844b26525f1c92094b70cce080c17b84e913e20d6c87144958b46048c4f08c85032e4ca436f43b5824612540b183b51c6912563b8841b0fce4fcc1fd8a24876b2a94afa928b0c0e065c26841998332064c71a41cf824601f438681cf29dd0e8e18e82b11c790dfe3b883a31fa205841da84f71c69034620d87bb07f61f9c091877100de03441fa84950f4a0dfc27b83b48eeb12d422d85610842520a268c6df0ba213442d54485806e187c24288d28e9f1e6c16343fb94420fea2eac5d507ea3edc18b8a2105a50fee50e8e40861b0f4ca3d80fa83c71e643a7862d0c5618bc2fc81230cee200c0f195f512a5078e1d783ad059a106c091806f061a10f44d6852b03c626141fd947a887b1dc421e8a070ee9221e1708a1a8f3301bc3cc874f110e0f5433c823905cd221e1e8880380de1e663d686792a2113de0a684f68eeb01bc13f8cd516e204845f7474f824601bc0bd862d29de1eb2357c5110dc90e463af86a9072106360c680ab13050fd618e83191399090e71d83f5056a090a06fc43701bd0fd67988f6905623d0a067c0cf23090f961bd838107c90b7e06e85bf119e519c1fa82de80d301a403397b12be1165e01889712a0d157e8a287048a6325cc05586ae834f069c276874e89bf241cb36911d05b511fe3b78990879b0f3455244578f0a1dd2189c03106250fee17b89f0843343647a590df21ba086483e433380f21c7a177c2711f4109e64aa84b484df09bc13c8eba848740d41598f3084833f44177847f04822d5c22b8f4b05664282120c47f1fa20ccc12082b320f2428413d83fa84833cd413d8f4b0246090c5178240866711fc4078fd109be) (q (ReplayFast.packedGroup 6 0x32c05a40c18002004c16d80c1016b00bc4ea403b8af6084a01cc00112ca08b4883808521f9004e00080b51f2a417401780131dea00ec10a82bf216646844119197103204248808241211e052cae7910708a6437430d90fd04ea00e4761424180022b4ca9541098002004c77a80b5042a0afc8598f95234220a4422896b0212441a10ac0010da2004c77a80b51f2a090410a826505020a3488097ad211e16dc340868b0619085600080131dea02d47ca905d005e47c4174824108f643f4132828121ba00e4313908f2a56559440b83150b0a215c386853707f9004e00080b51f2a41740178031042a0b8c00991f104ca11ec13482d305d2441c87e861b0c8210dc3aa866c85a700041328283211e54ac40b880b10ae021487e862707fa010c117853719b509a60008f950da200bc88096bf025612fc54880ab14a5085600082bf216602ec8d08823104e465c3ec8965220e085411690fd010a4404129c4bf119908560008252819b00bc03f40b580023e5482e8f5d05b602d40668ef5024e05760178922819b0334084c02f051a0b9a066c02f12ce000406690fd220e41747ae802f02123bd40938051086e01fcba84109805e042414082e6825f00bc1734109800241748838f5d006a00bc847952b102e202c03f9350819b000482e91070c363d7401a80b7005e437413a80cd1dea049c028891d025e020421781091cbe4432097c00120ba437413a8f5d006a08543df87c10f5e202c0ae9767062a47e4ab041098002049c86e8035016e00bc34288110f9e3fe42f7807f24210336000905d005e010422995cf211e559472f9560816b00041108f951eba02dc368802f220204a425f80b51dea033488397ad073643f402090dd04ea047c847828101cb04bc53240cd800202d477a8f951eba440409480b71062039484740b580023e548808f5d025202dc05a9107000244047378e71019a09941348add211d03360008f951cde39c408f87a7211d02d630d86410dde09dc21c8a2a805f000419580b5220e0c5c7ca82ed1dea0144092830b02b2440418d8f5d08725d143df87d3016e042400082ed1dea0c5c7ca831b1eba0cac05a91070616056488084392e8a1f1c451802f20ba186c16d84bd097e442c8bb863f0cd502d6000802f20ba033477a80b504a709cc86e40b5800202d418b831b005e033477a862d21fa184c7ae905d006a3e5419481f9886a1204a7e9744819b0004017905d062e3e5418d8f5d016e04940ab88312202423c066910b01cb2b4c08f40cd80020c5c7ca8831211e015c0ab9101016a18b414690fd06363d74017905d006a04943b384bd090202dc08487d50f960b8407240b580020c6c01782db1cde39c43d3908f016a09940668a8b2215033600083171f2a0c6c7ae80b7024a033205ac00105a6000418b8f951ce239bc3d3908f005e417418d8f5d016e049413480b52216033608f8328816b0004017905d1ce239bc3d3908f04d20c6c7ae83171f2a23ac21797450eb21f04886956110162aaa024c057019900be00082ed1dea0c6c7ae81250092423c017863b0c5e43f493c910680930cac13d860c805f0cfc000831b1eba0bb477a802f062e3e54028804906560494122981504920a2488683150642437488390c7016a190c30b83350dfa43f412981f9102e10bc45391cb2321047e02b811e867f0b74306832b80020b4c000832b220e099419f908f04da437219fc0011cde39c456e432b80022492194cb0322010c6e0008afe863318ac3e1431780022c12188c0ab176d0c3614290b285a70b4c77a430b80023fe2176c00105a7054c7fc42cfaa922bb48b942cd80021c5488242c7800215842e88e672fba1542162c0011c1639846ea8e7324a6387a15ec0011fed0ac60008eae855b00041b640c38002030a154c00113390a8e3ad84bb0e0509fe00097fc84df11bc41d4095812a3b1c1378ecb1d7d09be13b893c84b71404537406b80760304035424182920b8a09dc20f0276084a11cc5610caa21c20f4c6010bf222144a541c787b60b2a0d4c6790c790666486803d051d041634a86c880df01fc03785212f5d01be03f85c32cda1b3c0828143300220fcbc4806f0245041636785c32cda01bc2e7878d2a72012c08281430246266420784970d72279a091c6e50db2048626980ab0f71041625689d281f703ec77d910f086e444a07dc0fb1df210e488840fb886a1c8207cc2fd0991037e3c989d881a34f5c98f9190816b186406f40959d8e09d4137407d9ed23d9c3758f6a800b3dec7bf86eb1ef90006195800516e20004491807d0169000606880f9032602ac00082cd058e0ea43ca879101f6106c10189cb069e27c425d83d1012a07fc4f081450226261457686a681f301bc57480f902461c7207cc0ab0f2203ec09180f90976096a07cc0ab00020b343ca87970f2203ec037832901560f8c425884f254e4a342ed85df0b62138407c8ce1265a2f2c278894281f3138407c81211d06041455e412182424a641518bbc82431a9c5e341059d062edc0d4924c81f3138428184eb179e3a0c5e340d184fe00041d4879101f6106c0e384bb000a03445ce400580020ea4055800481a30bb45c7407d815600041d489f100fa2df205ac00107521e4407d841b00de0d741de84bb074a0d6492a8ae480fb4f3c1ef857d108e213c933928d2d9e) (ReplayFast.packedGroup 6 0x458b404580025eb201dc0011f5100e60008fe6806b00046f54031885615b4033865a805f1bc4001401380021b1416d8013006200043b8891b01ea05f4396802f129500c639780010d8a0b6c079894b0ed21db43b587710b0612ec18282e6805f1db42cd817d23fe101c0ca8a0b1109009e00083b7073251ea009c7ab0002058401385350eee11ec36282db01e603b400d8163253a004c2e988c702be130c0178a09042605a417382f703d60c1442e828f1b5a21ea017c00102c6130c0b080270a6a174c463929d02be006c36282db01ea03b407985cd13925264233877b07a211b499482e7060a066412b95cf114221ec0dd84df1ec5004e000821102320f54718870f1f9e3eac8018f770d0e02ec14c400d8c3609ac8fb40098be627c2001c00302b9001e01a9350800700040068f9500063bd432c8007220d000e0008003221600347ca80391eba04b4be49100800f00040068f950072000c88580070282595414382da800f00040068f9500b2001c84786430026000c88580cd00723d748808ff9003e43dc017905d05b600d49a895191012204c1b791c90fde228c86e833700d61f44018800921fa0bc402090c70ea20bf43a2402f805e00ea006c001019a00e47ae8007211e00bc02b81271dea003401dc28705cd00360008f5d005e417416d8035001a0b9c146910721ba02d440491c90fa24cf487b8331066a431c1c583d08073000418580391dea03340008007211e437413680530006442c51890b30592417401d9107008a3e5400f90f7066e093440b880b07d208b418a95610b0a43f42a1870c808b0004513812b21fa0214880403b92ca0944404403980020c2c001910b146242cc003908f005e0334164905d001a0b9c146910721ba190c30d803921ee007c7ca8821062a16140dc92008073000486e905d00720cdc7ca824f00d654ca01cc00120ba4374133833710420a4cab0858506de485a018c61b08661f742808668801b000456940078002000c885802f2a8a3bd406680070a4a00347ca81271eba3fe400080032216551477a802f0a4a00347ca805120ba5c0c883861b05ce099401882130346165c2178437162a14aa018c4e10ae1003600086571d3a283416d40078002000c88595451dea195c0178e6f1ce24404096812b1eba3e547fc8acd00c6467475294cd220e10e400385e32d61001e0009101005e084c4e589b90a125c4c0558bba800700bc0038031000609ec17140038002423c018802f05c6000401d80391dea00348808013000e0a248839129087201147ca85b7023e17ac00183c2808b0004006910100723bd40038289220e10e401d80451b3e3d72022c0010062001c01d80391dea003488082892252441c3f190fd009a17b201dc00100723bd4018800d2202001c096812b1eba3e5402285ec807300c4003802f140500c6000800d2202004c003802f1cde39c401d8f5d009200e40968ef51ff20aec0188287007e007c85995e721ba43dc34580b9036e0a5c6c18823211e2064a9e40398002001c01c8ef5002600bc1438a6080730004041908f0002001c15d80392165020e0098007005e09ec5304049800200ec7ae800d2202004c00386d1005e3e5405b84bf0252012484780831dea0144bb482bb2165020e10e803f04fa039201dc2c9000d0036003800d019a0aea006c00109c2004c00390b3061604bc143828904f63bd4883908f14da00e4aa3881d1146003401d90fd0c3210dc335403b800e00bc026863b1336473c0b9803a801b000400390b3025e0a1c77a827b211e004caa3881b0f8a205c8d68039051229b4185868b005e11ec041899b09423d7405c829b0182007c7ca8127001a37340f081a305a903060008007064256da01cc0010026001c164860901723d72003c007002709940974007802600c406680068063000432386410061001e00080391eba001c009905d0182441c752908f0212205c4058839045a55848f090fc8213000486e801302964172060c001002600e416d80cb01823bd4003905d005e39bc738861b12ca202440991c9114619ac217843721fa0424295849d09260854114918b079508a600081ef1ff1085600080cb005e262cb22804f2a3a423a084c215000d00e600080c11dea001c009905d019a00e415f8809102642cc4518921211e3a94883861b0c820424335421589c215ea084c001005e10dca5a90fc818300040098659220e00bc03f800120ba186c00990dd00d600bc115880923920b9c140908f12420d1432f90b2800f0004009905d21ba001c13a82670063441c752908e800f000400980311dea016482e802f007a0304883800710120a3405682e308aa290a003c0010182441c0188ef5007a004c86e806b00b2001c3a88745007a004c0178169051a579a003c00122d24724009802f21663a94146908f05c6001a060c001002600c477a90dd00d6440482e861b0c821bbc6eb800120ba08ac1178035136e3d72035c00100b216143b8803d02c61d4403582da816b000482e822d26a208a487e91072a3e5582018c001002641740368031016a0304752908f21ba185432381090c4e189487e910d042a08a418a91fb0b090856000905d002620248e4814b868a2c02084c001131e0cdc58040c18002440436891072f5a186c29c40b58002440405a8f5d025a057205ac0c10026))))) (q (q (q (ReplayFast.packedGroup 6 0xabc1ce4067895a0a941708067082618cc25483830bb6157c8a581230706088434a8105054e207c22f878d2626158c90c4067895218cc1c1841312460b8c20d955500ce20b4110869508bd0a96196859d0b4618cc25684a90706148c35c82a50025148e2098633065a272c082883f075a14dc37785230cf719f4170455f9396540c0a18013230220fcb4f855f05c10cb631984ad0806091412482890f160cb490c45338256049c12743838b42166c1c140678bb6019c416445f8ab614cc33d845e895b104c31988f130021b2c93b93d70d260eb49fe89cb0f5619b2209c633095a104cc0089c712fa25ec3c98885121e08c44e986410b9e0b1a22ec45d0af919b635386d48cd71d6423f46698b9a0d12298c71912e50e1e3d58530870716a446a437d870e0df421b8296869f0b4c1a784370705199628f87ab300111fe2e6847f0689197e3b787ac8cb30ac415e843706c9190e1bd87e3073119064e5814d02920ac430686430006054404186f1057a284c320464393fa190601d8273007118fe0c9862e88672bec58f86a916490d36041836508660af2013c321069a009a317c9c9126d18960a4813f02ae054c16e80c10106262410d80cc8c331b3c068461788be15f230ac0930af9182616584b48bf70aac16d45f38a6a242a1a1c4210af907fe1a181fe89ff13fc6b58a8f0a1235b2248c29f053a12422f7cc2501562d2a2f6cbc7015635b22f5cbf7199d17860a482da8bbf05bc26442ef840a179a0bfc06502fd0b7e27d82de84ef536413b82ee82d705ac2e4868d1236468a2edc99b05ae130441645d78e9a0be445a88d685af14bc16b91908bab028c2be45b98f924bfc375888c86a7220c25d432386460d4a2dbc5490b2f11842be458b814e15f2226d31f0af90ff623683bba7fa15f207bc0f719790e4e354800285e70eec22642598b0a0be41c982f307fa09622c2c9f324c515fe2b985b9134515f65a88ccc87934ef41e4872489ef08b4239c5e50561031689080c505ae13da083c76f29de012c39685cb0e9a1c9c3ad84730ce6041a2bdc55b118107563f881d48ae32eb427a8bb2861f065c0c8830e8acb0534041404982b201222afc3ad0a6e0334377867d0a45157605d91b92d7d0c46b5084fd0a060c422a8d17705b50c067b9882c83d3087418086e51376256c42a4001800207a22a4c0011591048e0008122879b00041e64219800208622a3c00115a914e6000891e8a6f000436c452b80022c2a292c0010abd148e0008b1a89ef000435a44f380022b12275c00112dd13a60008b2e89bf000456144d180022a72267c0010bf5133600089ec8987000457c437180020dc2257c001132d129e000894a89370004400449580022b1a242c0010e0911ce00086f288cf0004551445580021fb2227c0011081112e00087fc887b0004586442d80021a9220ec0010c2900ae000802a820f00040834021800200820bfc00102fd106e0008af6880f000464743fd800223ca1fdc00127ed0fd600092d487db00047b143e980024aba1f2c00112b90f7e0008e3087a7000448b43d18002601a1e3c00122890f0e00089e8876b0004b3b43b1800237721d7c00121910eb6000903087530004a5243a580024b721d1c00110c10e860008f36873f0004812439d800238321cdc0011b7d0e660008f5a870f00047354383800239a21c0c0011ced0dfe000908686fb0004731437b80023d5a1bcc0011f1d0db600090ac86cb00047f9435d800243ea1acc00121110d3e0008e60868b00043ce433f80023e42198c00122050cae0008ef686530004884431b80023d7a18bc0011ff50c360008e0a8617000482f43098002415a16dc00105b50c1e0008ec085ef000471442f180024312176c0011ccd0ba60008e6485cb000487a42d580023fc2169c0011b4d0a6e0008e4a853300046f64297800236a2149c001073d09d60008eec84d7000477942698002436a128c0012115093e0008f58849b000474c424180023c6a117c00120b108b60008ef0845300047c2421580023efa0efc00121b106660008f9282bb00047c1414b80023c320a0c001074104be0008398823f00048574119800242c2084c0011f1903c60008f7481d700047a540b580023b82035c00121ad015e35580028027021439783270002004c075805700d60dcc0914057802601fc042804b002603ac03384c100ae1e1c416849f092e1dc435c85cd01e2526c46c80bb03be132420e81cb016903c60008013024603ae3b88013010a015c25694ef0f0e1cbc26085cd2cd603ac27b89d481d71afc35c80eb1386162c17140e5800243fa066c7eb13950306107804880af000416d80130496000402b40bb88da5b6a05ac00128f60f4c58c408593961eac000806b0026021405a903102b22c5a05ac001010a0b6c3c386b90026019c035877109c202d4236949b06e63f0402582e513cd02d60008013024602160008745010a1dbc3b5878510b902160008085002601ac0a88a9d0b9a17840178ac2810b126c25386bf00d61d143b880130292053404285d129365344473855b02c212ba042c4a70ee2021405a87eb010502d600084ad094e1e1c3c680eb01e226a422d8855084a0c1c1ce4085895a129c07580f101061fac4d4845b10aa47b418484c2810700047fa406b80fe004a033c001164d015e7ed80128093) (ReplayFast.packedGroup 6 0x567cae881390935030e2be831109f21ac203ec07d01aa07cc3c980c303e600cc0ab8a0283e71e4c03e80d508ce00cc14382e080fb173403e819923e1076e0a6877c83330524019407d80fe01f42e385cb0b9a16b42c889cb03322ebc5d58bb128621ab445688b110ea237c246848b0dee11942be86d127fe2eb20ccc1991396171c2e585cd127e1ab467089cb0b9a16b42b780292862501c8ad88ad0fee161c43a93ee80fb01fc03e81a7829a0544041407d8b8e173403e893f0333069c3c981591ed101f64e585cb0b9a01f467081990d5a069e3c98f2080fb15bc12080ab00fa17345ba407d8b5a177445888df0d5a56cc11d86d10cba1e4c0ac807c833305641274177961e1d6a0aec3d705f20f520a5c1f503e64c1a08dc5bb29120f643ff80d503b503ee28a857c81e3082449140df80f2551a06bc5e5045900ae1da802a818f193c32584dc816f02ac558405381f6165a028c86f082d011e2d7924e8067011c019805314260142029c033016e28c402980c704960ab2063c62900dd02de01980b700fe053418b40b7816e01fc019814d056102de0198047016e01fc0a68365006604e40a680f1010610d425f857d229203163da8b76816f031c0194053808e00cc028c0c70b6d00ce02380c500662aa4028805301ae052c184815d01be046c2db83ad0c5201bc29b8481086a02dc09384bf04a61f5c3ed885911120fe41fb850b0c46232a08dc14b0066037c02980c501ae0574093811b1245037e02980c501ae00cc0a5815d024e248c186839d00a21a8c14882b7105623740cc84e11396199437d865d02ee037cc00419980a21a54019814b061a0e7402385b701be269a0a5c2e100fe052c0288047033216dc0ac8dd30cca05dcc008793006a27620ccc14b00a201fc0d88989103e069c34a80d70066011c4d387b105061e4c4f283731cf24efc0ac878d03320a649894199858a0a6c18e838082ef011c251851d0afa0df41a789d90f59052e0d38053018a035c0198539024e248c157804706da189c55481f9075a046e0ac83d081af0144a818053006601fc0a183d080a7014c040c12500fd01be4788013107d014e491811b018a011c1bd85b7049e10d433d857c80a3031402380331552000c06b814b0b6e119c477843510be1f1c0bb805300de13cc02881a70101014e75282e100fe0e84132812500a602020bbc00311de217c3e38435056a04b40bb84f31d4a0b841cf826514f505de30f81a703f1052e01980c3818601fa08dc1590481035e1bd82b5061100ce06b8047023601fc01985b709860a24306403389c208940bb86a302360ae441588dd018a035c1d08053008e0dec0198125028a052c0e383990c8610dc13880810f7e4724a9586f68237031406b81770236071c02385b700fe04940a28379033249e4114411b818a035c0238127124609342db8159023608540938d9f0579046e4918047023616da126c1c702ef031406b804707b6000c2db8177023601fa0bbc17706f60d641ae807f024a367a0bbc07f024a05140bb893310be1f1c1268199045209c453d424d9266217c3e39745034f099417041778732203c1d0411b82b2196207fc1590559035e13d82e0818b01fc06b84e90a8e011c06281c70b6d035e06b8695023603fc4d3411b81ae011c2db807f0cca1eb407fc29705a6037a06bc07f049a000c02380d7018a16da06bc2b507b60c1a062c159056101be095812d0295019e1168533067d011e03f8067139601bc0238151029a0314367861901ae18b4ad4849910850316037814d02a2019c4e580c51426011451882ac818b03143d640d78006011451884d10de2137a062c06f0c8204e40a889cb00ce000c08d80d70f1e0314324801312da1d6402240c5808e019c07f935d058e031208dc5a50eda27944f3801309a21a9c49f40d7808e272c334834501fe172ca7095a9081a17d42fb80452ba21b8a037c067023605dc0d382491396000c0378669068a24fc2c885cb054a0fd437580d7093600444e794e0854b56a4205915f0022119c223849b09ae1a9a124c955009a18ec14494e1048b0d143b688a4834f1eac0bbc7ad00ce000c4e586ab0d5a14c42e785c52a92147c25b8aed0b3e262416d852b12aa0a240d38045240a45ca08dc067302a0b6c00189cb0236035c06189da82371bac3ac83f48187056406140d786360ad4185406f93ca0b6a033c04b00fe272c31982450d96019c29782f70f26104c1768249054a46ec478897b138e25f4a0e878d02c2046c037839b02ee035c024c04907590e6e29781730182072c0e691ed12161d342c1406f8c662214037424985ee18cc122897b0d961e4c03f80670a5e266c4aa804d04f60a248c984c10e7605b48dd8249073605140648850873748642b58b0f0e9a18bc44f947b0fbe0b52124c1590f664862122c2f705da019c319840900261ae4122824905121cec452432d843a056c30c88d901990bde03f82ed00ce104c319980113ba57b4247883f0d92127c1ff84090d2215f417b8ce5054a0eb44a0832d00de0332196c8d909b50bde17b87ad065a0cc421c8328865b594c0a1978902410bde274832b048a0a2422789ca85db019c319927707fe125c24f81050f26540c29789d90b9e276410d80cd05d9019e319806700961042153c5330a0e0cfa033c067093e574a152c39b05ee)) (q (ReplayFast.packedGroup 6 0x248a089c1131245042e085892281df03bc4914147828e248a044c0891245080e1018922821b0434491413d827a248a09fc13f12450c1e1c58490804f0edc01343018ac22bca13bc06d04ed0bde1da858485671dc449740e78566039a176c3150dd9011e2b7804680130024a3d42d38dfe115a163c22112510b163a4860e8573182c463402984fe0f0a012c029004900060078000820b003c08242b7801e199a15ac00f095d0abe007883e855b09fc7b242a9801e6002152c00f094d0a6e0078384852f003c2164291801e2772142c00f0d7509fe00786c4815b10bc0564279885e14a2138c42f082109be217840c84cf11642be425b88b615f212bc50f0af9094e228857c849b114c2be424b87fe15f2124c4030af9091628e857c8487145c2be4099813215f2120c4490af908c6223857c845311142be40a5814a15f204fc09f0af9089633a857c841b10042be42098ce215f20ffc6770af90236046857c812302442be409d813a15f20fcc4250af907ce211857c83db1dc430841e39a4e02ac5c941db961202ac55b40b7816e2b2a0e7cb2101562afa0d8c93b015624aa0d3c9b50156253a0ccc76310fd053616b8488825b003c4d0410780060b6c375828904d500960558bef004a32b450b800f0e5a078c4e5876909fa17aa012c949134a003c3b7842d0e4e172c2da80ab13660f04a7781070e5a2bbc025860d0ed2022c0129235081e01bc03f86711b4211dc650412b913e095c1d140ff8cfa15f2066c57d0a42248a061c74301863b2413690528187099c0e7406980d2097a050c0a1124503063748550814f146c2be40a381463a6c0948ea2814704ac0968f0e81273e5c7b081271df50036a50800c8117003c442884d068901be9eb872d0116013403793a7238d01be026863b29c2022c8c9821d001e0c840378345099a19c423c406fa326022c31d821d00dd022e10e863b27ae0134a70800f0e5a13343ad407f808201fc045863b27ae464ca708173014e1012045c8ed00fe022c0b986030126163c2d08344812701fc0da807f0082022c0b9840d014e02442608ed10db61834260874d2c0220ba045ced1001e022c35d86c1012e180a045c07f0116028c05382e681174df42e58525055101fe058817b00fe030c04585e10b9602c43968345078e166c0a6408b811602c471793368117172c061808b0e5a0f1a045c0c3008201fc06685cb01fe114c04580930162030416d8835235e1e14a5340c18b96022c2978771029a066426483cb0392281c10583d5018240020ccc5cb011614bc3c280ce829b172c29784071c460f2a07fc0c300fe0104207935d2fc22cb42fb83c70bf5033600782dc8163030c03f8041001e1304066840f26ba4df421684070a5e172c3b780b105ba5f8459683cb05b502c6020840f0bee2a1c05882ab0bc1033603f8041019a473c39c80d58b660cba066c0c31da24c24265876d012d030e301800f0d821aec76880968183082c2f380c280ff3b44007863b27ae01fc35d80978e5a2292045c5cf0b32166c2ce85d1041a244203fc0410c7653849eb8ed10e5a091203ec78715e901260f6804880df19c4442400f80fe003c03e806f0116076c295408b801e01f407f400f80fa003c0458012801f003c045ca29006501260f781f110cd003e03e800f00de1eac045804904621592024c06f001e01f43d58049011747c429383ac80fb01bc03f81a700fa279404580330d2a540c170807f0442055c0a98287014a02842f386250ba627d404b408b85c201fc037803302ae0a1c233400f80fe003c0ab8032801f01fc007808b027e00ca045c9890435003e007807f02a205340378082801f01fc170806f001e0a24024400f80fe0b840668513028a055c0ac851901aa0b6c4e3897b0f1a090c06091610116012ca77800e81172724461808b26d1003e007817b051e0cbc131834703fd035603f80cd02b20514289827f043a25f44e3863511e21844bac85671b9d0336170806f075a0a1c019406f80fe01bc0f9857d139613e42f5406f89c201bc32480cd01aa25b40d8819907ea13ac4e541b189c201bc32480d508fe07cc03e81f9096a09bc14240d5819a138403781f30afa004c06a8287036205342a681f303f209220d8c0130afa01f42a48af503f20d1206ac01312aa201c2db40cd89c201bc324866b00260a24509827880df1eac06a86bf03e6138403e8209019a174411281b101765afc2d18ce5147e01ba112d503038e004a06ac6bf00fa0e0c06a420980fa1afc1c140d58f1a03520fcd1910e76266a0d8cfc108da5b8a06ac0d5036200ca0f4c4ed018906c60f984e1029206c43d580cc83631744180837281ab01f42d1859d01aa28a44ec801281ab1ae40fc80d50362004a06ac6b903f2169c0f984e100fa03540a6816113f214f495680cc81ab1ae40fc85a70b3a168c35f80d503e6138403e8e79133601344aa827b02c227e419696a30286033458781e906421c1c018861083f3169c0f9857d09c203244e584ed13ce03120f9c07f05c2029401940d5843a088400940c3924613fc12d80ab0d6227bc2f6407d8b2217342e3807d09c203544e5866d0186567c210813f2fba0b8206ac5cb0b9a03549eb807d09c2171c49181f30afa0b8c143828908c107ce28284fb0d6103563c9807d0b8e17342c8807f09c2272c33680c327fa) (q (ReplayFast.packedGroup 6 0x1560128055040e06748ee80ab199e272c02a8065033a035401282dd0c1a061c2e3818a830f061c012820701560bbc1ac822715dd067602a8025061a033418480ab0312333a0c5c3930679062606289cb004a45d42124065804a01540558065061a033418489cb0f56031419e9175199d019601280650849061e01282070d9e061a032c05500ca00940b680c50eee57ac4e580ab199e1ba409084e7066105b610385e70b22044c26c8569126903560328073804a0e1c1e04065804a081c1cd405580ca02ac66789cb00aa009406a80650b9e10b419e8e3901ee07340c385c302ea298c0b680730b4a00943b88581018a03ec1a1891909b101ce01285c30a5e073435480dd0a02173c2d58581018a03ec23a952f1ed1015603285eb01aa272c0eb8025015610d40d389b1195a06243a384250ae603742dd852d0d521d7c73e870b0e2201542c381c10386075420f9267112e21dc9cd8645254e1b4c03981a480ab1d7c2b985bb0a5a5f7c23e87f10fd224244318899034a01549cd40d580ca03540558cd305be333a06ac0d50e12272c28380650846075c012953907e602ac5778cad199e06249e289d681ab062c07b81d70846019406a80250f5600942e185cf067a26ac3b1819d00061e041a08a62833b26ac0e280ab0ff210cc0c4857900ee4a1a0c5c065139600940e6818b033a1dbc39d82972a7205d4535419d8156333c01285c30a0e173c19e8a630d52009439a911b0bca407a0c5c0650846075c06ac995031501960eb8423085a0cf42e0806501aa28cc07b819d031702ac5778cad19a601dc1dc40d5939600940328507085a0cf4217842303ae02ac384820d01aa03dc98c82c50fea08cc2ab85830bf2181c452865d08362bba06ac9cb084610bc21680650e12083428381d7033a0b142838025015608cc06a803d15de062c03b85110aa90b16012860d062a1082106c5070066036c0368d86833b272c0128065085a108c0eb852f02ea1cf40e680250b8a1dc40c5851108da06741df4065804a0e8421c80a7085a0cf421181d70156061c16283f30492083416c84350ae62414445889524ce1ef43b88cad0e8e0ecc9ef939b0c1a0edc359806509a624641e842d981560b643f887f524ce223c482871a85b347a407b42c5939610b419e8025074210e40c383750a5a0b1407b875f038a54dc01285c5014e17043f887fb12061dfc35184b108c60b62162c1cd004a029c1b985c506f61af436182c503d90dee3b284b1076211bc40681ff06f510e6125953887430e8405587a887431c2401280a703ae02ac2968759086a28d42b9888b112a1ef465681890e8e06ac44b806d074110de0548616886b108c394442f804a1eac0eb89cb084600942e283f523ba14440c5c33d01562bbc656818b0189108e0eb802501560814656842323ba029cb1d80c5085a0cf4b9081210e8e1d7c08184c6885b1eac0124423804a108c212c7ab0679108e0558ccf01ba272c28085bf032600941028423018a119420f93c910e5108e3b88193004a0814a0c82e702de0f140b484c886db024426441d788460db493280f7038a075c0558aef085a103425d4423a4ca03dc01287ab067a075c0cf80ab040e2bbc4e58423061a1092211c0ab067a009436791dd08450db61b689ca884b333c3cf819919a50db6012803324ca03dc0e281d70156109416e8aef085a0db4283807709ed10b605587090e6a1e0c6694425804a1eac19e926501ee075c055860d05ce081c57782b100f60d642e185c50847334c0cc8cce884301e406b441b90d24a9c87041d7804a08140cf8771037600f40b4874d03ae0484372831686fb03fc3ad4089832a02240dd423f82d2177a00bc72f001e000415285830eda08fc00b88a4868b16442d2834483b306541be4025815633540ec8bef0836334c0128adf01ed106e0558cd50ade0764a048bee86cb13842838365014713d406240938146024a209c1f30c2d0b0e31a81050585104624f8a6a881f192c3f9440d851a0b9a205c7f30c9e192c9ab440785ba1832202c1f915fa185a057cafd015d0f7e1ef8403825e03da200c3430486096a1ffc74d2442152a1b9c20906e504b6288846d025a55221fcc3670aad0fde31982ae80ff099c03f861687eb029c2f343db916a0df21ecc07b130e140c33188af10d24a9c220854087a311b419243c38b8601b403b80a704964a3c3ac859687830aa4001424183e615b2056cafd0ada02b412043a38686090c26e412d8d1e04b21d0c4150c2d0e7e36883fc873b03c41cdc30d23b90e1600780f305590e0e08584c8870318dc138437d83f215b21bdc23f041a18f21bcc0a103750dce0f9826686db03fc25d4365868613721acc0cd0bcd0d3e1a18616865b185cad4825a864b0d0c26c4125824a4632056c12501590c760928b0684f3049413c40a9824a02a218dc1250a4d0476092811c862b04941924211824a0842173c12505cd084e09282128417049410542e3824a0b8a0adc15b1245091612289228487090c49140998132248a052c0a51245023604689228623175449140f381e6248a186c51f12450c2e289892286131464491415982b2248a0a2c145124505460a88922827304e449141438286248a0a9c153124505560aa892282af055c49141498292248a103c20712450b7616e8922821f043c49141118222) (ReplayFast.packedGroup 6 0xd14264887b0ea60bd40c88240806b00940f580130b9a09fc3b8803500520adc996920f2486471c02584c902c6026201ac02503d6004c2e6827f006a0a94292803f0ec900d6012800f01ea5d1c0f585cd0e5a1e14b01870d029e4b9404c4031857e0212009c00f00260aec01280a903d600d40098031001e1eac04c8257057e0192054c02503d600c4185809982421b941d740658b9a09fc13c82f5285901560af84c8807f471c1e94035804a004c01881eb07a6003c15d40138b9a09fc0078013006a019402a834514fa00fc11b827105920ad2039c02516e100fe2e6827f002601541a2803e80ab00d400985cd04fe0154b0191c70972183423689cb0cc61d6409086e506510156009863900ca00d4007823504e201542e6827f0f5609e4236828b09710196009872d054a3f2c3b6863b238e0a244524055801e0b7201ac01304fe003c3b8803500020a941a2876d00aa08dc49740558b9a09fc009803f94fa003c12391c7059225d201ac78504ae09fc3b8803510f61b94af440358eb2004c0f98035009a00fc22e403583e61d643a982570026576c13d86e50cb500c602a8785006a09143d5800f0062021404c80a900e6019425296e5154a03d438088a90ee20c0c48d81f9071610ec183805d0c561172054c099001e01543808031010a22a401a82450b9a09fc25c846f01b6059405494f7068e0b9c04f828f044a0c6206dc27f0b9a026425c846f0b32167c02a80350ee2036c0f9887a81b71d4c2b640a98ee2059445a94f6813300c404280550f0a00d412b800f049218dc24982290ea60264b72830715490266012800f0e02021445485cd0ee2242c04c80a90716542c41281211cfd02a62e6827f090902662d58397222d00c601a80550b9a09fc3b8809901b600c453e84b901ba576c114824d0b3a059c8cd94f707fe227a018c09901b6015431c803504ae091438087710b32124c237861103e61d4c3ac86e50ada117432d8031061e00fc13e80a881bb036c02a86390f0a00d438085cd04fe003c3b88a7d097216acaed822904a6158c13d82bb2a1657a44fd40db8b9a09fc2cf82d709710266145805480e703d407687710b4616740b394f712361d341ed403580aa173413f8771006a169c0b3919b29ee07441ca838d010a29f4aed889f04aa10ea01ac055006a1dbc3b682d2806b00d417a8054806b01543d585cd04fe003c39580730b3e5b9455284b901e603d418383cd042200d2039c0550eb21eac7e08279001e056416e86e5024218340bf901880cb174c108829880ab173413f8524804b015409b802480ab019404c80db006601b402a89cb0a0e361a02ac09900e60264019806500aa00942e283f50416162c171409d813a0db205ec569036e185a058c2bf0592004a055c0bd0249026602a80ab17de0094212887901ba026405880ab15de32b43a6816f0e6623a407b816905f209640f381e5025503761738064816302ac4f181b0813302ac02a8bef0162019404c80dd0b7e06fc0c2915d1b6d02c6032809901ba16fc02a81a30416009405880c50f56119419e89cb083e1d7c2c48872816303ec4e585010105026603280550346082c01280ab013217acb1d80c517de13bc032409980ca01540d1820b004a02ac2268cce80cb02ac08d8ccf139616fc01280e1019a03bc2e1811b0132019407880550dae160419e873b2a720fcc05881470d460f1c096414789ce119424388f510ea105446e96ad0c2d03be08d899501de009404c806501e2015405587ab067a2fbc5778ccf19a606fc23297330a5a15cc3af9575113a0edc50382f9111e0bdc11e83dc81c3046c04c802500ca03c402a80ab02ea003c01989ab00da051c0aa80e1184627dc0df818503b9038607084e3049d05d6203817502ff198c4e5417580ca0264203802501e202ac577805517de061408d8ccf09c601ec2bc893110da1ef40d5411b804a026408d89cb09da0c3425e86e502420cc208dc0251396026403280f100aa046c096c0f701562fbc3508aee8237046c01285c501de03cc1868099097a01940788055015604b41f9824904962fbc577812119a627144828cad11165bdc1db82f6825b096c9e684b30b2e07cc2d3846f03fe0ec4406411b82a60192077c06502a600ca06cc46d265a1b0c259804104e10266012806501e202ac577802500ca015405580990b86031407780d917dd03be0128309006601cc09e8147025a5afa06cc0250612036407b81750e6a1eac19e852f0b9e02ac3b89315195a0be44e885d70af6043474340d9804a1eac474833c81ab0d0c196409980aa00940558bef018a334c18485bb0132040c06c4099804a109401280ab00aa2fbc0df88e90ebe4aec07b8cad01320edc39b8ccf0b8a11b408d409985f213141fd821a80cb0094032830d0156333c0128065019a0c240c4406580aa009405586cf00ca2fbc6678cd3030e0cf406a89cb00e603bc1ac8099062202342c98aef2e6606641db817f01ed061e01285c706b2272c077c4f90105035605580250d9e334c296805517de06fc0328ccf0ee226543d589cb067a1d7c38980c501aa056c081810d022208fc577847d0ffe4dd206ac0ab00aa2fbc0df80250d9e334c2968065132a1eac4e58ccf067a1d7c38980c50d52179c2c8807301de04e426c8bd705ba0b441a1869904de3ef2032d1dd0049)))) (q (q (ReplayFast.packedGroup 6 0x173c00b8027238e0b5c10e824b080a01248de8091050e185a048c9cb06860c04022408d805e005c0bd407d802e0b748e3407b8dd60c5a02dc2110ba601242d5402f802e00bc02d406581fe0df42b38616805f00bc0268017004e471c16b85cf0b8a272c032824b0b16113405380ff069e185c05e856702fa01ac0b0947306021bfc416804480cb0b2c017807b23ba18ec026827100ca06e42e282ef073a005c8e3821d02d60b24144827b2a9254d40bb4065805e171431d804d00f609c400b872305960b240218065096d01ee31d804d04e2005c8e385430bca0a1c9ea885a80cb11bc0f6402f802e471c02693a700be005c8e3863b009a29ac2c588ed0eb600bc2b385e50c2d017e00b805b804e1eb2017c58b01fe4f540324027802601ba00bc01700de0cf42f589cb0d520b2c0014017804e005c02d80f70466130416b807b00fa017c30687ab067a0234017836b2fe202da017c9cb013a155c165802e811b2bbc5f7808d0121027607980a7089a171413482090596050c3d382cf043102361e4834313bd01f600b802700f6113410582330c1a092c026805b01ee130416b807d15de334c2b982eb195a1d340cf806b14760c8a03ec2330c1a037403a836b0aae02d416486dd01d604a4084407b804e272c31d804d002e016c11984c105ae02343f9864f0c961934a3787ab122a02bc0c0860d067a0c8403d807d00f211ca03dc0f700be024455782bb016e0f5403d837081232bbc5f784d30791023631d804d04e21cd44e5801704661834331808d062a01e4135408d804e18ec2e280f3061a0b2c25b846f1149017e18682070c31009e00b813b00be03cc00b805b04660b2c15d808d004e130416b832107be1dec46b83ce804f013410e81810122068445a819b08e2009c0698145096e17240bc40278c1a013431d81bd15da09140ab827105f60ac4bc8807b004e2bbc40280b681230f3c09582d4811b0aec02f80f3009a087404688c30396042cb69408d8466017c02d80f3059602341bb84c10eb60b5c2a2408d8ad602340a28aed0ef607ea046c21d009a1dec448406b8eb608c42b6401784661304026863b05ae08740358017011a09341888091037205a40da809d123602b423880f9096d005e119801701a2023405386170ace0ddc3ad40d189820b5c0b980d1036651bc3ab818c80fb141c199401784660ddc08785a9011a016c10e80170ad606540c8891b0f5a01f4129875a802f092c3d684c105ae087400082b9029a005a087c23306ee0a943d6408d8c760134046406b8c7601342e4827104661834255859500b6043c02f831105765b4c0a1810b2672553c09583cf04ea0dfc136806a821f017c31d804d0b9209c4188849d09820b5c10e8169021e132204ec1690139043e0ec81f90eae185a04ec63b009a0874264819503760274046c17304e1016e02d805f84660b9a02dc08d025e08cc260804d0c760b5c306805b048a1274249830d02ae09c42d581cd02e6083c158807b01b9016e079812f04661304026863b043a0b2c15d805b15da050402f815b05f2043c2e285c904e207e409d82d72b61043e576814105f20bfc10e804d00be130431d82d709ca10acad88aed02b604ec103841681f31af4470408d828a03cc09e812f009a087404682bb0526133c17e838302b9023608782bb082d016e09f812f01e6055c0b2804d0c76087402d846b00bf133cb6980f880b7130416b804d0c760874046805b00be09c42e48a010b550596079813d85962bb2097c2330982013431d82d7043a164c3ae85a910de059412581f302ce03cc1228af50586197c226839d040e183422182090ada185c202818100da04f4b69917b099222d417e812f076e061c0c4895106d60d7c0ed418997de2bbc6698cad0ae65bdc1b181ae830f272c0aa84d306d6326a0b3c1670c760874437816503e616a42c982330982013416b865f089a110c10484050ada02f421b41758a1213d4366416782ca1dbc05387ac82cb18ec026827102ce08cc3b787350f5a18344e5816500f2141c239855482cb03cc186816482cf08cc31d804d04e2059c0b9831482cf055c079816585962bd20b1c31d01fd038e011811c804b0094071415f804a15c2073c02501cd05560128a4a829f00943e64147804a0d6a043c025010d04de0128832825b0094412412b804a27c208dc02516d903be0128b9681c300944b140dd804a2aca06dc02516f102c60128b3e8153197c1e5406591da1d6a021c6010bea004c054873f0e960194339972313961dc404c82dd01b6010c07680dd12160384058824b04cd02c628380b081c317fc2fa85d1017627fc030c06114b5037632a804481b7019400989cb01320b7430085f501521cfc2e486732e461dc457684b5096e3a0c204824b08e2141c0588239008902c6012874b0ee2242ca9a8833067d02a603286010bfe1dc418296ea810b17cc2644065810a12d430085f5002647bc2fa8065004a07ac04284b5238e17d4104804b05ea09c4ba385c9096e166422a946e810b272c00980850133015c19e408585ce03ca032c5ff114900fe00780b0806b3e7c7cd86eb1f3900c628380298426020a009c025006a07ac2e6827f001e1dc40098001054a14943b682b3046e0f4a009c00f00260a2c0184013802609fc3b88029056e0ab4907817b2486012c2cf859908de) (q (ReplayFast.packedGroup 6 0xd7416582bb006e000c073811880fb004403dc15701590196044823e809b0134008830d0f590136008804d000203cc02dc2b50e5e004a026c65d0022272c122830d09c2010e007833d0d561bec471928d29622ba2008c07d00f6272c0088043009a071c314805b0a0613b43668065020a048a02dc9cb008609fc19e804d0c52071c32e86a300f601f437d88e3251a52c402d8ae900cb0134021862900f60b743f986510c1a01f40088065038e17142f3812102a6030a02dc105075901360398011139601ec0f480430022272c03d807d009a099416e829100661ba409f828101420a1c19880e503be093c19f825101ba08bc3308367017d01364e5860d0cc60392021c07b0022010c02689cb0c1a198c0f480e4809b272c16e800f0131010e02182dd051a00ca021c07d096a18b403d87f3008613042f4807b0fe6194403e82e101561074306401180f601f4008804d051a102c314862d09690136008807b00fa016c25a862d0099016e008807b0c520136056840a802300442db801100f6054c1a6401188da01ec03e8011027e010426c8567009a3a0c1c0875a809b01ec4e58011009a0b74306866308da04fcb5f84d9082a1b4403683f301521a8c37a88e310d610fc2ba8ae8809b013409f96bf008201ec03e82e10142016c1fb8e8280b70e041f6404d928a005a008c011009a18cc04b846d00b6025415782dd0c1a550c045409580fa056c2e893570ad2156c04a80ad80660b7204ac60d1b06022a026c07d0022056c08689cb00f63a0c04a8271009a011403e932d0b5a02a44e5807b0da2126c16e860d03ee2ba204ac07d02b617d42fb863b05b6257c16e860d233a022a008c143002218ec01996bf08da016c04a401180fa02b474181432d7e11b402d807b04e20044026849b012902b60a196bf08da016c31980ac815311b402d807d0b8a55242598633015247740a196bf015b0abc00b809585ba1834aa180948153054c2f340978066005a048cae909e2031203dc07b02a61134054407b81220ff409080a9073a024403e807b01560b7404b40ab802e182204bc60d0156025c10485f1018502ae30b84131e1607e412f40a98f5a0e14009827f014b1cbc1a2409d853e03da04bc5c904961d64947409180f601f404880650b2e005c20980c080cb1d9ca7a864b09061ba403284b4812301ec16e860d07a254242008017083901ee03d82e080fb03cc0a4803280f7029401940698b1e167c2594065802e0b6a030c29d01ed016e214811109b1011e57e8124805b22e41ea40099f0e049c79c40018002002407d86e500020024129802d0bca272c01cc2bd00f6000a016c001001203ec37280090bca0b0416886a30002002406682e704ca272c07d8253049a138400b81210dee3f6480c8fb51d723c8c46d861b024e21f40a7948f018900260008253002e0fcc0048ae9008e036c013c1730a861d1415183d2801301cc004802704260b54013821300720a640164039804e084c01c805981ba0d8408d402d8002093412980590c1a005c147822906920d2c2b685350a5e00b2004c017004e016c03982130d360edc0308009293a28dc16d804b058d018692d812a80bb230c030405b8002127cae982530f5a18cc14280968037032400d81c914b50166013826505cd009e0138001049a094c0ac801705ba022c306402785ba18340008253049a005c01380590a5e369425d95f080b3009c16e8159000209141268017009651dc1f685f526720972013c001048a23b2000c00102b20004013801700ca012c13885fd04de18b41c089cf04f2016425082db0926127410885d300ba012403480cb123214d4054805a80d348a49ec4065804e0c740008027042605cc00987ac80bb0c7413c81172bb10006034805d002e012c02c806509420b6c14e82a100460bd4013807d05ce1eb40098001060a12ec2c1407d80d2017400b801905ba055c306807d2f22107203ec01905ea5bac03e408b84ee0ac203ec60d04be0252032c04b004e005c1378a6b269214bc2fa831d00c901a6025849d0a7e09ba032d5670ba2272c16e81570c1a198c03494d880bb0bd4025805900ba0f1c01387ac80bb005c0258059004e017418e84a105b6088415586e70bee1a74138852f04f24b940b0975509922464aec405d82a2012c02c82f5002e0b6c16e815704420aac30685f70bfe181c13887f3011614bcac08069012901663198410804f1eac01389ca809f032c01dc0590239009e039833d09c20fcc013830d05ba183433185eb0d523034b0f40278bca005c270833d00be0fcc0328ed10082263453586330c6e000c354807d13ee04942bc80270b1a013c02e803b057a1adc10a407d82e60fa43a24065867a017c21e806500061aa44fb9339275e078a032c633009629aa02fc5110dca04842f28316804f0d9c03b818e802f18ec0268017238e00bc02f8065004e29ac24f84a1061a0aec143807d011b01dc06e407d9396041c357832a804f0194270805f002e009c3a2802f014e03ec9eb89cb067a01f416580030d520fe44fb407d999e16046684065802e471c048807d050e019203ec05f139600bc00b808d012252ac00d807d009a18ec53581250a0e1c7c1e180dc8123023403e805f005e01343ac87531396024428380dd00ee02ac38f4091811a017c30c802f00fa082c2f1863b009a) (ReplayFast.packedGroup 6 0x10c051801b006e002c002911920e23dac84b800d000d010e00d803700160014008847b0a0e049488c90711ed64e5c330814f058242fa020c01b006e0014008846d07fa03642598409024900fe02f80050372477201dc01b006e001405540218042017a018c01b000a019c00840218dca171400285e70062007c0104031800a006c2ae9548804300842e28005003611b425980372a9200c402080e9002e1af400884d5137a0b9c13286e101a218143298039008600fc8b0801c8043171400d95490062001401d84d50bce542c00f85c5000a006c23684b3006e552436180410bce03a435e8011015e23840218061004245842d08a8d0039010e0428a5a807700142ae4031800a171401880bb0bce007c01b801b2a92002c00285c508da12cc00b80310cae010c0088507008a0b042f385d9080600ec080812d00ee081406e40458b8a001401885e7006e006c23684b3002e004402185070016195c2ec80bb2a9226f400f80d10075010e0058005069d00ee01b80050036171423684b3002e002c00880930072135430b40398036002c002801108f6141c8898f61216e010c8314031806e006caa486bd0dc100a60028011006200a41fe81748037006c031402b80225e242148a5a8037001402f85c500364774177803701ea00ac372801f08da45ec05d89e70d2e016c30580c080571b9402f8005003617141778037059203b4005801108da00ac1738a5b026a5414147402b806e017c00280ed01ea45ec05d84290072273c015403980be00148bd855b0176171400d82ef006e03b434b92e502c2020200dc05f1396173c01b80f5000a004400d801d23ba00e48bd978907a202ec2b3855b0a0e011c01d83f1045a01dc0d8403b83e21a5c84e4039806e00144e582d100161b94022401d8b8a001401c8010803700dc00d805d059203b4005801105ce00ec147401b80be171401b80ed01ea0014008801b0c0a109c05293570bce14d4329890b0415006e02f801b0a6a1dc4052401b806e0b4402f92731396173c076800b000a004400d80a5003a296c8ee81ef01522baa052c5c5006e03d40028011123200e200dc05f002200dc16892730b9e006c575869700c700dc00289cb05a2002c022405d80be272c2e7803705a203b407a800b000a004410f8acd00c6187402e927314b614d40e48aeb014a02a634b8044814b173c6d6403f801600142c586168073082c2f3400b807e002c002803900be1714177807581a2016c1d5405f80261eb201cc0110072272a01fc05f1396001400880a50c1a00fc5778075016a0da41b187450eb232b42aa85090a0e057c574844d07a20ff41059509029500fe4e580a50c1a017c00580050152077c116803f04e608ba054c0110c1a02a400284f50a0e073c1cf813281530dac03a80b4814b017c4e580ff011b00442838005011a08b202fc40d0021002e00589ca807f00140088a1305120b8c055400b8016004401cc50701fe0b9a005c03700be0b2401f874509820afc1688005023e077c11782e900061a1c310803905e2002c19a87a704a100e602f8223059200fc3a2803912360b44001800505d208bc0ef82bf023e13043ac875715fa48842aa833f04e6154c306828304a100fe002803e80bf0014055805f007f1d6401f405f80be1d143ab87590ee202fc35e8011060a0b9a02fc005002212d400b82db05ce02743168af515da02a407f8673020a1d1417a803f8896077a009c0050026173413f803f014a12da002c05f0f5a00fc002405180a203da082c80d01ed03e649380f681e715fc07b40eb899e03da073c9d101ed038e14d80f681a71a2407b402b805603da010c02101ed03461b7812a818711a407b40c187de03da05fc91301ed02f61b7954a816f0dbc2c140af876a03da056c41701ed02a61d880f6814f562407b40a1913e03da04cc3a901ed025e97680f6812b0e9407b408b86de3212044c76f01ed02061b781d280fb073407b407b852603da03cc2ff01ed01c617c80f680b70dbc1ea403985fa03da002c03700721b0c00882e7000a08dc16d4005806e00e400086c3000a004417380cb057606a401b803900220004361800500fa560429d875324420474288805a800b00142f28078800b00e401b800100f61b0c038863d000a01f639c8012800b00143d64071802219e4173400580220014173840d00e20ac2002c073006e000401c86c30b8a502c28880a700f60b6c29d83510022173c4e587670796001409b97a103fa496c06e83b71f46046a03dc039006e08dc1738010807300e403cc0370002016e02d87ac809b007407140398bca013401c807900e3029c008807100ee09944e58511006e0004270847b02421b9403d892d201901ee03987ab067a1be446d912b01ba4ce408d4079807214440908852809b004405380390a2201342f2860d00f201ec20789cb065610f40aa407b93961834331854e809b00442e280a70072272c306866300f2173c01b80010bca4ce49ea80b5028e06ec41e8745032a06440b78eb504c21dc4264940b0596107201cc01105ce0a34288803904fe00dc35e89cb067a1a8c27088a502421c24b0c86f680730044173828d139617943578038808719840a7403781020046008807b006e0134008860d02ae125201bc04d0022272c186824509c211ec03e860d0cc6010c07980010732))) (q (ReplayFast.packedGroup 6 0x1d8410b4021800e00dc00180730eee00e400282070042013c3748121062d00e64ab8ae880670c449e8402f8156001a013c0070b621194022402581a25faa011c0fb0bce16441924021861205b200fc0d50105007601b8c0c803342ec7b3906d0172009200ac00500e500262e780a52de212ea002c005084a002400c816f00121ddc00782e7003208cc00a8005000e00a400e8021003e01d42ff85f70c0e034c02885a3037a173c011819500be02c406292bb08525ec408d402381420142010c20502de0f140b4863f00c6132408a802e803f1ddc00782e7003208cc00a801d0012001c0148005003e008416880570c6205bc19380230992009c102916100c600be0909014804f008c173800f0012006400f80210c6205cc119832f0c661ddc03085f5002a001c34d815d06a6098c147858b03723ffc06d40238032003c17382330012007c0108631065e18cc3bb8061000a023c1e28bf10d3605742f28052804303b4003401f800e1ddc01a80ec802b17f401180150442182c065803505b500760038777139e01040764019800e00dc3bb802905ce001400485cf001e000c02380190e125bc439880810a5e170c074806911ee23fc93388df00861d4c29787710b9e0484acc811b032e0e3c0b8856d0852028404580bc80331d1402382d1009a0f4c79784bb0e9a03fc14682832bfa4ce406b801f0bca02ea008c0fb0181003631995ed00820eea004c0dd05ce007419e80090cba003400380110b7a00dcbc6875f001e009c01087090ef224044498018804312ec3ad874b0041009e17d811a804308cc1f694cf007a36c200cc11b01e6036a008c03f077a5732006c01d067a1d141b383e31092492c04680068013007419e80110012006c01b80068013037447292d100124d943a2400991ba19bc004801d067a03740088019001e0b9c07380f30e6a036a004c005003a03740088019001e0084013801b11ca4b4402c83e1076e02bc0068095013201e404e82e7060a0022006c005003a004406e802700362394968805907c2006417383b72b76015c096800d00fa173cadd80690cf20022013c33d006e5e3405f402187f21d1200ec7ab0009006600287ab067a01dc0034009a1da3faa002c2e7005e001410982110326174c00780390076009c2db803b000a084c108819300921d140b9816902de003c11985d30072009c574805d1162237c2ba802f0346008432e80a9003a1a8c341906b00da00cc368867300ba22bc45585d300420a0c0438e2121223b3c0fa87570ee200242b689790196006444040878da21d14119857504ca008404d81f5013e021c4bc8120813f191c2ba802106760ce419a8edd013e049c18991e31e620afc81a409f9f32376ca21409b9df639ec88790630862156418f4033876e1d5c141835504a20cdc019406d84ca02d48268283045641fc40491c901bd012600282130422064c2e9803900762ba42ba802f00420124051828305120e242254049800a084c017803b0422064c2e98039001e009c2db403b95d2001410982110326174c01c805d116e1f94968802100da023c04d81310ee20124be54033817e4dc4077402f800a084c10881930ba6036401c400595d2008404180d9000a033c1a1800f00020b9c2c580ff08b90016173800f15d20084041800101b200143d6802f29de027c143850d07d9003e0078013067900be06c803301e9009e025802f0076009c061403981fe162c01980f50c2e165c2b3855b007201aa07ac0cf00020d0c22e40ed8726272a002c00502c503a60028e2481b3001418e40d5800a559a067c0050635032e002952e81930f644e540c3800a09ba03fc00500fd01be002806e8183001406a40bf800a078a05dc2a71395024604889ca816f16e44e540b38722272a055c8bf139502a611d89ca814b001453140a38ee6272a049c7131395023660489ca810b02cc4e54081ab7e272a03bca9b139501a600291bc80cf288c4e54063800a1062030c0052f89017ebcf89ca80bb261c4e54057800a57ea027c0052bd5013600295e2808f0014af04045ab0a272a021ce751395010600294f0807f521c4e5403b800a4e9a01cc00511d900de35489ca806b0014363403189ce272a016c4f9139500ae27e89ca805314044e540218a12272a00ec6f91395006e37d89ca802700144e582a900ad00464e58501000d00362d085a300f5002e002889a800f17ac002c9cb00220b9c13280130016001c3d6800500424d5c21383fd2d7e11b42e8801b006e1714aa482ef09661b0c35e802b002e008c06480cb018600b4a908038800f002c003800500220034a9a805f0b8a0bba006c01100420d94018400b800e008400d800b000a004401d80290b9e171404683fd0c2e156c0fc800d05b62bd4067811d06ca00d40908b331e0d003600380210052007400291dd011a0ff401f800b0c2e156c2b385690b2e104c2e285cf0036004424b85ab001a07d4090836516763c1a01fc0210036001400881ef06ca019a006c037003a002c00885a90402013447c86ff0eb5001e010803f005200fc01085c5000e03a40204007807e00ec0038005003a006c01b80110ea61d343a5874905da1dc447c803d0e8a0b6c5768327065e02dc0278061117623ea003c5cf007e00ec14082650036002c002875b000e185457e82f500d1001e01080110242) (q (ReplayFast.packedGroup 5 0x22bc953801b02350006008801515d2000401680290c1a003c00a82dc80030004574802f1156499c09080248003000404b8ae9002a044c09080068003003c00a80010006101c00881850025000e1ab80110002003401180b08003002c1078003001e0014041800129de005c005817a802f000c007800b0e9a0224397807101f21dc4071823d299e24348d580ea800f025c0628103000d001627080050121004e009801880230374005c02b0012002c05880150406064c05381130062024400f400b804e002c574800f0006064c00a8203002200140898017283200044e4837929de183407080652f260084077401180220054101801e8017009c008800b003e003c001802706ae0014000801729de03f2005c02706ae005400580fd003a17bc0ac8004806300540184027802a00b4018802706ad00c61018032804f009c2f7402d84860012015c00900562ba401788ab03c204b409096f6805700240078003000a0004a778ae901b6001400a8017048500a6064807280470bcc039400380060cf2003c3a7000d00861f58072803b019c003401b835a01ca00cd5c500e5005e9b8800680270dac0394011805a001a006c02b000d002e001833d001e172c0b9874529de1cb400b83d30096002c2924005800e005400782dd0c1a0014016817f01ca000c0028015001e0b7419e8011001a17dc314862b068a279a008c007000a00540168143010500160018015001e0b7419e85d1068601fc1048011027e043408881390802004c00287590eae1dc4035804b00a9004e001833d00de003c1f2401180060cf41a1807f0d320e8a006c0c70fe500260018424800b156c4d74003800e00e400284e1005200b401880030d9e0314011813f0022012c2004003800e00dc0018007000a00a4016803109c21ddc0a980c5001a1002002c007006e000c3bb804f237200e400486130c6a18c431986292a72036c00d82cd00e6001400982c105a20b74306801902fe48a4133401b80e6001c0028309019a02dc0624009800e00240de8595002a00e42de801b0bce0c243af80c5024237ec049401b800e01cc01080b1007216f401b80f101ba1a6c91687ff24965b9a004c00700e6005400d8777006a1a54305804f00720084058800901e203741fc808500a21d12004c0210eee1a5434880470072007403d80ad0fbe0f5c004875b0b8624e200ec00700e60084058869b0b7a00dc042805b03060374172811b02ae4ce200dc07300360014003865d00720c2405980c480370cc400382e90eee00d434a811f0cba1a0401c85cf002616f401b807700360b2c3d3829511ba08bc1288829249600743bf83e70c4e) (ReplayFast.packedGroup 0 0x915d20044000802f0aee)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36388 : (runProg 6 (evenMask 217) (s36388,get4 s36388 0) p36388).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1.H2 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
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
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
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
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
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
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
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
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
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
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z459 := (m.sepC 9 (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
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
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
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
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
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
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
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
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1123 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1290 := (m.upC 24 1 [25, 8, 56] (by decide))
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
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1492 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1495 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1496 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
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
  have Z1550 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1552 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1554 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1563 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1566 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1568 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1569 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1570 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1571 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1610 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1678 := (m.sepC 32 (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1697 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1753 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1769 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1770 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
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
  have Z1807 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1830 := (m.upC 34 1 [42, 50, 2] (by decide))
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
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1898 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1904 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1913 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1936 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1968 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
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
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2029 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2034 := (m.upC 38 1 [36, 34, 54] (by decide))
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
  have Z2071 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2072 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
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
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2199 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2200 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2217 := (m.upC 42 0 [40, 58] (by decide))
  have Z2218 := (m.upC 42 0 [40, 10] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
  have Z2224 := (m.upC 42 0 [58, 10] (by decide))
  have Z2225 := (m.lowC 42 0 [43, 40, 46, 34, 58, 10] (by decide))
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
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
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
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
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
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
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
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2634 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2640 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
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
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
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
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2966 := (m.upC 57 0 [49, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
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
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3185 := (m.upC 61 1 [60, 63, 57] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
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
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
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
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3906 := (m.poolC true [14] [16, 32] 0 1 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3993 := (m.poolC true [7, 22] [16] 0 0 (by decide))
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4065 := (m.poolC true [11, 22] [16] 0 0 (by decide))
  have Z4067 := (m.poolC true [11, 22] [32] 0 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4369 := (m.poolC true [22, 25] [16] 0 0 (by decide))
  have Z4371 := (m.poolC true [22, 25] [32] 0 0 (by decide))
  have Z4373 := (m.poolC true [22, 26] [16] 0 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4375 := (m.poolC true [22, 26] [32] 0 0 (by decide))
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
  have Z4401 := (m.poolC true [22, 47] [16] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4405 := (m.poolC true [22, 55] [16] 0 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4407 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4513 := (m.poolC true [28, 31] [16] 0 0 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [28, 31] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4557 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4561 := (m.poolC true [31, 38] [16] 0 0 (by decide))
  have Z4562 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4563 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4573 := (m.poolC true [31, 55] [16] 0 0 (by decide))
  have Z4574 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4575 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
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
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5966 := (m.poolC false [3, 15] [40] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 30] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 15] [40] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 30] [40] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 30] [46] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 33] [40] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 39] [40] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 15] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [6, 17] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 20] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 29] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 30] [46] 0 1 (by decide))
  have Z6145 := (m.poolC false [6, 39] [40] 0 0 (by decide))
  have Z6156 := (m.poolC false [6, 53] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6252 := (m.poolC false [15, 24] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [15, 27] [46] 0 1 (by decide))
  have Z6258 := (m.poolC false [15, 29] [40] 1 0 (by decide))
  have Z6260 := (m.poolC false [15, 29] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [15, 30] [46] 0 1 (by decide))
  have Z6266 := (m.poolC false [15, 33] [40] 1 0 (by decide))
  have Z6270 := (m.poolC false [15, 39] [40] 1 0 (by decide))
  have Z6272 := (m.poolC false [15, 39] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [15, 53] [40] 1 0 (by decide))
  have Z6280 := (m.poolC false [15, 53] [46] 0 1 (by decide))
  have Z6281 := (m.poolC false [15, 54] [40] 0 0 (by decide))
  have Z6288 := (m.poolC false [15, 57] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6308 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [17, 27] [40] 1 0 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6326 := (m.poolC false [17, 39] [40] 1 0 (by decide))
  have Z6328 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [17, 57] [40] 1 0 (by decide))
  have Z6344 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6378 := (m.poolC false [18, 39] [40] 1 0 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [20, 30] [40] 1 0 (by decide))
  have Z6420 := (m.poolC false [20, 30] [46] 0 1 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6436 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6444 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [24, 27] [40] 1 0 (by decide))
  have Z6496 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6498 := (m.poolC false [24, 29] [40] 1 0 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6526 := (m.poolC false [24, 57] [40] 1 0 (by decide))
  have Z6528 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6537 := (m.poolC false [27, 30] [40] 0 0 (by decide))
  have Z6540 := (m.poolC false [27, 30] [46] 0 1 (by decide))
  have Z6545 := (m.poolC false [27, 39] [40] 0 0 (by decide))
  have Z6548 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 57] [40] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [29, 30] [46] 0 1 (by decide))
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
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6596 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6605 := (m.poolC false [30, 39] [40] 0 0 (by decide))
  have Z6616 := (m.poolC false [30, 53] [46] 0 1 (by decide))
  have Z6620 := (m.poolC false [30, 54] [46] 0 1 (by decide))
  have Z6624 := (m.poolC false [30, 57] [46] 0 1 (by decide))
  have Z6630 := (m.poolC false [33, 39] [40] 1 0 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6648 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6657 := (m.poolC false [39, 53] [40] 0 0 (by decide))
  have Z6658 := (m.poolC false [39, 53] [40] 1 0 (by decide))
  have Z6660 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [39, 54] [40] 1 0 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6696 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 30] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 15, 24] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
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
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [15, 18, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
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
  have Z7343 := (m.poolC false [15, 24, 27] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [15, 24, 51] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [15, 24, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [15, 24, 57] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [15, 30, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [17, 30, 57] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [20, 30, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 27, 30] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 29, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 30, 39] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [24, 54, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 30, 57] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [30, 39, 57] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  intro h16 h23 h30 h63 h64 h74 h78 h87 h88 h92 h96 h108 h120 h124 h127 h128
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u10 := (R u74 Z459 74)
  have u24 := (R u88 Z1201 88)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u47 := (R u63 (R u45 (R u43 Z2394 43) 45) 63)
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s36388 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3463,(R Z7371 u16 16),(R u1 Z3 1)⟩,⟨Z776,(R Z4556 u96 96),Z776,Z776⟩,⟨Z1769,(R Z5237 u96 96),Z1769,Z1769⟩,⟨(R u113 Z2512 113),Z6300,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z164,Z3683,(R Z7526 u92 92),Z164⟩,⟨(R u88 Z1021 88),(R Z4828 u96 96),(R u88 Z1021 88),(R u88 Z1021 88)⟩,⟨Z1956,Z5431,Z1956,Z1956⟩,⟨Z2681,Z6624,Z2681,Z2681⟩⟩,⟨⟨(R Z299 u78 78),Z3878,(R Z7783 u30 30),(R Z299 u78 78)⟩,⟨Z1290,(R Z4981 u96 96),Z1290,Z1290⟩,⟨Z2065,Z5591,Z2065,Z2065⟩,⟨(R u113 Z2928 113),Z6863,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z512,Z4224,Z512,Z512⟩,⟨Z1497,(R Z5115 u78 78),Z1497,Z1497⟩,⟨(R u45 Z2306 45),Z5789,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R Z3183 u30 30),Z7071,(R Z3183 u30 30),(R Z3183 u30 30)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3519,Z7400,(R u65 Z28 65)⟩,⟨(R u113 (R u65 Z875 65) 113),Z4600,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u107 Z1815 107),(R Z5268 u96 96),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u49 Z2529 49),Z6378,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z184,Z3735,(R (R Z7588 u30 30) u92 92),Z184⟩,⟨Z1078,Z4878,Z1078,Z1078⟩,⟨Z1982,(R (R (R Z5511 u23 23) u87 87) u96 96),Z1982,Z1982⟩,⟨Z2731,(R Z6732 u16 16),Z2731,Z2731⟩⟩,⟨⟨(R Z351 u87 87),Z4004,(R Z351 u87 87),(R Z351 u87 87)⟩,⟨(R u74 Z1341 74),(R Z5014 u96 96),(R u74 Z1341 74),(R u74 Z1341 74)⟩,⟨Z2093,Z5658,Z2093,Z2093⟩,⟨(R u124 Z2973 124),(R Z6928 u16 16),(R u124 Z2973 124),(R u124 Z2973 124)⟩⟩,⟨⟨(R u107 Z558 107),(R (R Z4373 u23 23) u87 87),(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1517,(R Z5140 u78 78),Z1517,Z1517⟩,⟨(R u109 Z2323 109),Z5972,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R (R u63 (R Z3232 u47 47) 63) u64 64),(R Z7293 u16 16),(R (R u63 (R Z3232 u47 47) 63) u64 64),(R (R u63 (R Z3232 u47 47) 63) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3595,Z7439,(R u65 Z65 65)⟩,⟨Z930,(R Z4741 u96 96),Z930,Z930⟩,⟨Z1862,(R (R Z5313 u23 23) u87 87),Z1862,Z1862⟩,⟨(R u49 Z2576 49),(R Z6496 u92 92),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R u65 Z221 65),Z3774,(R (R Z7688 u30 30) u92 92),(R u65 Z221 65)⟩,⟨(R u88 Z1125 88),(R Z4919 u78 78),(R u88 Z1125 88),(R u88 Z1125 88)⟩,⟨(R Z2017 u47 47),(R (R Z5534 u23 23) u87 87),(R Z2017 u47 47),(R Z2017 u47 47)⟩,⟨Z2778,(R Z6784 u30 30),Z2778,Z2778⟩⟩,⟨⟨Z386,Z4100,Z386,Z386⟩,⟨Z1386,(R Z5061 u78 78),Z1386,Z1386⟩,⟨(R u74 Z2200 74),(R Z5708 u96 96),(R u74 Z2200 74),(R u74 Z2200 74)⟩,⟨Z2999,Z6963,Z2999,Z2999⟩⟩,⟨⟨(R u45 Z625 45),(R (R Z4401 u23 23) u87 87),(R u45 Z625 45),(R u45 Z625 45)⟩,⟨(R u63 Z1579 63),(R Z5165 u78 78),(R u63 Z1579 63),(R u63 Z1579 63)⟩,⟨(R u45 Z2339 45),Z6070,(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨Z3352,(R Z7313 u16 16),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3644,(R Z7459 u30 30),(R u65 Z125 65)⟩,⟨Z986,(R (R Z4785 u23 23) u87 87),Z986,Z986⟩,⟨(R Z1889 u108 108),Z5371,(R Z1889 u108 108),(R Z1889 u108 108)⟩,⟨Z2640,(R Z6574 u30 30),Z2640,Z2640⟩⟩,⟨⟨Z267,Z3830,(R (R Z7739 u30 30) u92 92),Z267⟩,⟨(R (R (R u88 (R Z1249 u87 87) 88) u96 96) u120 120),Z4959,(R (R (R u88 (R Z1249 u87 87) 88) u96 96) u120 120),(R (R (R u88 (R Z1249 u87 87) 88) u96 96) u120 120)⟩,⟨Z2049,(R (R Z5560 u23 23) u87 87),Z2049,Z2049⟩,⟨(R (R (R Z2835 u87 87) u120 120) u127 127),(R (R Z6839 u30 30) u92 92),(R (R (R Z2835 u87 87) u120 120) u127 127),(R (R (R Z2835 u87 87) u120 120) u127 127)⟩⟩,⟨⟨(R u74 (R u65 Z437 65) 74),(R Z4160 u78 78),(R u74 (R u65 Z437 65) 74),(R u74 (R u65 Z437 65) 74)⟩,⟨Z1419,(R Z5081 u78 78),Z1419,Z1419⟩,⟨(R u107 Z2235 107),(R Z5755 u96 96),(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨(R u45 Z3111 45),Z7010,(R u45 Z3111 45),(R u45 Z3111 45)⟩⟩,⟨⟨Z724,Z4472,Z724,Z724⟩,⟨(R (R (R Z1650 u16 16) u24 24) u64 64),Z5202,(R (R (R Z1650 u16 16) u24 24) u64 64),(R (R (R Z1650 u16 16) u24 24) u64 64)⟩,⟨(R u128 Z2475 128),(R Z6236 u16 16),(R u128 Z2475 128),(R u128 Z2475 128)⟩,⟨Z3395,(R Z7348 u16 16),Z3395,Z3395⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3488,(R Z7378 u16 16),(R u1 Z9 1)⟩,⟨Z821,(R Z4561 u96 96),Z821,Z821⟩,⟨Z1775,Z5249,Z1775,Z1775⟩,⟨(R u113 Z2516 113),(R Z6312 u92 92),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z172,Z3696,(R Z7532 u30 30),Z172⟩,⟨(R u88 Z1028 88),(R Z4849 u96 96),(R u88 Z1028 88),(R u88 Z1028 88)⟩,⟨Z1965,Z5435,Z1965,Z1965⟩,⟨(R u49 Z2693 49),Z6657,(R u49 Z2693 49),(R u49 Z2693 49)⟩⟩,⟨⟨(R Z323 u23 23),Z3882,(R Z7788 u30 30),(R Z323 u23 23)⟩,⟨Z1299,(R Z4992 u96 96),Z1299,Z1299⟩,⟨Z2069,(R Z5609 u96 96),Z2069,Z2069⟩,⟨Z2946,Z6872,Z2946,Z2946⟩⟩,⟨⟨(R u43 Z522 43),Z4246,(R u43 Z522 43),(R u43 Z522 43)⟩,⟨Z1501,(R Z5120 u78 78),Z1501,Z1501⟩,⟨(R u45 Z2311 45),Z5797,(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨(R u128 Z3188 128),(R Z7098 u30 30),(R u128 Z3188 128),(R u128 Z3188 128)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3525,Z7406,(R u65 Z32 65)⟩,⟨Z904,Z4674,Z904,Z904⟩,⟨(R u107 Z1828 107),(R Z5272 u96 96),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u113 Z2549 113),(R Z6416 u30 30),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z188,Z3756,(R Z7595 u92 92),Z188⟩,⟨Z1093,(R Z4885 u120 120),Z1093,Z1093⟩,⟨Z1986,(R (R Z5519 u23 23) u87 87),Z1986,Z1986⟩,⟨Z2748,(R Z6765 u16 16),Z2748,Z2748⟩⟩,⟨⟨Z357,Z4044,Z357,Z357⟩,⟨Z1351,Z5027,Z1351,Z1351⟩,⟨(R Z2100 u120 120),(R Z5665 u96 96),(R Z2100 u120 120),(R Z2100 u120 120)⟩,⟨Z2979,(R Z6936 u92 92),Z2979,Z2979⟩⟩,⟨⟨(R (R Z586 u10 10) u16 16),(R (R Z4377 u23 23) u87 87),(R (R Z586 u10 10) u16 16),(R (R Z586 u10 10) u16 16)⟩,⟨Z1554,(R (R Z5148 u78 78) u96 96),Z1554,Z1554⟩,⟨(R u109 Z2327 109),(R Z5996 u30 30),(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨(R u63 (R Z3237 u47 47) 63),(R (R Z7298 u16 16) u30 30),(R u63 (R Z3237 u47 47) 63),(R u63 (R Z3237 u47 47) 63)⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z69 65) 74),Z3615,(R (R Z7444 u30 30) u92 92),(R u74 (R u65 Z69 65) 74)⟩,⟨Z934,(R (R (R Z4754 u23 23) u78 78) u87 87),Z934,Z934⟩,⟨Z1867,(R (R (R Z5330 u23 23) u87 87) u96 96),Z1867,Z1867⟩,⟨(R u49 Z2591 49),Z6528,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R u65 Z231 65),Z3799,(R Z7702 u30 30),(R u65 Z231 65)⟩,⟨(R u88 Z1133 88),Z4926,(R u88 Z1133 88),(R u88 Z1133 88)⟩,⟨(R Z2022 u47 47),(R (R (R Z5538 u23 23) u87 87) u120 120),(R Z2022 u47 47),(R Z2022 u47 47)⟩,⟨(R Z2782 u120 120),Z6790,(R Z2782 u120 120),(R Z2782 u120 120)⟩⟩,⟨⟨(R u88 Z391 88),(R Z4124 u78 78),(R u88 Z391 88),(R u88 Z391 88)⟩,⟨Z1403,(R Z5065 u78 78),Z1403,Z1403⟩,⟨(R u43 Z2213 43),(R Z5712 u96 96),(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨(R u124 (R u107 Z3028 107) 124),Z6990,(R u124 (R u107 Z3028 107) 124),(R u124 (R u107 Z3028 107) 124)⟩⟩,⟨⟨(R u109 Z657 109),(R (R (R Z4405 u23 23) u87 87) u120 120),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨(R u63 Z1588 63),(R Z5170 u78 78),(R u63 Z1588 63),(R u63 Z1588 63)⟩,⟨(R u109 Z2360 109),Z6086,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3372,(R Z7321 u16 16),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3654,Z7466,(R u65 Z130 65)⟩,⟨Z992,Z4801,Z992,Z992⟩,⟨(R u45 Z1904 45),(R Z5380 u96 96),(R u45 Z1904 45),(R u45 Z1904 45)⟩,⟨Z2651,(R Z6582 u30 30),Z2651,Z2651⟩⟩,⟨⟨Z276,Z3843,(R Z7748 u92 92),Z276⟩,⟨(R (R (R u88 Z1253 88) u96 96) u120 120),(R (R Z4966 u23 23) u87 87),(R (R (R u88 Z1253 88) u96 96) u120 120),(R (R (R u88 Z1253 88) u96 96) u120 120)⟩,⟨Z2053,(R (R Z5566 u23 23) u87 87),Z2053,Z2053⟩,⟨(R (R Z2839 u87 87) u127 127),(R Z6844 u92 92),(R (R Z2839 u87 87) u127 127),(R (R Z2839 u87 87) u127 127)⟩⟩,⟨⟨(R u74 Z488 74),(R (R Z4176 u78 78) u120 120),(R u74 Z488 74),(R u74 Z488 74)⟩,⟨Z1427,(R (R Z5098 u78 78) u120 120),Z1427,Z1427⟩,⟨(R u107 Z2239 107),(R Z5761 u96 96),(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R u63 (R u45 Z3121 45) 63),Z7023,(R u63 (R u45 Z3121 45) 63),(R u63 (R u45 Z3121 45) 63)⟩⟩,⟨⟨(R (R Z749 u16 16) u47 47),Z4484,(R (R Z749 u16 16) u47 47),(R (R Z749 u16 16) u47 47)⟩,⟨(R u49 (R u1 Z1694 1) 49),(R (R Z5222 u23 23) u87 87),(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨(R u49 Z2490 49),(R (R Z6256 u16 16) u92 92),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3433,(R (R Z7354 u16 16) u92 92),Z3433,Z3433⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3495,(R Z7383 u16 16),(R u65 Z20 65)⟩,⟨(R (R Z827 u78 78) u96 96),(R Z4568 u96 96),(R (R Z827 u78 78) u96 96),(R (R Z827 u78 78) u96 96)⟩,⟨Z1781,Z5253,Z1781,Z1781⟩,⟨(R u113 Z2521 113),Z6326,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z176,Z3712,Z7540,Z176⟩,⟨Z1042,(R Z4861 u96 96),Z1042,Z1042⟩,⟨Z1969,Z5445,Z1969,Z1969⟩,⟨(R u113 Z2712 113),Z6694,(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨Z333,Z3886,Z7798,Z333⟩,⟨Z1305,(R Z5002 u96 96),Z1305,Z1305⟩,⟨Z2077,Z5625,Z2077,Z2077⟩,⟨Z2963,Z6898,Z2963,Z2963⟩⟩,⟨⟨(R u107 Z542 107),Z4266,(R u107 Z542 107),(R u107 Z542 107)⟩,⟨Z1506,(R Z5129 u78 78),Z1506,Z1506⟩,⟨(R u109 Z2315 109),Z5818,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R u128 Z3197 128),(R Z7139 u30 30),(R u128 Z3197 128),(R u128 Z3197 128)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3557,(R Z7414 u30 30),(R u1 Z38 1)⟩,⟨Z908,Z4688,Z908,Z908⟩,⟨Z1841,Z5280,Z1841,Z1841⟩,⟨(R u113 Z2553 113),Z6426,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z192,Z3761,(R Z7600 u30 30),Z192⟩,⟨Z1102,(R Z4904 u78 78),Z1102,Z1102⟩,⟨Z1990,(R (R Z5524 u23 23) u87 87),Z1990,Z1990⟩,⟨Z2755,(R Z6772 u16 16),Z2755,Z2755⟩⟩,⟨⟨(R (R Z378 u16 16) u24 24),Z4062,(R (R Z378 u16 16) u24 24),(R (R Z378 u16 16) u24 24)⟩,⟨Z1360,Z5042,Z1360,Z1360⟩,⟨(R u109 (R u107 Z2139 107) 109),Z5672,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨(R u124 Z2986 124),Z6940,(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩,⟨⟨(R (R Z591 u10 10) u16 16),(R (R (R Z4381 u23 23) u87 87) u96 96),(R (R Z591 u10 10) u16 16),(R (R Z591 u10 10) u16 16)⟩,⟨(R (R Z1569 u78 78) u96 96),(R (R Z5152 u78 78) u96 96),(R (R Z1569 u78 78) u96 96),(R (R Z1569 u78 78) u96 96)⟩,⟨(R u45 Z2331 45),Z6012,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3318,(R Z7302 u16 16),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3619,(R Z7449 u92 92),(R u1 Z89 1)⟩,⟨(R Z959 u23 23),(R Z4760 u78 78),(R Z959 u23 23),(R Z959 u23 23)⟩,⟨Z1875,Z5346,Z1875,Z1875⟩,⟨(R u113 Z2605 113),(R Z6540 u92 92),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u65 Z239 65),Z3813,Z7721,(R u65 Z239 65)⟩,⟨(R u88 Z1137 88),Z4935,(R u88 Z1137 88),(R u88 Z1137 88)⟩,⟨Z2034,(R (R (R Z5544 u23 23) u87 87) u96 96),Z2034,Z2034⟩,⟨Z2787,Z6801,Z2787,Z2787⟩⟩,⟨⟨(R u88 Z395 88),(R (R (R Z4136 u23 23) u78 78) u87 87),(R u88 Z395 88),(R u88 Z395 88)⟩,⟨(R Z1409 u92 92),(R (R Z5069 u78 78) u120 120),(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨(R u43 Z2218 43),Z5723,(R u43 Z2218 43),(R u43 Z2218 43)⟩,⟨(R u107 Z3045 107),(R Z6997 u92 92),(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩,⟨⟨(R u109 Z664 109),(R (R Z4414 u23 23) u87 87),(R u109 Z664 109),(R u109 Z664 109)⟩,⟨(R (R (R Z1620 u87 87) u96 96) u127 127),(R Z5176 u78 78),(R (R (R Z1620 u87 87) u96 96) u127 127),(R (R (R Z1620 u87 87) u96 96) u127 127)⟩,⟨(R u109 (R u107 Z2419 107) 109),Z6118,(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,⟨Z3380,(R Z7325 u16 16),Z3380,Z3380⟩⟩⟩,⟨⟨⟨Z148,Z3668,Z7476,Z148⟩,⟨Z999,(R (R (R Z4816 u23 23) u87 87) u96 96),Z999,Z999⟩,⟨(R u109 Z1925 109),(R (R Z5420 u23 23) u87 87),(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨(R u124 Z2662 124),(R Z6588 u30 30),(R u124 Z2662 124),(R u124 Z2662 124)⟩⟩,⟨⟨Z286,Z3861,(R Z7756 u92 92),Z286⟩,⟨Z1275,(R (R Z4970 u23 23) u87 87),Z1275,Z1275⟩,⟨Z2057,(R (R (R Z5573 u23 23) u87 87) u120 120),Z2057,Z2057⟩,⟨Z2852,(R Z6850 u30 30),Z2852,Z2852⟩⟩,⟨⟨(R u74 Z500 74),(R (R Z4200 u23 23) u87 87),(R u74 Z500 74),(R u74 Z500 74)⟩,⟨Z1477,(R (R (R (R Z5105 u23 23) u78 78) u87 87) u96 96),Z1477,Z1477⟩,⟨(R u43 Z2244 43),(R Z5768 u96 96),(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨(R u109 Z3150 109),(R Z7055 u16 16),(R u109 Z3150 109),(R u109 Z3150 109)⟩⟩,⟨⟨Z753,Z4508,Z753,Z753⟩,⟨(R u113 (R u65 Z1723 65) 113),(R (R Z5226 u23 23) u87 87),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u49 Z2496 49),(R Z6266 u16 16),(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3451,(R (R Z7362 u16 16) u30 30),Z3451,Z3451⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3501,(R Z7389 u16 16),(R u65 Z24 65)⟩,⟨(R u49 (R u1 Z849 1) 49),(R (R Z4575 u96 96) u120 120),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u43 Z1792 43),Z5260,(R u43 Z1792 43),(R u43 Z1792 43)⟩,⟨(R u49 Z2525 49),Z6342,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z180,Z3718,Z7558,Z180⟩,⟨Z1067,Z4868,Z1067,Z1067⟩,⟨Z1976,Z5449,Z1976,Z1976⟩,⟨(R u113 Z2719 113),(R Z6722 u30 30),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R Z347 u87 87),Z3984,Z7834,(R Z347 u87 87)⟩,⟨Z1311,Z5007,Z1311,Z1311⟩,⟨Z2084,(R Z5653 u96 96),Z2084,Z2084⟩,⟨(R Z2968 u60 60),(R Z6921 u16 16),(R Z2968 u60 60),(R Z2968 u60 60)⟩⟩,⟨⟨(R u107 Z551 107),Z4318,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1513,(R Z5133 u78 78),Z1513,Z1513⟩,⟨(R u109 Z2319 109),(R Z5843 u120 120),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3202,Z7152,Z3202,Z3202⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3578,(R Z7434 u92 92),(R u1 Z45 1)⟩,⟨Z923,(R Z4733 u78 78),Z923,Z923⟩,⟨Z1856,Z5293,Z1856,Z1856⟩,⟨(R u113 Z2557 113),Z6438,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R u1 Z200 1),Z3765,Z7608,(R u1 Z200 1)⟩,⟨(R (R Z1121 u24 24) u30 30),(R Z4910 u78 78),(R (R Z1121 u24 24) u30 30),(R (R Z1121 u24 24) u30 30)⟩,⟨Z1994,(R (R (R Z5528 u23 23) u87 87) u120 120),Z1994,Z1994⟩,⟨Z2768,(R Z6776 u16 16),Z2768,Z2768⟩⟩,⟨⟨(R u88 Z382 88),Z4076,(R u88 Z382 88),(R u88 Z382 88)⟩,⟨Z1368,Z5049,Z1368,Z1368⟩,⟨Z2176,Z5685,Z2176,Z2176⟩,⟨Z2990,Z6953,Z2990,Z2990⟩⟩,⟨⟨(R u74 Z602 74),(R (R Z4388 u23 23) u87 87),(R u74 Z602 74),(R u74 Z602 74)⟩,⟨Z1573,(R Z5158 u78 78),Z1573,Z1573⟩,⟨(R u45 Z2335 45),Z6050,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3327,(R Z7307 u16 16),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3635,(R Z7455 u30 30),(R u65 Z115 65)⟩,⟨Z982,(R Z4766 u78 78),Z982,Z982⟩,⟨(R Z1884 u108 108),Z5358,(R Z1884 u108 108),(R Z1884 u108 108)⟩,⟨(R u113 Z2617 113),(R Z6554 u92 92),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z258,Z3825,(R (R Z7735 u30 30) u92 92),Z258⟩,⟨Z1141,Z4953,Z1141,Z1141⟩,⟨Z2044,(R (R (R Z5549 u23 23) u87 87) u96 96),Z2044,Z2044⟩,⟨(R u63 Z2801 63),Z6812,(R u63 Z2801 63),(R u63 Z2801 63)⟩⟩,⟨⟨(R u88 Z399 88),(R Z4146 u78 78),(R u88 Z399 88),(R u88 Z399 88)⟩,⟨Z1414,(R Z5076 u78 78),Z1414,Z1414⟩,⟨(R (R u43 Z2225 43) u47 47),Z5738,(R (R u43 Z2225 43) u47 47),(R (R u43 Z2225 43) u47 47)⟩,⟨(R u128 (R u124 Z3089 124) 128),(R Z7003 u30 30),(R u128 (R u124 Z3089 124) 128),(R u128 (R u124 Z3089 124) 128)⟩⟩,⟨⟨(R (R (R Z694 u10 10) u16 16) u30 30),(R Z4430 u96 96),(R (R (R Z694 u10 10) u16 16) u30 30),(R (R (R Z694 u10 10) u16 16) u30 30)⟩,⟨(R (R (R Z1646 u16 16) u24 24) u30 30),(R (R Z5194 u23 23) u87 87),(R (R (R Z1646 u16 16) u24 24) u30 30),(R (R (R Z1646 u16 16) u24 24) u30 30)⟩,⟨(R (R Z2457 u16 16) u47 47),Z6140,(R (R Z2457 u16 16) u47 47),(R (R Z2457 u16 16) u47 47)⟩,⟨Z3388,(R Z7329 u16 16),Z3388,Z3388⟩⟩⟩,⟨⟨⟨Z160,Z3675,(R Z7491 u92 92),Z160⟩,⟨Z1009,(R (R Z4821 u23 23) u87 87),Z1009,Z1009⟩,⟨Z1939,(R (R Z5424 u23 23) u87 87),Z1939,Z1939⟩,⟨(R u124 Z2669 124),(R Z6596 u30 30),(R u124 Z2669 124),(R u124 Z2669 124)⟩⟩,⟨⟨(R Z295 u78 78),Z3874,(R Z7776 u30 30),(R Z295 u78 78)⟩,⟨Z1281,(R (R Z4974 u23 23) u87 87),Z1281,Z1281⟩,⟨Z2061,(R (R (R Z5582 u23 23) u87 87) u120 120),Z2061,Z2061⟩,⟨(R (R Z2865 u24 24) u64 64),Z6856,(R (R Z2865 u24 24) u64 64),(R (R Z2865 u24 24) u64 64)⟩⟩,⟨⟨(R (R u74 Z507 74) u78 78),Z4210,(R (R u74 Z507 74) u78 78),(R (R u74 Z507 74) u78 78)⟩,⟨Z1493,(R (R (R Z5109 u23 23) u78 78) u87 87),Z1493,Z1493⟩,⟨(R u43 Z2251 43),(R (R Z5775 u96 96) u120 120),(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨(R Z3179 u64 64),(R Z7061 u16 16),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨Z772,(R Z4516 u96 96),Z772,Z772⟩,⟨Z1754,(R (R Z5230 u23 23) u87 87),Z1754,Z1754⟩,⟨(R u113 Z2508 113),(R Z6280 u16 16),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3456,(R (R Z7366 u16 16) u30 30),Z3456,Z3456⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3464,(R Z7373 u16 16),(R u1 Z4 1)⟩,⟨Z808,(R Z4557 u96 96),Z808,Z808⟩,⟨Z1770,Z5242,Z1770,Z1770⟩,⟨(R u113 Z2513 113),Z6306,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z165,Z3684,(R Z7527 u92 92),Z165⟩,⟨(R u88 Z1022 88),Z4838,(R u88 Z1022 88),(R u88 Z1022 88)⟩,⟨Z1959,Z5432,Z1959,Z1959⟩,⟨(R u49 Z2682 49),Z6630,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z300,Z3879,(R Z7784 u30 30),Z300⟩,⟨Z1292,Z4985,Z1292,Z1292⟩,⟨Z2066,Z5592,Z2066,Z2066⟩,⟨(R u113 Z2934 113),Z6869,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u43 Z516 43),Z4232,(R u43 Z516 43),(R u43 Z516 43)⟩,⟨Z1498,(R (R Z5117 u78 78) u96 96),Z1498,Z1498⟩,⟨(R u45 Z2308 45),Z5791,(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨(R (R Z3184 u30 30) u64 64),(R Z7073 u30 30),(R (R Z3184 u30 30) u64 64),(R (R Z3184 u30 30) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3521,(R Z7401 u92 92),(R u65 Z29 65)⟩,⟨(R u113 (R u65 Z876 65) 113),Z4616,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u107 Z1818 107),(R Z5269 u96 96),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u49 Z2530 49),Z6406,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z185,Z3737,(R Z7590 u92 92),Z185⟩,⟨(R Z1089 u87 87),(R Z4879 u120 120),(R Z1089 u87 87),(R Z1089 u87 87)⟩,⟨Z1983,(R (R Z5515 u23 23) u87 87),Z1983,Z1983⟩,⟨Z2734,Z6740,Z2734,Z2734⟩⟩,⟨⟨(R Z352 u87 87),Z4008,(R Z352 u87 87),(R Z352 u87 87)⟩,⟨Z1342,(R (R Z5017 u96 96) u120 120),Z1342,Z1342⟩,⟨(R Z2096 u120 120),Z5661,(R Z2096 u120 120),(R Z2096 u120 120)⟩,⟨(R u124 Z2975 124),(R Z6929 u16 16),(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩,⟨⟨Z565,(R (R Z4374 u23 23) u87 87),Z565,Z565⟩,⟨Z1518,(R Z5141 u78 78),Z1518,Z1518⟩,⟨(R u109 Z2324 109),Z5978,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R (R u63 (R Z3234 u47 47) 63) u64 64),(R Z7294 u16 16),(R (R u63 (R Z3234 u47 47) 63) u64 64),(R (R u63 (R Z3234 u47 47) 63) u64 64)⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z66 65) 74),Z3596,Z7440,(R u74 (R u65 Z66 65) 74)⟩,⟨Z931,Z4746,Z931,Z931⟩,⟨Z1863,Z5314,Z1863,Z1863⟩,⟨(R u49 Z2579 49),(R Z6498 u30 30),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R u65 Z225 65),Z3793,(R Z7689 u92 92),(R u65 Z225 65)⟩,⟨Z1128,Z4921,Z1128,Z1128⟩,⟨(R Z2018 u47 47),(R (R Z5535 u23 23) u87 87),(R Z2018 u47 47),(R Z2018 u47 47)⟩,⟨Z2779,Z6786,Z2779,Z2779⟩⟩,⟨⟨(R u88 Z387 88),Z4104,(R u88 Z387 88),(R u88 Z387 88)⟩,⟨Z1397,(R Z5062 u78 78),Z1397,Z1397⟩,⟨(R u74 Z2201 74),(R Z5709 u96 96),(R u74 Z2201 74),(R u74 Z2201 74)⟩,⟨(R u63 (R u43 Z3011 43) 63),Z6965,(R u63 (R u43 Z3011 43) 63),(R u63 (R u43 Z3011 43) 63)⟩⟩,⟨⟨(R u45 Z627 45),(R (R Z4402 u23 23) u87 87),(R u45 Z627 45),(R u45 Z627 45)⟩,⟨(R u63 Z1582 63),(R Z5166 u78 78),(R u63 Z1582 63),(R u63 Z1582 63)⟩,⟨(R u109 Z2356 109),Z6072,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3353,(R Z7315 u16 16),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3649,Z7462,(R u65 Z126 65)⟩,⟨(R Z988 u87 87),Z4787,(R Z988 u87 87),(R Z988 u87 87)⟩,⟨Z1890,(R Z5374 u96 96),Z1890,Z1890⟩,⟨Z2647,(R Z6576 u30 30),Z2647,Z2647⟩⟩,⟨⟨Z268,Z3831,(R Z7742 u92 92),Z268⟩,⟨(R (R u88 (R Z1250 u87 87) 88) u120 120),Z4960,(R (R u88 (R Z1250 u87 87) 88) u120 120),(R (R u88 (R Z1250 u87 87) 88) u120 120)⟩,⟨Z2050,(R (R Z5561 u23 23) u87 87),Z2050,Z2050⟩,⟨(R (R Z2836 u87 87) u120 120),(R Z6840 u92 92),(R (R Z2836 u87 87) u120 120),(R (R Z2836 u87 87) u120 120)⟩⟩,⟨⟨(R u74 (R u65 Z440 65) 74),(R Z4166 u78 78),(R u74 (R u65 Z440 65) 74),(R u74 (R u65 Z440 65) 74)⟩,⟨Z1421,(R (R (R Z5088 u23 23) u78 78) u87 87),Z1421,Z1421⟩,⟨(R u107 Z2236 107),(R Z5756 u96 96),(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨(R u45 Z3115 45),Z7012,(R u45 Z3115 45),(R u45 Z3115 45)⟩⟩,⟨⟨(R (R Z746 u16 16) u47 47),(R Z4474 u96 96),(R (R Z746 u16 16) u47 47),(R (R Z746 u16 16) u47 47)⟩,⟨(R (R (R (R Z1651 u16 16) u24 24) u30 30) u64 64),Z5206,(R (R (R (R Z1651 u16 16) u24 24) u30 30) u64 64),(R (R (R (R Z1651 u16 16) u24 24) u30 30) u64 64)⟩,⟨(R u128 Z2477 128),(R Z6242 u16 16),(R u128 Z2477 128),(R u128 Z2477 128)⟩,⟨Z3397,(R Z7349 u16 16),Z3397,Z3397⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3489,(R Z7379 u16 16),(R u1 Z12 1)⟩,⟨(R (R Z824 u78 78) u96 96),(R Z4562 u96 96),(R (R Z824 u78 78) u96 96),(R (R Z824 u78 78) u96 96)⟩,⟨Z1778,Z5250,Z1778,Z1778⟩,⟨(R u113 Z2517 113),(R Z6314 u30 30),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z173,Z3707,(R Z7533 u30 30),Z173⟩,⟨Z1031,Z4854,Z1031,Z1031⟩,⟨Z1966,Z5437,Z1966,Z1966⟩,⟨(R u49 Z2694 49),Z6658,(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨Z328,Z3883,(R Z7791 u30 30),Z328⟩,⟨Z1301,Z4996,Z1301,Z1301⟩,⟨Z2071,(R Z5610 u96 96),Z2071,Z2071⟩,⟨Z2952,Z6875,Z2952,Z2952⟩⟩,⟨⟨(R u43 Z525 43),Z4248,(R u43 Z525 43),(R u43 Z525 43)⟩,⟨Z1503,(R Z5125 u78 78),Z1503,Z1503⟩,⟨(R (R u45 Z2312 45) u47 47),(R Z5798 u120 120),(R (R u45 Z2312 45) u47 47),(R (R u45 Z2312 45) u47 47)⟩,⟨Z3191,Z7126,Z3191,Z3191⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3528,Z7408,(R u65 Z34 65)⟩,⟨Z905,Z4676,Z905,Z905⟩,⟨(R u107 Z1830 107),(R (R Z5273 u96 96) u120 120),(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨(R u113 Z2550 113),Z6418,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z189,Z3758,(R Z7597 u30 30),Z189⟩,⟨(R Z1094 u87 87),Z4892,(R Z1094 u87 87),(R Z1094 u87 87)⟩,⟨Z1987,(R (R Z5521 u23 23) u87 87),Z1987,Z1987⟩,⟨Z2749,(R Z6766 u16 16),Z2749,Z2749⟩⟩,⟨⟨Z360,(R Z4050 u78 78),Z360,Z360⟩,⟨(R u74 Z1352 74),Z5034,(R u74 Z1352 74),(R u74 Z1352 74)⟩,⟨(R Z2101 u120 120),(R Z5666 u96 96),(R Z2101 u120 120),(R Z2101 u120 120)⟩,⟨(R u124 Z2983 124),(R Z6937 u30 30),(R u124 Z2983 124),(R u124 Z2983 124)⟩⟩,⟨⟨(R (R Z587 u10 10) u16 16),(R (R Z4378 u23 23) u87 87),(R (R Z587 u10 10) u16 16),(R (R Z587 u10 10) u16 16)⟩,⟨Z1563,(R (R Z5149 u78 78) u96 96),Z1563,Z1563⟩,⟨(R u109 Z2328 109),Z6000,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R u128 (R u124 Z3302 124) 128),(R Z7299 u16 16),(R u128 (R u124 Z3302 124) 128),(R u128 (R u124 Z3302 124) 128)⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z70 65) 74),Z3616,(R Z7445 u92 92),(R u74 (R u65 Z70 65) 74)⟩,⟨Z936,(R Z4755 u78 78),Z936,Z936⟩,⟨Z1869,Z5340,Z1869,Z1869⟩,⟨(R u113 Z2602 113),(R (R Z6534 u30 30) u92 92),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3800,(R Z7703 u30 30),(R u65 Z232 65)⟩,⟨(R u88 Z1134 88),(R Z4927 u96 96),(R u88 Z1134 88),(R u88 Z1134 88)⟩,⟨Z2026,(R (R Z5540 u23 23) u87 87),Z2026,Z2026⟩,⟨(R Z2783 u120 120),(R Z6796 u92 92),(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨Z392,(R Z4126 u78 78),Z392,Z392⟩,⟨Z1404,(R Z5066 u78 78),Z1404,Z1404⟩,⟨(R u43 Z2214 43),(R (R Z5713 u96 96) u120 120),(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨(R u124 (R u107 Z3033 107) 124),(R (R Z6992 u30 30) u92 92),(R u124 (R u107 Z3033 107) 124),(R u124 (R u107 Z3033 107) 124)⟩⟩,⟨⟨(R u109 Z659 109),(R (R (R Z4406 u23 23) u87 87) u120 120),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨(R u63 Z1591 63),(R Z5172 u78 78),(R u63 Z1591 63),(R u63 Z1591 63)⟩,⟨(R u109 Z2361 109),Z6088,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3373,(R (R Z7322 u16 16) u92 92),Z3373,Z3373⟩⟩⟩,⟨⟨⟨Z139,Z3658,Z7468,Z139⟩,⟨Z993,(R (R Z4813 u23 23) u87 87),Z993,Z993⟩,⟨Z1913,(R Z5404 u120 120),Z1913,Z1913⟩,⟨(R Z2652 u60 60),(R Z6584 u30 30),(R Z2652 u60 60),(R Z2652 u60 60)⟩⟩,⟨⟨Z277,Z3847,(R Z7750 u92 92),Z277⟩,⟨Z1254,(R (R Z4967 u23 23) u87 87),Z1254,Z1254⟩,⟨Z2054,(R (R (R Z5568 u23 23) u87 87) u120 120),Z2054,Z2054⟩,⟨Z2841,(R Z6845 u92 92),Z2841,Z2841⟩⟩,⟨⟨(R u74 Z489 74),(R Z4184 u78 78),(R u74 Z489 74),(R u74 Z489 74)⟩,⟨Z1430,(R (R (R Z5102 u23 23) u78 78) u87 87),Z1430,Z1430⟩,⟨(R u107 Z2240 107),(R Z5763 u96 96),(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R u109 Z3137 109),Z7024,(R u109 Z3137 109),(R u109 Z3137 109)⟩⟩,⟨⟨(R Z750 u47 47),Z4492,(R Z750 u47 47),(R Z750 u47 47)⟩,⟨(R u49 (R u1 Z1697 1) 49),(R (R Z5223 u23 23) u87 87),(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,⟨(R u49 Z2491 49),(R (R Z6258 u16 16) u30 30),(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3434,(R (R Z7357 u16 16) u92 92),Z3434,Z3434⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3496,(R Z7384 u16 16),(R u65 Z21 65)⟩,⟨(R (R Z829 u78 78) u96 96),(R Z4572 u96 96),(R (R Z829 u78 78) u96 96),(R (R Z829 u78 78) u96 96)⟩,⟨Z1782,Z5256,Z1782,Z1782⟩,⟨Z2522,Z6328,Z2522,Z2522⟩⟩,⟨⟨Z177,Z3713,Z7543,Z177⟩,⟨(R Z1063 u23 23),(R Z4863 u96 96),(R Z1063 u23 23),(R Z1063 u23 23)⟩,⟨Z1970,Z5446,Z1970,Z1970⟩,⟨(R u113 Z2713 113),Z6696,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z335,Z3906,Z7803,Z335⟩,⟨Z1306,Z5004,Z1306,Z1306⟩,⟨Z2079,Z5638,Z2079,Z2079⟩,⟨Z2964,(R Z6917 u16 16),Z2964,Z2964⟩⟩,⟨⟨(R u107 Z545 107),Z4270,(R u107 Z545 107),(R u107 Z545 107)⟩,⟨Z1507,(R Z5130 u78 78),Z1507,Z1507⟩,⟨(R u109 Z2316 109),(R Z5819 u120 120),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R u128 Z3198 128),(R Z7140 u30 30),(R u128 Z3198 128),(R u128 Z3198 128)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3559,Z7415,(R u1 Z39 1)⟩,⟨Z920,(R Z4696 u120 120),Z920,Z920⟩,⟨Z1849,(R Z5281 u120 120),Z1849,Z1849⟩,⟨(R u113 Z2554 113),Z6430,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z193,Z3762,(R Z7601 u30 30),Z193⟩,⟨Z1105,(R (R (R Z4907 u23 23) u78 78) u87 87),Z1105,Z1105⟩,⟨Z1991,(R (R Z5525 u23 23) u87 87),Z1991,Z1991⟩,⟨Z2756,(R Z6773 u16 16),Z2756,Z2756⟩⟩,⟨⟨(R (R Z379 u16 16) u24 24),(R (R Z4065 u23 23) u87 87),(R (R Z379 u16 16) u24 24),(R (R Z379 u16 16) u24 24)⟩,⟨Z1361,(R Z5043 u120 120),Z1361,Z1361⟩,⟨(R u109 (R u107 Z2140 107) 109),Z5675,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨(R u124 Z2987 124),Z6944,(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩,⟨⟨(R u74 Z592 74),(R (R (R Z4382 u23 23) u87 87) u96 96),(R u74 Z592 74),(R u74 Z592 74)⟩,⟨(R Z1570 u78 78),(R (R (R Z5153 u78 78) u96 96) u120 120),(R Z1570 u78 78),(R Z1570 u78 78)⟩,⟨(R u45 Z2332 45),Z6032,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3322,(R Z7303 u16 16),Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3620,(R Z7450 u92 92),(R u1 Z91 1)⟩,⟨Z960,(R Z4761 u78 78),Z960,Z960⟩,⟨Z1876,Z5347,Z1876,Z1876⟩,⟨(R u113 Z2612 113),(R Z6545 u92 92),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z244,Z3816,Z7728,Z244⟩,⟨Z1138,Z4939,Z1138,Z1138⟩,⟨Z2035,(R (R (R Z5545 u23 23) u87 87) u96 96),Z2035,Z2035⟩,⟨(R u63 Z2789 63),Z6803,(R u63 Z2789 63),(R u63 Z2789 63)⟩⟩,⟨⟨(R u88 Z396 88),(R Z4140 u78 78),(R u88 Z396 88),(R u88 Z396 88)⟩,⟨(R Z1410 u92 92),(R Z5071 u78 78),(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨(R u43 Z2222 43),Z5727,(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨(R u128 (R u124 Z3079 124) 128),(R Z6999 u92 92),(R u128 (R u124 Z3079 124) 128),(R u128 (R u124 Z3079 124) 128)⟩⟩,⟨⟨(R Z665 u78 78),(R (R Z4416 u23 23) u87 87),(R Z665 u78 78),(R Z665 u78 78)⟩,⟨(R (R Z1621 u96 96) u127 127),(R (R Z5179 u78 78) u120 120),(R (R Z1621 u96 96) u127 127),(R (R Z1621 u96 96) u127 127)⟩,⟨(R u109 (R u107 Z2421 107) 109),Z6120,(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,⟨Z3382,(R Z7326 u16 16),Z3382,Z3382⟩⟩⟩,⟨⟨⟨Z152,Z3671,Z7477,Z152⟩,⟨Z1003,(R (R Z4817 u23 23) u87 87),Z1003,Z1003⟩,⟨(R u109 Z1930 109),(R (R (R Z5421 u23 23) u87 87) u96 96),(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R u124 Z2663 124),(R Z6590 u30 30),(R u124 Z2663 124),(R u124 Z2663 124)⟩⟩,⟨⟨Z289,Z3866,(R Z7759 u92 92),Z289⟩,⟨Z1276,(R (R Z4971 u23 23) u87 87),Z1276,Z1276⟩,⟨Z2058,(R (R Z5575 u23 23) u87 87),Z2058,Z2058⟩,⟨(R Z2861 u64 64),(R Z6851 u30 30),(R Z2861 u64 64),(R Z2861 u64 64)⟩⟩,⟨⟨(R u74 Z501 74),Z4204,(R u74 Z501 74),(R u74 Z501 74)⟩,⟨(R Z1489 u30 30),(R (R (R Z5106 u23 23) u78 78) u87 87),(R Z1489 u30 30),(R Z1489 u30 30)⟩,⟨(R u43 Z2246 43),(R Z5769 u96 96),(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨(R u109 Z3151 109),(R (R Z7058 u16 16) u92 92),(R u109 Z3151 109),(R u109 Z3151 109)⟩⟩,⟨⟨Z755,(R Z4513 u96 96),Z755,Z755⟩,⟨Z1731,(R (R Z5227 u23 23) u87 87),Z1731,Z1731⟩,⟨(R u49 Z2505 49),(R Z6270 u16 16),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3452,(R (R Z7363 u16 16) u30 30),Z3452,Z3452⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3505,(R Z7390 u16 16),(R u65 Z25 65)⟩,⟨(R u49 (R u1 Z850 1) 49),(R (R Z4576 u96 96) u120 120),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u43 Z1793 43),Z5262,(R u43 Z1793 43),(R u43 Z1793 43)⟩,⟨(R u49 Z2526 49),Z6344,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z181,Z3719,(R Z7578 u92 92),Z181⟩,⟨(R Z1068 u23 23),Z4871,(R Z1068 u23 23),(R Z1068 u23 23)⟩,⟨Z1979,(R Z5450 u120 120),Z1979,Z1979⟩,⟨(R u113 Z2720 113),Z6723,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z348,(R (R Z3993 u23 23) u87 87),Z7838,Z348⟩,⟨Z1316,(R Z5008 u120 120),Z1316,Z1316⟩,⟨Z2086,Z5654,Z2086,Z2086⟩,⟨(R Z2970 u60 60),(R (R Z6923 u16 16) u30 30),(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨(R u107 Z554 107),Z4350,(R u107 Z554 107),(R u107 Z554 107)⟩,⟨Z1514,(R Z5136 u78 78),Z1514,Z1514⟩,⟨(R u109 Z2320 109),(R Z5853 u120 120),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3203,Z7158,Z3203,Z3203⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3581,(R Z7435 u30 30),(R u65 Z62 65)⟩,⟨Z924,(R (R Z4737 u23 23) u87 87),Z924,Z924⟩,⟨Z1858,(R Z5294 u120 120),Z1858,Z1858⟩,⟨(R u113 Z2558 113),Z6442,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R u1 Z206 1),Z3767,Z7618,(R u1 Z206 1)⟩,⟨(R u88 Z1122 88),(R (R Z4911 u78 78) u96 96),(R u88 Z1122 88),(R u88 Z1122 88)⟩,⟨Z1995,(R (R Z5530 u23 23) u87 87),Z1995,Z1995⟩,⟨Z2769,Z6779,Z2769,Z2769⟩⟩,⟨⟨Z383,(R Z4082 u96 96),Z383,Z383⟩,⟨Z1369,(R Z5052 u120 120),Z1369,Z1369⟩,⟨(R Z2177 u10 10),Z5691,(R Z2177 u10 10),(R Z2177 u10 10)⟩,⟨Z2991,Z6960,Z2991,Z2991⟩⟩,⟨⟨(R (R Z616 u92 92) u108 108),(R (R Z4392 u23 23) u87 87),(R (R Z616 u92 92) u108 108),(R (R Z616 u92 92) u108 108)⟩,⟨Z1575,(R Z5160 u78 78),Z1575,Z1575⟩,⟨(R u45 Z2336 45),Z6052,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3328,(R Z7309 u16 16),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3637,(R Z7456 u30 30),(R u65 Z116 65)⟩,⟨(R Z983 u87 87),(R (R Z4770 u23 23) u87 87),(R Z983 u87 87),(R Z983 u87 87)⟩,⟨(R Z1885 u108 108),(R Z5363 u96 96),(R Z1885 u108 108),(R Z1885 u108 108)⟩,⟨Z2626,(R Z6562 u92 92),Z2626,Z2626⟩⟩,⟨⟨Z261,Z3826,(R (R Z7736 u30 30) u92 92),Z261⟩,⟨Z1146,Z4954,Z1146,Z1146⟩,⟨Z2046,(R (R Z5551 u23 23) u87 87),Z2046,Z2046⟩,⟨(R u63 Z2804 63),(R Z6830 u30 30),(R u63 Z2804 63),(R u63 Z2804 63)⟩⟩,⟨⟨Z401,(R (R Z4152 u78 78) u96 96),Z401,Z401⟩,⟨Z1415,(R Z5077 u78 78),Z1415,Z1415⟩,⟨(R u107 Z2232 107),(R Z5748 u120 120),(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R u124 (R (R Z3102 u92 92) u108 108) 124),(R Z7004 u30 30),(R u124 (R (R Z3102 u92 92) u108 108) 124),(R u124 (R (R Z3102 u92 92) u108 108) 124)⟩⟩,⟨⟨(R (R Z695 u16 16) u30 30),Z4452,(R (R Z695 u16 16) u30 30),(R (R Z695 u16 16) u30 30)⟩,⟨(R (R (R Z1647 u24 24) u30 30) u64 64),Z5196,(R (R (R Z1647 u24 24) u30 30) u64 64),(R (R (R Z1647 u24 24) u30 30) u64 64)⟩,⟨(R (R (R Z2458 u16 16) u47 47) u64 64),Z6145,(R (R (R Z2458 u16 16) u47 47) u64 64),(R (R (R Z2458 u16 16) u47 47) u64 64)⟩,⟨Z3390,(R Z7330 u16 16),Z3390,Z3390⟩⟩⟩,⟨⟨⟨Z161,Z3677,Z7520,Z161⟩,⟨(R u88 Z1016 88),(R (R (R Z4822 u23 23) u87 87) u120 120),(R u88 Z1016 88),(R u88 Z1016 88)⟩,⟨Z1943,(R (R Z5426 u23 23) u87 87),Z1943,Z1943⟩,⟨Z2670,Z6605,Z2670,Z2670⟩⟩,⟨⟨Z296,Z3875,(R Z7777 u30 30),Z296⟩,⟨Z1284,(R (R (R Z4975 u23 23) u87 87) u120 120),Z1284,Z1284⟩,⟨Z2062,(R Z5588 u96 96),Z2062,Z2062⟩,⟨(R (R Z2866 u24 24) u64 64),Z6857,(R (R Z2866 u24 24) u64 64),(R (R Z2866 u24 24) u64 64)⟩⟩,⟨⟨(R (R u74 Z508 74) u78 78),(R Z4214 u96 96),(R (R u74 Z508 74) u78 78),(R (R u74 Z508 74) u78 78)⟩,⟨Z1494,(R (R (R Z5110 u23 23) u78 78) u87 87),Z1494,Z1494⟩,⟨(R u45 Z2299 45),(R Z5777 u96 96),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R (R Z3180 u30 30) u64 64),(R Z7063 u16 16),(R (R Z3180 u30 30) u64 64),(R (R Z3180 u30 30) u64 64)⟩⟩,⟨⟨Z773,Z4536,Z773,Z773⟩,⟨Z1755,(R (R (R Z5231 u23 23) u87 87) u120 120),Z1755,Z1755⟩,⟨(R u113 Z2509 113),(R Z6281 u16 16),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3458,(R (R Z7367 u16 16) u30 30),Z3458,Z3458⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3465,(R Z7374 u16 16),(R u1 Z5 1)⟩,⟨Z810,(R Z4558 u96 96),Z810,Z810⟩,⟨Z1771,Z5247,Z1771,Z1771⟩,⟨(R u113 Z2514 113),Z6308,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z166,Z3690,(R Z7528 u92 92),Z166⟩,⟨Z1025,(R Z4839 u96 96),Z1025,Z1025⟩,⟨Z1962,(R Z5433 u96 96),Z1962,Z1962⟩,⟨(R u49 Z2687 49),Z6638,(R u49 Z2687 49),(R u49 Z2687 49)⟩⟩,⟨⟨Z309,Z3880,(R Z7785 u30 30),Z309⟩,⟨Z1293,Z4986,Z1293,Z1293⟩,⟨Z2067,Z5593,Z2067,Z2067⟩,⟨(R u113 Z2937 113),Z6870,(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R u43 Z519 43),Z4236,(R u43 Z519 43),(R u43 Z519 43)⟩,⟨Z1499,(R Z5118 u78 78),Z1499,Z1499⟩,⟨(R u45 Z2309 45),(R Z5792 u120 120),(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨(R u128 Z3185 128),(R Z7086 u30 30),(R u128 Z3185 128),(R u128 Z3185 128)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3522,(R Z7402 u30 30),(R u65 Z30 65)⟩,⟨Z883,Z4632,Z883,Z883⟩,⟨(R u107 Z1819 107),(R Z5270 u96 96),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u49 Z2531 49),(R Z6410 u92 92),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z186,Z3739,(R Z7592 u92 92),Z186⟩,⟨(R Z1090 u87 87),Z4881,(R Z1090 u87 87),(R Z1090 u87 87)⟩,⟨Z1984,(R (R Z5516 u23 23) u87 87),Z1984,Z1984⟩,⟨Z2736,Z6742,Z2736,Z2736⟩⟩,⟨⟨Z353,(R Z4010 u96 96),Z353,Z353⟩,⟨(R u74 Z1343 74),(R Z5019 u96 96),(R u74 Z1343 74),(R u74 Z1343 74)⟩,⟨(R Z2098 u120 120),(R Z5663 u96 96),(R Z2098 u120 120),(R Z2098 u120 120)⟩,⟨(R u124 Z2976 124),(R Z6930 u16 16),(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩,⟨⟨Z573,(R (R Z4375 u23 23) u87 87),Z573,Z573⟩,⟨Z1550,(R Z5143 u78 78),Z1550,Z1550⟩,⟨(R u109 Z2325 109),(R Z5992 u92 92),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R (R u63 (R Z3235 u47 47) 63) u64 64),(R Z7296 u16 16),(R (R u63 (R Z3235 u47 47) 63) u64 64),(R (R u63 (R Z3235 u47 47) 63) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3613,Z7441,(R u65 Z67 65)⟩,⟨Z932,(R Z4751 u78 78),Z932,Z932⟩,⟨Z1864,(R (R Z5328 u23 23) u87 87),Z1864,Z1864⟩,⟨(R u49 Z2587 49),Z6518,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R u65 Z226 65),Z3794,(R Z7699 u30 30),(R u65 Z226 65)⟩,⟨Z1129,(R (R Z4923 u23 23) u87 87),Z1129,Z1129⟩,⟨(R Z2020 u47 47),(R (R Z5536 u23 23) u87 87),(R Z2020 u47 47),(R Z2020 u47 47)⟩,⟨Z2780,Z6787,Z2780,Z2780⟩⟩,⟨⟨(R u88 Z389 88),(R Z4108 u120 120),(R u88 Z389 88),(R u88 Z389 88)⟩,⟨Z1398,(R (R Z5063 u78 78) u96 96),Z1398,Z1398⟩,⟨(R Z2202 u108 108),(R Z5710 u96 96),(R Z2202 u108 108),(R Z2202 u108 108)⟩,⟨(R u63 (R u43 Z3016 43) 63),(R Z6982 u92 92),(R u63 (R u43 Z3016 43) 63),(R u63 (R u43 Z3016 43) 63)⟩⟩,⟨⟨(R u45 Z628 45),(R (R Z4403 u23 23) u87 87),(R u45 Z628 45),(R u45 Z628 45)⟩,⟨Z1584,(R Z5167 u78 78),Z1584,Z1584⟩,⟨(R u109 Z2357 109),Z6074,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3357,(R Z7316 u16 16),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3652,Z7464,(R u65 Z127 65)⟩,⟨Z989,Z4792,Z989,Z989⟩,⟨(R u45 Z1892 45),(R Z5375 u96 96),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R Z2649 u60 60),(R Z6578 u30 30),(R Z2649 u60 60),(R Z2649 u60 60)⟩⟩,⟨⟨Z270,Z3832,(R Z7745 u92 92),Z270⟩,⟨(R (R (R u88 (R Z1251 u87 87) 88) u96 96) u120 120),Z4961,(R (R (R u88 (R Z1251 u87 87) 88) u96 96) u120 120),(R (R (R u88 (R Z1251 u87 87) 88) u96 96) u120 120)⟩,⟨Z2051,(R (R (R Z5562 u23 23) u87 87) u120 120),Z2051,Z2051⟩,⟨(R (R (R Z2837 u87 87) u120 120) u127 127),(R Z6842 u92 92),(R (R (R Z2837 u87 87) u120 120) u127 127),(R (R (R Z2837 u87 87) u120 120) u127 127)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4168 u78 78),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1424,(R Z5090 u78 78),Z1424,Z1424⟩,⟨(R u107 Z2237 107),(R (R Z5757 u96 96) u120 120),(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨(R u63 (R u45 Z3117 45) 63),Z7016,(R u63 (R u45 Z3117 45) 63),(R u63 (R u45 Z3117 45) 63)⟩⟩,⟨⟨(R (R Z747 u16 16) u47 47),(R Z4476 u96 96),(R (R Z747 u16 16) u47 47),(R (R Z747 u16 16) u47 47)⟩,⟨Z1678,(R (R Z5208 u23 23) u87 87),Z1678,Z1678⟩,⟨(R u128 Z2481 128),(R Z6244 u16 16),(R u128 Z2481 128),(R u128 Z2481 128)⟩,⟨Z3399,(R Z7351 u16 16),Z3399,Z3399⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3491,(R Z7380 u16 16),(R u1 Z18 1)⟩,⟨(R Z825 u78 78),(R Z4563 u96 96),(R Z825 u78 78),(R Z825 u78 78)⟩,⟨Z1779,Z5251,Z1779,Z1779⟩,⟨(R u113 Z2518 113),(R Z6316 u30 30),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z174,Z3708,(R Z7534 u30 30),Z174⟩,⟨(R u88 Z1034 88),(R Z4859 u96 96),(R u88 Z1034 88),(R u88 Z1034 88)⟩,⟨Z1967,Z5438,Z1967,Z1967⟩,⟨(R u49 Z2700 49),Z6660,(R u49 Z2700 49),(R u49 Z2700 49)⟩⟩,⟨⟨Z330,Z3884,(R Z7792 u30 30),Z330⟩,⟨Z1302,Z4997,Z1302,Z1302⟩,⟨Z2072,(R (R Z5613 u96 96) u120 120),Z2072,Z2072⟩,⟨Z2953,(R Z6892 u30 30),Z2953,Z2953⟩⟩,⟨⟨(R u43 Z530 43),(R (R Z4260 u23 23) u87 87),(R u43 Z530 43),(R u43 Z530 43)⟩,⟨Z1504,(R Z5127 u78 78),Z1504,Z1504⟩,⟨(R u109 Z2313 109),(R Z5803 u120 120),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R u128 Z3195 128),(R (R Z7128 u30 30) u92 92),(R u128 Z3195 128),(R u128 Z3195 128)⟩⟩⟩,⟨⟨⟨Z35,Z3553,Z7412,Z35⟩,⟨Z906,(R Z4680 u120 120),Z906,Z906⟩,⟨Z1833,(R Z5275 u96 96),Z1833,Z1833⟩,⟨(R u113 Z2551 113),Z6420,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z190,Z3759,(R Z7598 u30 30),Z190⟩,⟨Z1095,(R Z4894 u120 120),Z1095,Z1095⟩,⟨Z1988,(R (R (R Z5522 u23 23) u87 87) u96 96),Z1988,Z1988⟩,⟨Z2750,(R (R Z6769 u16 16) u92 92),Z2750,Z2750⟩⟩,⟨⟨Z366,(R Z4052 u78 78),Z366,Z366⟩,⟨(R u74 Z1353 74),Z5036,(R u74 Z1353 74),(R u74 Z1353 74)⟩,⟨(R u45 (R u43 Z2103 43) 45),(R Z5667 u96 96),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨(R u124 Z2984 124),Z6938,(R u124 Z2984 124),(R u124 Z2984 124)⟩⟩,⟨⟨(R (R Z588 u10 10) u16 16),(R (R Z4379 u23 23) u87 87),(R (R Z588 u10 10) u16 16),(R (R Z588 u10 10) u16 16)⟩,⟨(R (R Z1566 u78 78) u96 96),(R (R Z5150 u78 78) u96 96),(R (R Z1566 u78 78) u96 96),(R (R Z1566 u78 78) u96 96)⟩,⟨Z2329,Z6006,Z2329,Z2329⟩,⟨(R u128 (R (R (R Z3314 u96 96) u120 120) u127 127) 128),(R Z7300 u16 16),(R u128 (R (R (R Z3314 u96 96) u120 120) u127 127) 128),(R u128 (R (R (R Z3314 u96 96) u120 120) u127 127) 128)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3617,(R Z7447 u92 92),(R u65 Z71 65)⟩,⟨(R Z957 u23 23),(R Z4756 u78 78),(R Z957 u23 23),(R Z957 u23 23)⟩,⟨Z1870,(R Z5342 u96 96),Z1870,Z1870⟩,⟨(R u113 Z2603 113),(R (R Z6536 u30 30) u92 92),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3810,Z7706,(R u65 Z233 65)⟩,⟨(R u88 Z1135 88),Z4931,(R u88 Z1135 88),(R u88 Z1135 88)⟩,⟨Z2029,(R (R (R Z5542 u23 23) u87 87) u96 96),Z2029,Z2029⟩,⟨(R Z2784 u120 120),(R Z6797 u30 30),(R Z2784 u120 120),(R Z2784 u120 120)⟩⟩,⟨⟨(R u88 Z393 88),(R (R (R Z4134 u23 23) u78 78) u87 87),(R u88 Z393 88),(R u88 Z393 88)⟩,⟨(R Z1407 u92 92),(R Z5067 u78 78),(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨(R u43 Z2216 43),(R Z5715 u96 96),(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨(R u124 (R u107 Z3035 107) 124),(R Z6994 u92 92),(R u124 (R u107 Z3035 107) 124),(R u124 (R u107 Z3035 107) 124)⟩⟩,⟨⟨(R u109 Z660 109),(R (R (R Z4407 u23 23) u87 87) u120 120),(R u109 Z660 109),(R u109 Z660 109)⟩,⟨Z1610,(R Z5173 u78 78),Z1610,Z1610⟩,⟨(R u109 Z2363 109),(R Z6108 u16 16),(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3375,(R (R Z7323 u16 16) u30 30),Z3375,Z3375⟩⟩⟩,⟨⟨⟨Z141,Z3660,Z7474,Z141⟩,⟨Z997,(R (R Z4814 u23 23) u87 87),Z997,Z997⟩,⟨(R u109 Z1918 109),(R (R Z5418 u23 23) u87 87),(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R Z2653 u60 60),(R Z6585 u30 30),(R Z2653 u60 60),(R Z2653 u60 60)⟩⟩,⟨⟨Z283,Z3849,(R Z7754 u92 92),Z283⟩,⟨Z1255,(R (R Z4968 u23 23) u87 87),Z1255,Z1255⟩,⟨Z2055,(R (R Z5570 u23 23) u87 87),Z2055,Z2055⟩,⟨Z2843,(R Z6848 u30 30),Z2843,Z2843⟩⟩,⟨⟨(R u74 Z495 74),Z4192,(R u74 Z495 74),(R u74 Z495 74)⟩,⟨(R Z1437 u60 60),(R (R (R Z5103 u23 23) u78 78) u87 87),(R Z1437 u60 60),(R Z1437 u60 60)⟩,⟨(R (R u107 Z2241 107) u108 108),(R (R Z5764 u96 96) u120 120),(R (R u107 Z2241 107) u108 108),(R (R u107 Z2241 107) u108 108)⟩,⟨(R u109 Z3139 109),(R Z7053 u16 16),(R u109 Z3139 109),(R u109 Z3139 109)⟩⟩,⟨⟨Z751,Z4494,Z751,Z751⟩,⟨(R u113 (R u65 Z1714 65) 113),(R (R Z5224 u23 23) u87 87),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u49 Z2492 49),(R (R Z6260 u16 16) u30 30),(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3437,(R (R Z7358 u16 16) u92 92),Z3437,Z3437⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3498,(R Z7385 u16 16),(R u65 Z22 65)⟩,⟨(R u49 (R u1 Z840 1) 49),(R (R Z4573 u96 96) u120 120),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1784,(R Z5258 u96 96),Z1784,Z1784⟩,⟨(R u49 Z2523 49),Z6332,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z178,Z3715,Z7552,Z178⟩,⟨(R Z1064 u23 23),(R (R Z4864 u96 96) u120 120),(R Z1064 u23 23),(R Z1064 u23 23)⟩,⟨Z1973,Z5447,Z1973,Z1973⟩,⟨(R u113 Z2714 113),(R Z6715 u16 16),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z341,Z3976,Z7806,Z341⟩,⟨Z1307,Z5005,Z1307,Z1307⟩,⟨Z2080,Z5641,Z2080,Z2080⟩,⟨Z2965,(R Z6918 u16 16),Z2965,Z2965⟩⟩,⟨⟨(R u107 Z547 107),Z4284,(R u107 Z547 107),(R u107 Z547 107)⟩,⟨Z1509,(R Z5131 u78 78),Z1509,Z1509⟩,⟨(R u109 Z2317 109),(R Z5828 u120 120),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R u128 Z3199 128),(R Z7141 u30 30),(R u128 Z3199 128),(R u128 Z3199 128)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3572,Z7417,(R u1 Z41 1)⟩,⟨Z921,Z4704,Z921,Z921⟩,⟨Z1850,Z5283,Z1850,Z1850⟩,⟨(R u113 Z2555 113),Z6434,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z194,Z3763,(R Z7602 u30 30),Z194⟩,⟨Z1114,(R Z4908 u78 78),Z1114,Z1114⟩,⟨Z1992,(R (R Z5526 u23 23) u87 87),Z1992,Z1992⟩,⟨Z2757,(R Z6774 u16 16),Z2757,Z2757⟩⟩,⟨⟨Z380,(R (R Z4067 u23 23) u87 87),Z380,Z380⟩,⟨Z1362,Z5045,Z1362,Z1362⟩,⟨(R u109 (R u107 Z2141 107) 109),Z5678,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨(R u124 Z2988 124),(R Z6949 u92 92),(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩,⟨⟨(R u74 Z593 74),(R (R (R Z4383 u23 23) u87 87) u96 96),(R u74 Z593 74),(R u74 Z593 74)⟩,⟨(R (R Z1571 u78 78) u96 96),(R (R Z5155 u78 78) u96 96),(R (R Z1571 u78 78) u96 96),(R (R Z1571 u78 78) u96 96)⟩,⟨(R u45 Z2333 45),(R Z6038 u16 16),(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3324,(R Z7304 u16 16),Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3632,(R Z7453 u30 30),(R u1 Z92 1)⟩,⟨Z970,(R Z4763 u78 78),Z970,Z970⟩,⟨Z1879,Z5350,Z1879,Z1879⟩,⟨(R u113 Z2613 113),(R Z6548 u92 92),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z247,Z3817,Z7730,Z247⟩,⟨Z1139,Z4946,Z1139,Z1139⟩,⟨Z2041,(R (R (R Z5546 u23 23) u87 87) u96 96),Z2041,Z2041⟩,⟨(R u63 Z2792 63),(R Z6808 u92 92),(R u63 Z2792 63),(R u63 Z2792 63)⟩⟩,⟨⟨Z397,(R Z4142 u78 78),Z397,Z397⟩,⟨(R Z1411 u92 92),(R (R (R Z5074 u23 23) u78 78) u87 87),(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨(R u43 Z2223 43),Z5730,(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨(R u124 Z3080 124),(R Z7001 u30 30),(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩,⟨⟨(R (R (R Z692 u10 10) u16 16) u30 30),Z4422,(R (R (R Z692 u10 10) u16 16) u30 30),(R (R (R Z692 u10 10) u16 16) u30 30)⟩,⟨(R (R (R Z1622 u87 87) u96 96) u127 127),(R Z5181 u78 78),(R (R (R Z1622 u87 87) u96 96) u127 127),(R (R (R Z1622 u87 87) u96 96) u127 127)⟩,⟨Z2435,(R Z6134 u30 30),Z2435,Z2435⟩,⟨Z3384,(R Z7327 u16 16),Z3384,Z3384⟩⟩⟩,⟨⟨⟨Z158,Z3672,Z7480,Z158⟩,⟨Z1004,(R (R Z4818 u23 23) u87 87),Z1004,Z1004⟩,⟨(R u109 Z1931 109),(R (R Z5422 u23 23) u87 87),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨Z2664,(R Z6592 u30 30),Z2664,Z2664⟩⟩,⟨⟨Z292,Z3868,(R Z7770 u30 30),Z292⟩,⟨Z1278,(R (R Z4972 u23 23) u87 87),Z1278,Z1278⟩,⟨Z2059,(R (R (R Z5577 u23 23) u87 87) u120 120),Z2059,Z2059⟩,⟨(R (R Z2862 u24 24) u64 64),(R Z6852 u30 30),(R (R Z2862 u24 24) u64 64),(R (R Z2862 u24 24) u64 64)⟩⟩,⟨⟨(R u74 Z505 74),Z4206,(R u74 Z505 74),(R u74 Z505 74)⟩,⟨(R Z1490 u30 30),(R (R (R Z5107 u23 23) u78 78) u87 87),(R Z1490 u30 30),(R Z1490 u30 30)⟩,⟨(R u43 Z2247 43),(R (R Z5770 u96 96) u120 120),(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨(R Z3153 u127 127),(R (R Z7059 u16 16) u30 30),(R Z3153 u127 127),(R Z3153 u127 127)⟩⟩,⟨⟨Z758,(R Z4514 u96 96),Z758,Z758⟩,⟨Z1742,(R (R Z5228 u23 23) u87 87),Z1742,Z1742⟩,⟨(R u113 Z2506 113),(R Z6272 u16 16),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3454,(R (R Z7364 u16 16) u30 30),Z3454,Z3454⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3506,(R Z7392 u16 16),(R u65 Z26 65)⟩,⟨(R u113 (R u65 Z866 65) 113),(R Z4582 u96 96),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u43 Z1801 43),(R Z5264 u120 120),(R u43 Z1801 43),(R u43 Z1801 43)⟩,⟨(R u49 Z2527 49),Z6350,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z182,Z3722,Z7584,Z182⟩,⟨Z1076,Z4874,Z1076,Z1076⟩,⟨Z1980,(R (R Z5509 u23 23) u87 87),Z1980,Z1980⟩,⟨(R u113 Z2725 113),Z6724,(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨(R Z349 u87 87),(R (R Z3995 u23 23) u87 87),(R Z349 u87 87),(R Z349 u87 87)⟩,⟨Z1322,Z5010,Z1322,Z1322⟩,⟨Z2088,Z5655,Z2088,Z2088⟩,⟨Z2971,(R Z6925 u16 16),Z2971,Z2971⟩⟩,⟨⟨(R u107 Z556 107),(R (R Z4369 u23 23) u87 87),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1515,(R (R Z5138 u78 78) u96 96),Z1515,Z1515⟩,⟨(R u109 Z2321 109),Z5855,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3209,Z7159,Z3209,Z3209⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z63 65) 74),Z3589,Z7437,(R u74 (R u65 Z63 65) 74)⟩,⟨Z926,Z4738,Z926,Z926⟩,⟨Z1859,(R Z5299 u120 120),Z1859,Z1859⟩,⟨Z2574,Z6444,Z2574,Z2574⟩⟩,⟨⟨(R u1 Z207 1),Z3769,Z7619,(R u1 Z207 1)⟩,⟨(R u88 Z1123 88),(R Z4913 u78 78),(R u88 Z1123 88),(R u88 Z1123 88)⟩,⟨Z1996,(R (R (R Z5532 u23 23) u87 87) u96 96),Z1996,Z1996⟩,⟨Z2770,Z6782,Z2770,Z2770⟩⟩,⟨⟨Z384,Z4088,Z384,Z384⟩,⟨Z1383,(R Z5057 u78 78),Z1383,Z1383⟩,⟨(R Z2178 u10 10),Z5693,(R Z2178 u10 10),(R Z2178 u10 10)⟩,⟨Z2992,(R Z6961 u92 92),Z2992,Z2992⟩⟩,⟨⟨Z618,(R (R Z4396 u23 23) u87 87),Z618,Z618⟩,⟨(R u63 Z1576 63),(R (R Z5161 u78 78) u120 120),(R u63 Z1576 63),(R u63 Z1576 63)⟩,⟨(R u45 Z2337 45),(R Z6066 u30 30),(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3339,(R (R Z7310 u16 16) u92 92),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3639,(R Z7457 u30 30),(R u65 Z117 65)⟩,⟨(R Z984 u87 87),(R Z4774 u96 96),(R Z984 u87 87),(R Z984 u87 87)⟩,⟨(R Z1887 u108 108),Z5367,(R Z1887 u108 108),(R Z1887 u108 108)⟩,⟨Z2628,(R Z6564 u92 92),Z2628,Z2628⟩⟩,⟨⟨Z262,Z3827,(R (R Z7737 u30 30) u92 92),Z262⟩,⟨(R u88 Z1239 88),Z4957,(R u88 Z1239 88),(R u88 Z1239 88)⟩,⟨Z2047,(R (R Z5557 u23 23) u87 87),Z2047,Z2047⟩,⟨(R Z2810 u23 23),Z6833,(R Z2810 u23 23),(R Z2810 u23 23)⟩⟩,⟨⟨Z406,(R Z4156 u78 78),Z406,Z406⟩,⟨Z1416,(R (R Z5078 u78 78) u96 96),Z1416,Z1416⟩,⟨(R u107 Z2233 107),(R Z5753 u96 96),(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z3105,(R Z7005 u30 30),Z3105,Z3105⟩⟩,⟨⟨(R (R Z696 u10 10) u30 30),Z4462,(R (R Z696 u10 10) u30 30),(R (R Z696 u10 10) u30 30)⟩,⟨(R (R (R Z1648 u16 16) u30 30) u64 64),Z5197,(R (R (R Z1648 u16 16) u30 30) u64 64),(R (R (R Z1648 u16 16) u30 30) u64 64)⟩,⟨(R (R (R Z2459 u16 16) u47 47) u64 64),Z6156,(R (R (R Z2459 u16 16) u47 47) u64 64),(R (R (R Z2459 u16 16) u47 47) u64 64)⟩,⟨Z3392,(R (R Z7343 u16 16) u92 92),Z3392,Z3392⟩⟩⟩,⟨⟨⟨Z162,Z3680,(R (R Z7522 u30 30) u92 92),Z162⟩,⟨Z1018,(R (R Z4824 u23 23) u87 87),Z1018,Z1018⟩,⟨Z1950,(R (R (R Z5427 u23 23) u87 87) u120 120),Z1950,Z1950⟩,⟨(R u124 Z2674 124),Z6616,(R u124 Z2674 124),(R u124 Z2674 124)⟩⟩,⟨⟨(R Z297 u78 78),Z3876,(R Z7778 u30 30),(R Z297 u78 78)⟩,⟨Z1286,(R (R Z4977 u23 23) u87 87),Z1286,Z1286⟩,⟨Z2063,Z5589,Z2063,Z2063⟩,⟨(R u49 Z2902 49),Z6858,(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R (R u74 Z510 74) u78 78),(R Z4216 u96 96),(R (R u74 Z510 74) u78 78),(R (R u74 Z510 74) u78 78)⟩,⟨Z1495,(R (R (R (R Z5111 u23 23) u78 78) u87 87) u120 120),Z1495,Z1495⟩,⟨(R u45 Z2300 45),(R (R Z5779 u96 96) u120 120),(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R (R Z3181 u30 30) u64 64),(R Z7064 u16 16),(R (R Z3181 u30 30) u64 64),(R (R Z3181 u30 30) u64 64)⟩⟩,⟨⟨Z774,Z4548,Z774,Z774⟩,⟨Z1756,(R (R Z5233 u23 23) u87 87),Z1756,Z1756⟩,⟨(R u113 Z2510 113),(R Z6288 u16 16),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3460,(R (R Z7368 u16 16) u30 30),Z3460,Z3460⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3467,(R Z7377 u16 16),(R u1 Z8 1)⟩,⟨Z812,(R Z4560 u96 96),Z812,Z812⟩,⟨Z1774,(R Z5248 u96 96),Z1774,Z1774⟩,⟨(R u113 Z2515 113),(R Z6310 u92 92),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z167,Z3691,(R Z7531 u30 30),Z167⟩,⟨(R u88 Z1027 88),Z4844,(R u88 Z1027 88),(R u88 Z1027 88)⟩,⟨Z1964,Z5434,Z1964,Z1964⟩,⟨(R u49 Z2688 49),Z6648,(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨(R Z321 u23 23),Z3881,(R Z7787 u30 30),(R Z321 u23 23)⟩,⟨Z1296,Z4991,Z1296,Z1296⟩,⟨Z2068,(R Z5604 u120 120),Z2068,Z2068⟩,⟨Z2942,Z6871,Z2942,Z2942⟩⟩,⟨⟨(R u43 Z521 43),(R Z4240 u120 120),(R u43 Z521 43),(R u43 Z521 43)⟩,⟨Z1500,(R Z5119 u78 78),Z1500,Z1500⟩,⟨(R u45 Z2310 45),Z5796,(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨(R u128 Z3186 128),Z7089,(R u128 Z3186 128),(R u128 Z3186 128)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3524,Z7405,(R u65 Z31 65)⟩,⟨Z895,Z4644,Z895,Z895⟩,⟨(R u107 Z1827 107),(R Z5271 u96 96),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u49 Z2532 49),(R Z6414 u30 30),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z187,Z3741,(R Z7593 u92 92),Z187⟩,⟨(R Z1091 u87 87),Z4884,(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨Z1985,(R (R (R Z5517 u23 23) u87 87) u120 120),Z1985,Z1985⟩,⟨Z2745,(R Z6764 u16 16),Z2745,Z2745⟩⟩,⟨⟨Z354,(R Z4012 u96 96),Z354,Z354⟩,⟨(R u74 Z1350 74),Z5023,(R u74 Z1350 74),(R u74 Z1350 74)⟩,⟨(R Z2099 u120 120),(R Z5664 u96 96),(R Z2099 u120 120),(R Z2099 u120 120)⟩,⟨Z2978,Z6935,Z2978,Z2978⟩⟩,⟨⟨Z585,(R (R Z4376 u23 23) u87 87),Z585,Z585⟩,⟨Z1552,(R Z5146 u78 78),Z1552,Z1552⟩,⟨(R u109 Z2326 109),(R Z5994 u30 30),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R (R u63 (R Z3236 u47 47) 63) u64 64),(R (R Z7297 u16 16) u92 92),(R (R u63 (R Z3236 u47 47) 63) u64 64),(R (R u63 (R Z3236 u47 47) 63) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3614,Z7442,(R u65 Z68 65)⟩,⟨Z933,(R Z4753 u78 78),Z933,Z933⟩,⟨Z1866,(R (R Z5329 u23 23) u87 87),Z1866,Z1866⟩,⟨(R u49 Z2588 49),Z6526,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R u65 Z227 65),Z3795,(R Z7701 u30 30),(R u65 Z227 65)⟩,⟨(R u88 Z1132 88),Z4925,(R u88 Z1132 88),(R u88 Z1132 88)⟩,⟨(R Z2021 u47 47),(R (R Z5537 u23 23) u87 87),(R Z2021 u47 47),(R Z2021 u47 47)⟩,⟨(R Z2781 u120 120),Z6788,(R Z2781 u120 120),(R Z2781 u120 120)⟩⟩,⟨⟨Z390,Z4116,Z390,Z390⟩,⟨Z1400,(R Z5064 u78 78),Z1400,Z1400⟩,⟨(R u43 Z2212 43),(R Z5711 u96 96),(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨(R u63 (R u43 Z3018 43) 63),Z6988,(R u63 (R u43 Z3018 43) 63),(R u63 (R u43 Z3018 43) 63)⟩⟩,⟨⟨(R u45 Z634 45),(R (R Z4404 u23 23) u87 87),(R u45 Z634 45),(R u45 Z634 45)⟩,⟨(R u63 Z1585 63),(R (R Z5168 u78 78) u120 120),(R u63 Z1585 63),(R u63 Z1585 63)⟩,⟨(R u109 Z2358 109),Z6078,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3359,(R Z7318 u16 16),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3653,Z7465,(R u65 Z128 65)⟩,⟨Z991,(R (R Z4799 u23 23) u87 87),Z991,Z991⟩,⟨(R u45 Z1898 45),(R (R Z5378 u96 96) u120 120),(R u45 Z1898 45),(R u45 Z1898 45)⟩,⟨(R Z2650 u60 60),(R Z6580 u30 30),(R Z2650 u60 60),(R Z2650 u60 60)⟩⟩,⟨⟨Z272,Z3842,(R Z7746 u92 92),Z272⟩,⟨(R (R (R u88 (R Z1252 u87 87) 88) u96 96) u120 120),(R Z4962 u120 120),(R (R (R u88 (R Z1252 u87 87) 88) u96 96) u120 120),(R (R (R u88 (R Z1252 u87 87) 88) u96 96) u120 120)⟩,⟨Z2052,(R (R Z5564 u23 23) u87 87),Z2052,Z2052⟩,⟨(R (R (R Z2838 u87 87) u120 120) u127 127),(R Z6843 u92 92),(R (R (R Z2838 u87 87) u120 120) u127 127),(R (R (R Z2838 u87 87) u120 120) u127 127)⟩⟩,⟨⟨(R u65 Z449 65),(R Z4172 u78 78),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1425,(R Z5094 u78 78),Z1425,Z1425⟩,⟨(R u107 Z2238 107),(R Z5759 u96 96),(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R u63 (R u45 Z3119 45) 63),Z7022,(R u63 (R u45 Z3119 45) 63),(R u63 (R u45 Z3119 45) 63)⟩⟩,⟨⟨(R (R Z748 u16 16) u47 47),Z4480,(R (R Z748 u16 16) u47 47),(R (R Z748 u16 16) u47 47)⟩,⟨(R u49 (R u1 Z1688 1) 49),Z5211,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R Z2483 u108 108),(R Z6252 u16 16),(R Z2483 u108 108),(R Z2483 u108 108)⟩,⟨Z3432,(R (R (R Z7353 u16 16) u30 30) u92 92),Z3432,Z3432⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3493,(R Z7381 u16 16),(R u65 Z19 65)⟩,⟨(R (R Z826 u78 78) u96 96),(R Z4566 u96 96),(R (R Z826 u78 78) u96 96),(R (R Z826 u78 78) u96 96)⟩,⟨Z1780,Z5252,Z1780,Z1780⟩,⟨(R u113 Z2519 113),Z6320,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z175,Z3710,(R Z7535 u30 30),Z175⟩,⟨(R Z1039 u92 92),(R Z4860 u96 96),(R Z1039 u92 92),(R Z1039 u92 92)⟩,⟨Z1968,(R Z5439 u120 120),Z1968,Z1968⟩,⟨(R u113 Z2708 113),Z6662,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z331,Z3885,Z7797,Z331⟩,⟨Z1304,Z5000,Z1304,Z1304⟩,⟨Z2076,(R Z5615 u96 96),Z2076,Z2076⟩,⟨Z2956,Z6893,Z2956,Z2956⟩⟩,⟨⟨(R u43 Z531 43),Z4262,(R u43 Z531 43),(R u43 Z531 43)⟩,⟨Z1505,(R (R Z5128 u78 78) u96 96),Z1505,Z1505⟩,⟨(R u109 Z2314 109),(R Z5807 u120 120),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R u128 Z3196 128),(R Z7138 u30 30),(R u128 Z3196 128),(R u128 Z3196 128)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3555,(R Z7413 u92 92),(R u1 Z36 1)⟩,⟨Z907,Z4686,Z907,Z907⟩,⟨Z1837,Z5278,Z1837,Z1837⟩,⟨(R u113 Z2552 113),Z6422,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z191,Z3760,(R Z7599 u30 30),Z191⟩,⟨Z1101,(R Z4899 u120 120),Z1101,Z1101⟩,⟨Z1989,(R (R Z5523 u23 23) u87 87),Z1989,Z1989⟩,⟨Z2754,(R (R Z6770 u16 16) u30 30),Z2754,Z2754⟩⟩,⟨⟨(R (R Z377 u16 16) u24 24),Z4056,(R (R Z377 u16 16) u24 24),(R (R Z377 u16 16) u24 24)⟩,⟨(R Z1355 u92 92),Z5040,(R Z1355 u92 92),(R Z1355 u92 92)⟩,⟨(R u109 (R u107 Z2129 107) 109),(R Z5670 u96 96),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨(R u124 Z2985 124),Z6939,(R u124 Z2985 124),(R u124 Z2985 124)⟩⟩,⟨⟨(R Z590 u16 16),(R (R Z4380 u23 23) u87 87),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R (R Z1568 u78 78) u96 96),(R (R Z5151 u78 78) u96 96),(R (R Z1568 u78 78) u96 96),(R (R Z1568 u78 78) u96 96)⟩,⟨(R u45 Z2330 45),Z6008,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3317,(R Z7301 u16 16),Z3317,Z3317⟩⟩⟩,⟨⟨⟨Z88,Z3618,(R Z7448 u92 92),Z88⟩,⟨(R Z958 u23 23),(R Z4757 u78 78),(R Z958 u23 23),(R Z958 u23 23)⟩,⟨Z1873,Z5344,Z1873,Z1873⟩,⟨(R u113 Z2604 113),(R Z6537 u92 92),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R u65 Z237 65),Z3811,Z7716,(R u65 Z237 65)⟩,⟨(R u88 Z1136 88),(R Z4933 u120 120),(R u88 Z1136 88),(R u88 Z1136 88)⟩,⟨Z2032,(R (R (R Z5543 u23 23) u87 87) u96 96),Z2032,Z2032⟩,⟨(R Z2786 u120 120),Z6800,(R Z2786 u120 120),(R Z2786 u120 120)⟩⟩,⟨⟨Z394,(R (R (R Z4135 u23 23) u78 78) u87 87),Z394,Z394⟩,⟨(R Z1408 u92 92),(R Z5068 u78 78),(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨(R u43 Z2217 43),Z5719,(R u43 Z2217 43),(R u43 Z2217 43)⟩,⟨(R u107 Z3041 107),(R Z6996 u92 92),(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨(R u109 Z663 109),(R (R (R Z4408 u23 23) u87 87) u120 120),(R u109 Z663 109),(R u109 Z663 109)⟩,⟨(R (R Z1619 u87 87) u96 96),(R (R Z5174 u78 78) u120 120),(R (R Z1619 u87 87) u96 96),(R (R Z1619 u87 87) u96 96)⟩,⟨(R u109 (R u107 Z2409 107) 109),Z6112,(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,⟨Z3378,(R Z7324 u16 16),Z3378,Z3378⟩⟩⟩,⟨⟨⟨Z146,Z3665,Z7475,Z146⟩,⟨Z998,(R (R Z4815 u23 23) u87 87),Z998,Z998⟩,⟨(R u109 Z1924 109),(R (R Z5419 u23 23) u87 87),(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨(R Z2654 u60 60),(R Z6586 u30 30),(R Z2654 u60 60),(R Z2654 u60 60)⟩⟩,⟨⟨Z285,Z3854,(R Z7755 u92 92),Z285⟩,⟨Z1267,(R (R (R Z4969 u23 23) u87 87) u96 96),Z1267,Z1267⟩,⟨Z2056,(R (R Z5572 u23 23) u87 87),Z2056,Z2056⟩,⟨Z2846,(R Z6849 u30 30),Z2846,Z2846⟩⟩,⟨⟨(R u74 Z499 74),(R (R Z4198 u23 23) u87 87),(R u74 Z499 74),(R u74 Z499 74)⟩,⟨Z1466,(R (R (R Z5104 u23 23) u78 78) u87 87),Z1466,Z1466⟩,⟨(R u43 Z2243 43),(R Z5766 u96 96),(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨(R u109 Z3141 109),(R Z7054 u16 16),(R u109 Z3141 109),(R u109 Z3141 109)⟩⟩,⟨⟨Z752,Z4496,Z752,Z752⟩,⟨(R u113 (R u65 Z1720 65) 113),(R (R (R Z5225 u23 23) u87 87) u96 96),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u49 Z2495 49),(R Z6264 u16 16),(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3439,(R (R Z7360 u16 16) u92 92),Z3439,Z3439⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3500,(R Z7388 u16 16),(R u65 Z23 65)⟩,⟨(R u49 (R u1 Z846 1) 49),(R (R Z4574 u96 96) u120 120),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u43 Z1789 43),Z5259,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u49 Z2524 49),Z6336,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z179,Z3716,Z7554,Z179⟩,⟨(R Z1065 u23 23),(R Z4866 u96 96),(R Z1065 u23 23),(R Z1065 u23 23)⟩,⟨Z1975,Z5448,Z1975,Z1975⟩,⟨(R u113 Z2718 113),(R Z6721 u92 92),(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨Z344,(R Z3980 u78 78),Z7819,Z344⟩,⟨Z1309,Z5006,Z1309,Z1309⟩,⟨Z2082,(R Z5648 u120 120),Z2082,Z2082⟩,⟨Z2966,(R Z6919 u16 16),Z2966,Z2966⟩⟩,⟨⟨(R u107 Z548 107),Z4290,(R u107 Z548 107),(R u107 Z548 107)⟩,⟨Z1510,(R Z5132 u78 78),Z1510,Z1510⟩,⟨(R u109 Z2318 109),(R Z5839 u120 120),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨(R u128 Z3200 128),Z7146,(R u128 Z3200 128),(R u128 Z3200 128)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3575,Z7421,(R u1 Z42 1)⟩,⟨Z922,(R Z4716 u120 120),Z922,Z922⟩,⟨Z1853,Z5290,Z1853,Z1853⟩,⟨(R u113 Z2556 113),Z6436,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R u1 Z195 1),Z3764,Z7606,(R u1 Z195 1)⟩,⟨(R (R Z1117 u24 24) u30 30),(R Z4909 u78 78),(R (R Z1117 u24 24) u30 30),(R (R Z1117 u24 24) u30 30)⟩,⟨Z1993,(R (R Z5527 u23 23) u87 87),Z1993,Z1993⟩,⟨Z2759,(R Z6775 u16 16),Z2759,Z2759⟩⟩,⟨⟨Z381,(R (R Z4068 u23 23) u87 87),Z381,Z381⟩,⟨Z1365,(R Z5047 u120 120),Z1365,Z1365⟩,⟨Z2155,Z5682,Z2155,Z2155⟩,⟨Z2989,(R Z6950 u30 30),Z2989,Z2989⟩⟩,⟨⟨Z596,(R (R (R Z4384 u23 23) u87 87) u96 96),Z596,Z596⟩,⟨Z1572,(R Z5157 u78 78),Z1572,Z1572⟩,⟨(R u45 Z2334 45),Z6044,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3325,(R Z7305 u16 16),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3633,(R Z7454 u30 30),(R u1 Z100 1)⟩,⟨Z971,(R (R Z4764 u78 78) u120 120),Z971,Z971⟩,⟨Z1882,Z5352,Z1882,Z1882⟩,⟨(R u113 Z2614 113),(R Z6552 u92 92),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z249,Z3823,(R (R Z7733 u30 30) u92 92),Z249⟩,⟨Z1140,(R (R Z4952 u23 23) u87 87),Z1140,Z1140⟩,⟨Z2043,(R (R (R (R Z5547 u23 23) u87 87) u96 96) u120 120),Z2043,Z2043⟩,⟨(R u63 Z2795 63),(R Z6809 u30 30),(R u63 Z2795 63),(R u63 Z2795 63)⟩⟩,⟨⟨(R u88 Z398 88),(R Z4144 u78 78),(R u88 Z398 88),(R u88 Z398 88)⟩,⟨Z1412,(R Z5075 u78 78),Z1412,Z1412⟩,⟨(R u43 Z2224 43),Z5736,(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨(R u128 (R u124 Z3083 124) 128),(R Z7002 u30 30),(R u128 (R u124 Z3083 124) 128),(R u128 (R u124 Z3083 124) 128)⟩⟩,⟨⟨(R (R Z693 u10 10) u16 16),Z4426,(R (R Z693 u10 10) u16 16),(R (R Z693 u10 10) u16 16)⟩,⟨(R (R (R Z1623 u87 87) u96 96) u127 127),(R (R Z5188 u78 78) u120 120),(R (R (R Z1623 u87 87) u96 96) u127 127),(R (R (R Z1623 u87 87) u96 96) u127 127)⟩,⟨(R (R Z2456 u47 47) u64 64),(R Z6136 u30 30),(R (R Z2456 u47 47) u64 64),(R (R Z2456 u47 47) u64 64)⟩,⟨Z3385,(R Z7328 u16 16),Z3385,Z3385⟩⟩⟩,⟨⟨⟨Z159,Z3674,Z7484,Z159⟩,⟨Z1005,(R (R Z4820 u23 23) u87 87),Z1005,Z1005⟩,⟨(R u109 Z1936 109),(R (R Z5423 u23 23) u87 87),(R u109 Z1936 109),(R u109 Z1936 109)⟩,⟨(R u124 Z2668 124),(R Z6594 u30 30),(R u124 Z2668 124),(R u124 Z2668 124)⟩⟩,⟨⟨(R Z294 u78 78),Z3873,(R Z7772 u30 30),(R Z294 u78 78)⟩,⟨Z1279,(R (R Z4973 u23 23) u87 87),Z1279,Z1279⟩,⟨Z2060,(R (R Z5579 u23 23) u87 87),Z2060,Z2060⟩,⟨(R (R Z2864 u24 24) u64 64),(R Z6853 u30 30),(R (R Z2864 u24 24) u64 64),(R (R Z2864 u24 24) u64 64)⟩⟩,⟨⟨(R (R u74 Z506 74) u78 78),Z4208,(R (R u74 Z506 74) u78 78),(R (R u74 Z506 74) u78 78)⟩,⟨Z1492,(R (R (R Z5108 u23 23) u78 78) u87 87),Z1492,Z1492⟩,⟨(R u43 Z2249 43),(R Z5772 u96 96),(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨Z3158,(R Z7060 u16 16),Z3158,Z3158⟩⟩,⟨⟨Z764,(R Z4515 u96 96),Z764,Z764⟩,⟨Z1753,(R (R Z5229 u23 23) u87 87),Z1753,Z1753⟩,⟨(R u113 Z2507 113),(R Z6278 u16 16),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3455,(R (R Z7365 u16 16) u30 30),Z3455,Z3455⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3517,(R Z7393 u16 16),(R u65 Z27 65)⟩,⟨(R u113 (R u65 Z872 65) 113),(R Z4584 u96 96),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1807,Z5266,Z1807,Z1807⟩,⟨(R u49 Z2528 49),(R Z6366 u30 30),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z183,Z3733,Z7586,Z183⟩,⟨Z1077,Z4876,Z1077,Z1077⟩,⟨Z1981,(R (R Z5510 u23 23) u87 87),Z1981,Z1981⟩,⟨(R u113 Z2726 113),Z6725,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R Z350 u87 87),(R (R Z3996 u23 23) u87 87),(R Z350 u87 87),(R Z350 u87 87)⟩,⟨(R u74 Z1339 74),(R Z5013 u96 96),(R u74 Z1339 74),(R u74 Z1339 74)⟩,⟨Z2090,Z5656,Z2090,Z2090⟩,⟨(R Z2972 u60 60),(R Z6927 u16 16),(R Z2972 u60 60),(R Z2972 u60 60)⟩⟩,⟨⟨(R u107 Z557 107),(R (R Z4371 u23 23) u87 87),(R u107 Z557 107),(R u107 Z557 107)⟩,⟨Z1516,(R Z5139 u78 78),Z1516,Z1516⟩,⟨(R u109 Z2322 109),(R Z5966 u16 16),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R u63 Z3229 63),Z7160,(R u63 Z3229 63),(R u63 Z3229 63)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3591,Z7438,(R u65 Z64 65)⟩,⟨Z927,Z4740,Z927,Z927⟩,⟨Z1861,(R Z5308 u120 120),Z1861,Z1861⟩,⟨Z2575,(R Z6494 u92 92),Z2575,Z2575⟩⟩,⟨⟨(R u1 Z213 1),Z3773,Z7620,(R u1 Z213 1)⟩,⟨(R u88 Z1124 88),(R Z4914 u78 78),(R u88 Z1124 88),(R u88 Z1124 88)⟩,⟨Z2006,(R (R Z5533 u23 23) u87 87),Z2006,Z2006⟩,⟨Z2777,(R Z6783 u92 92),Z2777,Z2777⟩⟩,⟨⟨(R u88 Z385 88),Z4092,(R u88 Z385 88),(R u88 Z385 88)⟩,⟨Z1385,(R (R (R Z5059 u23 23) u78 78) u87 87),Z1385,Z1385⟩,⟨(R u74 Z2199 74),Z5696,(R u74 Z2199 74),(R u74 Z2199 74)⟩,⟨Z2997,(R Z6962 u30 30),Z2997,Z2997⟩⟩,⟨⟨(R u45 Z622 45),(R (R Z4400 u23 23) u87 87),(R u45 Z622 45),(R u45 Z622 45)⟩,⟨Z1578,(R Z5163 u78 78),Z1578,Z1578⟩,⟨(R u45 Z2338 45),(R Z6068 u30 30),(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3351,(R (R Z7311 u16 16) u30 30),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3641,(R Z7458 u30 30),(R u65 Z118 65)⟩,⟨(R Z985 u87 87),Z4782,(R Z985 u87 87),(R Z985 u87 87)⟩,⟨(R Z1888 u108 108),(R Z5369 u120 120),(R Z1888 u108 108),(R Z1888 u108 108)⟩,⟨Z2634,(R Z6572 u30 30),Z2634,Z2634⟩⟩,⟨⟨Z263,Z3829,(R (R Z7738 u30 30) u92 92),Z263⟩,⟨(R (R u88 (R Z1248 u87 87) 88) u96 96),Z4958,(R (R u88 (R Z1248 u87 87) 88) u96 96),(R (R u88 (R Z1248 u87 87) 88) u96 96)⟩,⟨Z2048,(R (R Z5559 u23 23) u87 87),Z2048,Z2048⟩,⟨(R (R Z2834 u120 120) u127 127),Z6837,(R (R Z2834 u120 120) u127 127),(R (R Z2834 u120 120) u127 127)⟩⟩,⟨⟨(R u74 (R u65 Z434 65) 74),(R Z4158 u78 78),(R u74 (R u65 Z434 65) 74),(R u74 (R u65 Z434 65) 74)⟩,⟨Z1418,(R Z5080 u78 78),Z1418,Z1418⟩,⟨(R u107 Z2234 107),(R Z5754 u96 96),(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R u63 (R u45 Z3108 45) 63),(R Z7006 u30 30),(R u63 (R u45 Z3108 45) 63),(R u63 (R u45 Z3108 45) 63)⟩⟩,⟨⟨(R (R (R Z697 u10 10) u16 16) u30 30),Z4470,(R (R (R Z697 u10 10) u16 16) u30 30),(R (R (R Z697 u10 10) u16 16) u30 30)⟩,⟨(R (R (R (R Z1649 u16 16) u24 24) u30 30) u64 64),(R Z5198 u96 96),(R (R (R (R Z1649 u16 16) u24 24) u30 30) u64 64),(R (R (R (R Z1649 u16 16) u24 24) u30 30) u64 64)⟩,⟨(R (R (R Z2460 u16 16) u47 47) u64 64),(R Z6234 u16 16),(R (R (R Z2460 u16 16) u47 47) u64 64),(R (R (R Z2460 u16 16) u47 47) u64 64)⟩,⟨Z3393,(R (R Z7344 u16 16) u30 30),Z3393,Z3393⟩⟩⟩,⟨⟨⟨Z163,Z3682,(R Z7525 u92 92),Z163⟩,⟨Z1019,Z4827,Z1019,Z1019⟩,⟨Z1955,(R (R Z5429 u23 23) u87 87),Z1955,Z1955⟩,⟨(R Z2677 u120 120),Z6620,(R Z2677 u120 120),(R Z2677 u120 120)⟩⟩,⟨⟨(R Z298 u78 78),Z3877,(R Z7782 u30 30),(R Z298 u78 78)⟩,⟨Z1287,Z4980,Z1287,Z1287⟩,⟨Z2064,Z5590,Z2064,Z2064⟩,⟨(R u113 Z2924 113),Z6860,(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨(R (R u74 Z511 74) u78 78),Z4220,(R (R u74 Z511 74) u78 78),(R (R u74 Z511 74) u78 78)⟩,⟨Z1496,(R (R (R Z5113 u23 23) u78 78) u87 87),Z1496,Z1496⟩,⟨(R u45 Z2301 45),(R (R Z5784 u96 96) u120 120),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R (R Z3182 u30 30) u64 64),(R Z7065 u16 16),(R (R Z3182 u30 30) u64 64),(R (R Z3182 u30 30) u64 64)⟩⟩,⟨⟨Z775,(R Z4554 u96 96),Z775,Z775⟩,⟨Z1768,Z5235,Z1768,Z1768⟩,⟨(R u113 Z2511 113),Z6298,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3462,(R Z7370 u16 16),Z3462,Z3462⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36388 ok36388)
