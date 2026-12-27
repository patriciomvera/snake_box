import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1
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
private def s38285 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3162407) (lf 1062952877159186468) (lf 57349)) (node (lf 57727112241161) (lf 92369177608216) (lf 57727112241161) (lf 57727112241161)) (node (lf 1695947) (lf 9150666019036560490540) (lf 1695947) (lf 1695947)) (node (lf 136905372803301) (lf 936852085713534984) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 110511187370119) (lf 3342697) (lf 8560090987698906873904) (lf 110511187370119)) (node (lf 1450033) (lf 1008893184392282140) (lf 1450033) (lf 1450033)) (node (lf 1744981) (lf 9298276005921082507318) (lf 1744981) (lf 1744981)) (node (lf 9372026984762366017742) (lf 11945787404) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 1946329093) (lf 139651063988252) (lf 15838576696) (lf 1946329093)) (node (lf 31339772715033) (lf 1144052852273938460) (lf 31339772715033) (lf 31339772715033)) (node (lf 761931) (lf 14161510412) (lf 761931) (lf 761931)) (node (lf 1135043461982863588) (lf 8560081965106489327636) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 10551960965571011592206) (lf 1135007172595253302) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 106115557105825) (lf 113260972589096) (lf 106115557105825) (lf 106115557105825)) (node (lf 1876131) (lf 13959323728) (lf 1876131) (lf 1876131)) (node (lf 139104127525053) (lf 97867272749106) (lf 139104127525053) (lf 139104127525053)))) (node (node (node (lf 1335443) (lf 3359031) (lf 96768163708966) (lf 1335443)) (node (lf 128104447402121) (lf 105563317338136) (lf 128104447402121) (lf 128104447402121)) (node (lf 1695823) (lf 116561118134336) (lf 1695823) (lf 1695823)) (node (lf 7315742763) (lf 81367618715660) (lf 7315742763) (lf 7315742763))) (node (node (lf 11476885643) (lf 3375481) (lf 12617908272) (lf 11476885643)) (node (lf 16174686381) (lf 11543085084) (lf 16174686381) (lf 16174686381)) (node (lf 9003002017000365523092) (lf 9150539929242110165056) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 62129454063665) (lf 846766899428884494) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 3691241495) (lf 1135014319085289502) (lf 130854635290686) (lf 3691241495)) (node (lf 16845889725) (lf 105563719991326) (lf 16845889725) (lf 16845889725)) (node (lf 1728715) (lf 1310803) (lf 1728715) (lf 1728715)) (node (lf 17114783987) (lf 936852086518841364) (lf 17114783987) (lf 17114783987))) (node (node (lf 15100813471) (lf 1144021520621748288) (lf 15100813471) (lf 15100813471)) (node (lf 11953940565910645915652) (lf 7822284270745919422504) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 7852630117) (lf 720657313366704136) (lf 7852630117) (lf 7852630117)) (node (lf 1148555360443547838) (lf 12751994942) (lf 1148555360443547838) (lf 1148555360443547838)))) (node (node (node (lf 13221568645) (lf 3162443) (lf 7231916403891613597738) (lf 13221568645)) (node (lf 1342130965958639626) (lf 8265006119719660945432) (lf 1342130965958639626) (lf 1342130965958639626)) (node (lf 8781650092566125265038) (lf 139651802185806) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 13429788193594314407980) (lf 765702099425329164) (lf 13429788193594314407980) (lf 13429788193594314407980))) (node (node (lf 10671480967) (lf 3383707) (lf 134152230699056) (lf 10671480967)) (node (lf 7852154901) (lf 1116992771199516700) (lf 7852154901) (lf 7852154901)) (node (lf 1777815) (lf 9150666034429723279432) (lf 1777815) (lf 1777815)) (node (lf 1085498367919587536) (lf 801728704534691860) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 10330573028832560988180) (lf 12214362166) (lf 130857722298476) (lf 10330573028832560988180)) (node (lf 1126004372394033306) (lf 7379562407478526738462) (lf 1126004372394033306) (lf 1126004372394033306)) (node (lf 16980386013) (lf 14161330214) (lf 16980386013) (lf 16980386013)) (node (lf 1121531563521933528) (lf 747687708834709540) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 88255274378863047984037892) (lf 1117015865977405536) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 13893165191) (lf 9298167911833444024360) (lf 13893165191) (lf 13893165191)) (node (lf 7449944167) (lf 6125057697579801018376) (lf 7449944167) (lf 7449944167)) (node (lf 3178765) (lf 91270471270436) (lf 3178765) (lf 3178765)))) (node (node (node (lf 13355835527) (lf 3318163) (lf 1062952877561839658) (lf 13355835527)) (node (lf 97318390292645) (lf 8855446045267516456984) (lf 97318390292645) (lf 97318390292645)) (node (lf 15101206729) (lf 7379562420672666271798) (lf 15101206729) (lf 15101206729)) (node (lf 139104127590573) (lf 103365501861900) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 114361021612168) (lf 1335324) (lf 114361826410552) (lf 114361021612168)) (node (lf 135801968418983) (lf 1144024264971190300) (lf 135801968418983) (lf 135801968418983)) (node (lf 8120967257) (lf 9298276029010826690656) (lf 8120967257) (lf 8120967257)) (node (lf 7852679253) (lf 9002749779680795328532) (lf 7852679253) (lf 7852679253))) (node (node (lf 2080612379) (lf 16107724912) (lf 2080612379) (lf 2080612379)) (node (lf 140200686117023) (lf 9150539910550412492830) (lf 140200686117023) (lf 140200686117023)) (node (lf 1585320401457348688) (lf 14966734898) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 17114816747) (lf 11141382182) (lf 17114816747) (lf 17114816747))) (node (node (lf 127005875298439) (lf 954846689523630104) (lf 127005875298439) (lf 127005875298439)) (node (lf 99135754527527676485877768) (lf 7600878308063751618604) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 1908841) (lf 6567833598545164107784) (lf 1908841) (lf 1908841)) (node (lf 3375389) (lf 96768029491236) (lf 3375389) (lf 3375389))))) (node (node (node (node (lf 1106053) (lf 3326247) (lf 104464611000356) (lf 1106053)) (node (lf 31338833158153) (lf 8855193843688383250456) (lf 31338833158153) (lf 31338833158153)) (node (lf 15772246155) (lf 9372080991117006307372) (lf 15772246155) (lf 15772246155)) (node (lf 136905372803241) (lf 104462731952136) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 11342651529) (lf 3309933) (lf 97868346441776) (lf 11342651529)) (node (lf 62126769446953) (lf 1144001175226662940) (lf 62126769446953) (lf 62126769446953)) (node (lf 102762974726248130400632852) (lf 8265042170506912530496) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 1144046262788341966) (lf 114361826410508) (lf 1144046262788341966) (lf 1144046262788341966))) (node (node (lf 83572884127876) (lf 819741997224189982) (lf 936856487249707076) (lf 83572884127876)) (node (lf 4362543129) (lf 7379454321087469649950) (lf 4362543129) (lf 4362543129)) (node (lf 1007691) (lf 1826828) (lf 1007691) (lf 1007691)) (node (lf 1135043461982748884) (lf 96766955749396) (lf 1135043461982748884) (lf 1135043461982748884))) (node (node (lf 86441664369572064459407374) (lf 1144014369366499382) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 869299194305052832) (lf 136350717116456) (lf 869299194305052832) (lf 869299194305052832)) (node (lf 1892515) (lf 15973736558) (lf 1892515) (lf 1892515)) (node (lf 1139548160517701820) (lf 1098976176351641650) (lf 1139548160517701820) (lf 1139548160517701820)))) (node (node (node (lf 872488965) (lf 3408193) (lf 882808892198256678) (lf 872488965)) (node (lf 128104984289417) (lf 123155503644696) (lf 128104984289417) (lf 128104984289417)) (node (lf 100949364644900102929465414) (lf 138551351017536) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 16846266603) (lf 1062930883167813644) (lf 16846266603) (lf 16846266603))) (node (node (lf 1206980094170578948) (lf 3473785) (lf 107763951239216) (lf 1206980094170578948)) (node (lf 16174817457) (lf 12214255644) (lf 16174817457) (lf 16174817457)) (node (lf 974937) (lf 9150593972437638709312) (lf 974937) (lf 974937)) (node (lf 13577312605488242360368) (lf 96766553096206) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 12282175639) (lf 13087604776) (lf 134153572876356) (lf 12282175639)) (node (lf 12684976283) (lf 123155906297886) (lf 12684976283) (lf 12684976283)) (node (lf 1663131) (lf 1004396186398179364) (lf 1663131) (lf 1663131)) (node (lf 16577781943) (lf 8707745989688981749780) (lf 16577781943) (lf 16577781943))) (node (node (lf 123708011454617) (lf 1144024269602144328) (lf 123708011454617) (lf 123708011454617)) (node (lf 125908377215173) (lf 9298023796645367906344) (lf 125908377215173) (lf 125908377215173)) (node (lf 7852564517) (lf 666607515399782408) (lf 7852564517) (lf 7852564517)) (node (lf 3162371) (lf 1062977066146562152) (lf 3162371) (lf 3162371)))) (node (node (node (lf 882795696851320965) (lf 3342673) (lf 801734195918815274) (lf 882795696851320965)) (node (lf 1053936882281627786) (lf 9371810764144247308312) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 62127843434569) (lf 138552693194836) (lf 62127843434569) (lf 62127843434569)) (node (lf 16175177963) (lf 103365099159564) (lf 16175177963) (lf 16175177963))) (node (node (lf 10805698697) (lf 3506559) (lf 11945836594) (lf 10805698697)) (node (lf 7852040213) (lf 927847081589604380) (lf 7852040213) (lf 7852040213)) (node (lf 2023647) (lf 9150593983432754987092) (lf 2023647) (lf 2023647)) (node (lf 1085498367650955440) (lf 1044923084413141012) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 88520954929301) (lf 12885450816) (lf 88520954929301) (lf 88520954929301)) (node (lf 139101174472877) (lf 9150449838557864919070) (lf 139101174472877) (lf 139101174472877)) (node (lf 794719) (lf 14966669354) (lf 794719) (lf 794719)) (node (lf 136905708339416) (lf 103365100175396) (lf 136905708339416) (lf 136905708339416))) (node (node (lf 774711505958748292) (lf 1135039060579942512) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 44535120453701) (lf 9372080988917983051816) (lf 44535120453701) (lf 44535120453701)) (node (lf 7986798631) (lf 7231862342004387381256) (lf 7986798631) (lf 7986798631)) (node (lf 3326221) (lf 846770199440212004) (lf 3326221) (lf 3326221)))) (node (node (node (lf 1122313) (lf 3473761) (lf 8707746001783609655338) (lf 1122313)) (node (lf 130303739125925) (lf 9298239960631389061144) (lf 130303739125925) (lf 130303739125925)) (node (lf 1843409) (lf 8855301946572114755638) (lf 1843409) (lf 1843409)) (node (lf 1957999) (lf 11408850956) (lf 1957999) (lf 1957999))) (node (node (lf 82814444134824463330082835) (lf 105564055535644) (lf 1540152) (lf 82814444134824463330082835)) (node (lf 1107989974220161190) (lf 1080980466318344220) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 8120901657) (lf 9372063014101892137072) (lf 8120901657) (lf 8120901657)) (node (lf 68727329300565) (lf 6567806583544469602324) (lf 68727329300565) (lf 68727329300565))) (node (node (lf 2080595979) (lf 16912769148) (lf 2080595979) (lf 2080595979)) (node (lf 140200551833759) (lf 9298167906335885885470) (lf 140200551833759) (lf 140200551833759)) (node (lf 1013431976714764448) (lf 129757338239032) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 2072701) (lf 882798996190953514) (lf 2072701) (lf 2072701))) (node (node (lf 8486322021408760414342) (lf 1143997876691763224) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 114912455598217) (lf 9371765739143089799212) (lf 114912455598217) (lf 114912455598217)) (node (lf 66527500509225) (lf 96766150443016) (lf 66527500509225) (lf 66527500509225)) (node (lf 3490077) (lf 9002812838871671652388) (lf 3490077) (lf 3490077))))) (node (node (node (node (lf 1597573) (lf 3309867) (lf 9003074047650059616292) (lf 1597573)) (node (lf 57728186064937) (lf 6715389545532692463640) (lf 57728186064937) (lf 57728186064937)) (node (lf 15906611409) (lf 116560447045686) (lf 15906611409) (lf 15906611409)) (node (lf 9150666052579048063144) (lf 127552476479496) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 7379454317793297612932) (lf 3285391) (lf 1062946276330897456) (lf 7379454317793297612932)) (node (lf 1369155863667154988) (lf 900812289282998300) (lf 1369155863667154988) (lf 1369155863667154988)) (node (lf 134704738771093) (lf 7822347334334842257472) (lf 134704738771093) (lf 134704738771093)) (node (lf 62129856946257) (lf 1540108) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 116558434312324) (lf 878307491057238046) (lf 13960183888) (lf 116558434312324)) (node (lf 8120639513) (lf 9150341752166807830558) (lf 8120639513) (lf 8120639513)) (node (lf 1827037) (lf 1062965520469164052) (lf 1827037) (lf 1827037)) (node (lf 8523800691) (lf 9002812830075578630164) (lf 8523800691) (lf 8523800691))) (node (node (lf 8191210140627843104918) (lf 927847087293972544) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 614467) (lf 7379517376979811090472) (lf 614467) (lf 614467)) (node (lf 1990851) (lf 87970057125896) (lf 1990851) (lf 1990851)) (node (lf 14093884496544902529118) (lf 127554087092280) (lf 14093884496544902529118) (lf 14093884496544902529118)))) (node (node (node (lf 1409392645) (lf 3547567) (lf 8781695105466144456742) (lf 1409392645)) (node (lf 1044928033423917192) (lf 139648178307096) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 100949364644899552838074382) (lf 136352864600136) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 16040943819) (lf 93469226123276) (lf 16040943819) (lf 16040943819))) (node (node (lf 1206988891270258692) (lf 3219847) (lf 114361021104176) (lf 1206988891270258692)) (node (lf 16308953267) (lf 14227767324) (lf 16308953267) (lf 16308953267)) (node (lf 974919) (lf 9298239982621621616704) (lf 974919) (lf 974919)) (node (lf 132507192107185) (lf 1062952875682791438) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 12282224791) (lf 1008898681950502947) (lf 8781713142954398154832) (lf 12282224791)) (node (lf 16845889715) (lf 139648580960286) (lf 16845889715) (lf 16845889715)) (node (lf 6510321749) (lf 122608164306980) (lf 6510321749) (lf 6510321749)) (node (lf 13872496543863466164312) (lf 8707908119275567382548) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 319523) (lf 1008922877850550356) (lf 319523) (lf 319523)) (node (lf 15369543813) (lf 9298059825442386935848) (lf 15369543813) (lf 15369543813)) (node (lf 15638241477) (lf 747685508200841224) (lf 15638241477) (lf 15638241477)) (node (lf 3350935) (lf 15839002732) (lf 3350935) (lf 3350935)))) (node (node (node (lf 2617368583) (lf 3490133) (lf 9002812842170206535722) (lf 2617368583)) (node (lf 59926672416811) (lf 9150485864056349065240) (lf 59926672416811) (lf 59926672416811)) (node (lf 1513271052884099144) (lf 138553498501216) (lf 1513271052884099144) (lf 1513271052884099144)) (node (lf 15906726061) (lf 11006148620) (lf 15906726061) (lf 15906726061))) (node (node (lf 14027071631) (lf 878301993096364056) (lf 9002947954557074407474) (lf 14027071631)) (node (lf 1499191) (lf 1116998268757737500) (lf 1499191) (lf 1499191)) (node (lf 2023575) (lf 9298239993616737894484) (lf 2023575) (lf 2023575)) (node (lf 16443662515) (lf 10738630676) (lf 16443662515) (lf 16443662515))) (node (node (lf 119307280490633) (lf 14227767331) (lf 119307280490633) (lf 119307280490633)) (node (lf 69823350956087) (lf 8265042151815214858270) (lf 69823350956087) (lf 69823350956087)) (node (lf 1843423) (lf 116011094638640) (lf 1843423) (lf 1843423)) (node (lf 8389615723) (lf 1098968479770247204) (lf 8389615723) (lf 8389615723))) (node (node (lf 1026915284114751620) (lf 1144052856904466556) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 57729796874309) (lf 113261241024556) (lf 57729796874309) (lf 57729796874309)) (node (lf 15638257863) (lf 6494001586253917896712) (lf 15638257863) (lf 15638257863)) (node (lf 3293455) (lf 93469494558756) (lf 3293455) (lf 3293455)))) (node (node (node (lf 9740205143286557491204) (lf 3162467) (lf 127554758180906) (lf 9740205143286557491204)) (node (lf 130304812916909) (lf 9372080980121890029592) (lf 130304812916909) (lf 130304812916909)) (node (lf 16174948553) (lf 9150485880549023481910) (lf 16174948553) (lf 16174948553)) (node (lf 69826438291535) (lf 882802288551657484) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 12013723795) (lf 116559171977244) (lf 1044949469739221048) (lf 12013723795)) (node (lf 9076653868811560468630) (lf 1080987063388209180) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 14564368537) (lf 1004399483054063624) (lf 14564368537) (lf 14564368537)) (node (lf 139104933028083) (lf 8560054943508725055508) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 1269907) (lf 864791194952532022) (lf 1269907) (lf 1269907)) (node (lf 1441187619047669808) (lf 9372026940224896368670) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 876645) (lf 130856850522222) (lf 876645) (lf 876645)) (node (lf 1711436586065756252) (lf 11409817642) (lf 1711436586065756252) (lf 1711436586065756252))) (node (node (lf 31338833174565) (lf 6715326495137909162008) (lf 31338833174565) (lf 31338833174565)) (node (lf 8560262142083443769540) (lf 9371846803936382615596) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 108807751456828358694338600) (lf 8781451894593591590920) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3440927) (lf 936838887815708708) (lf 3440927) (lf 3440927))))) (node (node (node (node (lf 1597575) (lf 3244337) (lf 846770199574429734) (lf 1597575)) (node (lf 92919941079177) (lf 8264916047727113371672) (lf 92919941079177) (lf 92919941079177)) (node (lf 129756332376260) (lf 138550679928886) (lf 129756332376260) (lf 129756332376260)) (node (lf 9150666052578913616040) (lf 87970862497804) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 2885804043) (lf 3482023) (lf 882808892869345328) (lf 2885804043)) (node (lf 11879686313) (lf 1080956277062172700) (lf 11879686313) (lf 11879686313)) (node (lf 9003002018649834406084) (lf 9298086860234290741312) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 62129856716849) (lf 15570108428) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 1677910023) (lf 1008895937332641822) (lf 16376103028) (lf 1677910023)) (node (lf 66524279021593) (lf 8264916051025648255006) (lf 66524279021593) (lf 66524279021593)) (node (lf 1810587) (lf 122606553661476) (lf 1810587) (lf 1810587)) (node (lf 16712130803) (lf 1062930883168108564) (lf 16712130803) (lf 16712130803))) (node (node (lf 10805829785) (lf 1080969474624847936) (lf 10805829785) (lf 10805829785)) (node (lf 1613893) (lf 9150404808059149271080) (lf 1613893) (lf 1613893)) (node (lf 7315726437) (lf 74770548883464) (lf 7315726437) (lf 7315726437)) (node (lf 115457101795695841518534718) (lf 127555966599272) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))) (node (node (node (lf 4630683653) (lf 3342661) (lf 6567833617236861780010) (lf 4630683653)) (node (lf 1342096881098178570) (lf 9150404799263056248856) (lf 1342096881098178570) (lf 1342096881098178570)) (node (lf 131405532684431) (lf 123159127523406) (lf 131405532684431) (lf 131405532684431)) (node (lf 1941613) (lf 107762877497356) (lf 1941613) (lf 1941613))) (node (node (lf 1216014781350232070) (lf 3441021) (lf 8781713125362212110384) (lf 1216014781350232070)) (node (lf 3825623061) (lf 16912449564) (lf 3825623061) (lf 3825623061)) (node (lf 1777875) (lf 9372081002112122585152) (lf 1777875) (lf 1777875)) (node (lf 132507057856721) (lf 738678309751390228) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 31337759285257) (lf 1134999476013858856) (lf 8781713156148537688168) (lf 31337759285257)) (node (lf 1126004373065187498) (lf 8264961087021922041886) (lf 1126004373065187498) (lf 1126004373065187498)) (node (lf 6241820701) (lf 14966620196) (lf 6241820701) (lf 6241820701)) (node (lf 13872496543862660726840) (lf 9003074038853966594068) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 1400995) (lf 1144030866671910996) (lf 1400995) (lf 1400995)) (node (lf 13893181639) (lf 9298086847040151207976) (lf 13893181639) (lf 13893181639)) (node (lf 15906676901) (lf 103364831543304) (lf 15906676901) (lf 15906676901)) (node (lf 3211529) (lf 747687701855387684) (lf 3211529) (lf 3211529)))) (node (node (node (lf 11208302727) (lf 3424599) (lf 11408965674) (lf 11208302727)) (node (lf 26941055082509) (lf 8265096191712208519192) (lf 26941055082509) (lf 26941055082509)) (node (lf 1712335) (lf 139654083887216) (lf 1712335) (lf 1712335)) (node (lf 16980517101) (lf 11140382732) (lf 16980517101) (lf 16980517101))) (node (node (lf 14027202697) (lf 1080971123154092056) (lf 9003074055346641010738) (lf 14027202697)) (node (lf 93696104730989123407855638) (lf 954873077803057180) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 5973385289) (lf 9372081013107238862932) (lf 5973385289) (lf 5973385289)) (node (lf 2007157) (lf 738671706507608084) (lf 2007157) (lf 2007157))) (node (node (lf 972861642219094152) (lf 15033983072) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 12953575583) (lf 9371846796239801221150) (lf 12953575583) (lf 12953575583)) (node (lf 1843297) (lf 14966718512) (lf 1843297) (lf 1843297)) (node (lf 16980599027) (lf 91270202982438) (lf 16980599027) (lf 16980599027))) (node (node (lf 10847144904496058220550) (lf 10200776728) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 57729796874249) (lf 136350985551916) (lf 57729796874249) (lf 57729796874249)) (node (lf 16040911015) (lf 91268592222216) (lf 16040911015) (lf 16040911015)) (node (lf 3408153) (lf 7010555471708161441828) (lf 3408153) (lf 3408153)))) (node (node (node (lf 9740205152083657170948) (lf 3178857) (lf 134151828045866) (lf 9740205152083657170948)) (node (lf 1062946280693907620) (lf 864777994168942620) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 1745107) (lf 9371900852629469298742) (lf 1745107) (lf 1745107)) (node (lf 132507192058063) (lf 11811553292) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 1946329107) (lf 131954482479132) (lf 1071984262045827128) (lf 1946329107)) (node (lf 8120639543) (lf 1117024657037197340) (lf 8120639543) (lf 8120639543)) (node (lf 16711885001) (lf 14161084424) (lf 16711885001) (lf 16711885001)) (node (lf 139104933028053) (lf 6567833605142233874452) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 1279072873654468620) (lf 954870335600754742) (lf 1279072873654468620) (lf 1279072873654468620)) (node (lf 175926222979120) (lf 94569274638376) (lf 175926222979120) (lf 175926222979120)) (node (lf 1892581) (lf 1827004) (lf 1892581) (lf 1892581)) (node (lf 139105067180221) (lf 1062946279820984368) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 26940786663433) (lf 8855148807692109463576) (lf 26940786663433) (lf 26940786663433)) (node (lf 8560262142083443769480) (lf 9371900847131911159852) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 132506789404841) (lf 1062924286098341896) (lf 132506789404841) (lf 132506789404841)) (node (lf 3195173) (lf 11006312484) (lf 3195173) (lf 3195173)))))) (node (node (node (node (node (lf 90117) (lf 3211559) (lf 1098981674178215972) (lf 90117)) (node (lf 31339370061861) (lf 6715371531134182948888) (lf 31339370061861) (lf 31339370061861)) (node (lf 1925323) (lf 9372026947921477763116) (lf 1925323) (lf 1925323)) (node (lf 136904835899561) (lf 1044938476770623496) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 10268778629) (lf 3178861) (lf 8707664940288851722288) (lf 10268778629)) (node (lf 35737416605737) (lf 1080950779503951900) (lf 35737416605737) (lf 35737416605737)) (node (lf 64327135043605) (lf 9372080996614564446262) (lf 64327135043605) (lf 64327135043605)) (node (lf 1144046262788374758) (lf 129749620293644) (lf 1144046262788374758) (lf 1144046262788374758))) (node (node (lf 5704491029) (lf 878294296917508126) (lf 15972810808) (lf 5704491029)) (node (lf 66524279136297) (lf 92369580261406) (lf 66524279136297) (lf 66524279136297)) (node (lf 1007709) (lf 14966816780) (lf 1007709) (lf 1007709)) (node (lf 1135043461982863572) (lf 8707655917696434176020) (lf 1135043461982863572) (lf 1135043461982863572))) (node (node (lf 10551960982613777399830) (lf 1135014320695902262) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 869299194305052832) (lf 116559507521576) (lf 869299194305052832) (lf 869299194305052832)) (node (lf 1925351) (lf 14966980688) (lf 1925351) (lf 1925351)) (node (lf 1139548161054703836) (lf 103366039699506) (lf 1139548161054703836) (lf 1139548161054703836)))) (node (node (node (lf 1597587) (lf 3424567) (lf 1044926379994841126) (lf 1597587)) (node (lf 97318121808009) (lf 109961363914776) (lf 97318121808009) (lf 97318121808009)) (node (lf 61028331806795) (lf 123158187999296) (lf 61028331806795) (lf 61028331806795)) (node (lf 7449960491) (lf 103364025286668) (lf 7449960491) (lf 7449960491))) (node (node (lf 13624500363) (lf 3408249) (lf 8707718983484380266544) (lf 13624500363)) (node (lf 12953460905) (lf 1080958476085461020) (lf 12953460905) (lf 12953460905)) (node (lf 729171) (lf 9298113881832055013440) (lf 729171) (lf 729171)) (node (lf 13577312605488510992464) (lf 846767998940528654) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 10268893331) (lf 1144003926154002462) (lf 127556503011396) (lf 10268893331)) (node (lf 12685041835) (lf 109961766567966) (lf 12685041835) (lf 12685041835)) (node (lf 2056403) (lf 1728672) (lf 2056403) (lf 2056403)) (node (lf 16577880247) (lf 1098981673104474132) (lf 16577880247) (lf 16577880247))) (node (node (lf 123708011454623) (lf 954873085252239432) (lf 123708011454623) (lf 123708011454623)) (node (lf 14295834821) (lf 8265006128515753967656) (lf 14295834821) (lf 14295834821)) (node (lf 7315693637) (lf 6272559592575707807752) (lf 7315693637) (lf 7315693637)) (node (lf 1148555359906676926) (lf 1062957274937262148) (lf 1148555359906676926) (lf 1148555359906676926)))) (node (node (node (lf 11074183301) (lf 3359055) (lf 8707655929791062081578) (lf 11074183301)) (node (lf 11611234443) (lf 8855301930079440338968) (lf 11611234443) (lf 11611234443)) (node (lf 8781650092016033906830) (lf 123159530176596) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 13429788191944845590572) (lf 792723697592205324) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 13892706439) (lf 3408255) (lf 936846584397103154) (lf 13892706439)) (node (lf 3825508373) (lf 1135007169977434140) (lf 3825508373) (lf 3825508373)) (node (lf 1728711) (lf 9372026963314640552008) (lf 1728711) (lf 1728711)) (node (lf 1085498367919587504) (lf 87970862792724) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 84628054252196339615170568) (lf 13087719478) (lf 134156257230956) (lf 84628054252196339615170568)) (node (lf 12953559213) (lf 7822284265248361283614) (lf 12953559213) (lf 12953559213)) (node (lf 1810645) (lf 122608164356138) (lf 1810645) (lf 1810645)) (node (lf 136905708437736) (lf 765702107344224292) (lf 136905708437736) (lf 136905708437736))) (node (node (lf 95119098552453) (lf 1135030264486920288) (lf 95119098552453) (lf 95119098552453)) (node (lf 15503777927) (lf 9371954888128416448552) (lf 15503777927) (lf 15503777927)) (node (lf 7047274535) (lf 6493992579054663139336) (lf 7047274535) (lf 7047274535)) (node (lf 3195149) (lf 6494019616045590200356) (lf 3195149) (lf 3195149)))) (node (node (node (lf 11208417415) (lf 3375457) (lf 12617859114) (lf 11208417415)) (node (lf 103915728511147) (lf 9150593950447406153752) (lf 103915728511147) (lf 103915728511147)) (node (lf 16174948553) (lf 7600923349557583544374) (lf 16174948553) (lf 16174948553)) (node (lf 15906676909) (lf 882798990016725004) (lf 15906676909) (lf 15906676909))) (node (node (lf 114361021759630) (lf 1597468) (lf 127555966140472) (lf 114361021759630)) (node (lf 105015642742935) (lf 954876376337989660) (lf 105015642742935) (lf 105015642742935)) (node (lf 6510288921) (lf 9372063005305799114848) (lf 6510288921) (lf 6510288921)) (node (lf 68727597867093) (lf 90169885884436) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 1946378259) (lf 16644333688) (lf 1946378259) (lf 1946378259)) (node (lf 12819292319) (lf 9298113863140357341214) (lf 12819292319) (lf 12819292319)) (node (lf 1585320401457315920) (lf 14966816824) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 2089211) (lf 792727003643379754) (lf 2089211) (lf 2089211))) (node (node (lf 819747502366670982) (lf 1008889885857382424) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 128106595147973) (lf 8264961094718503436332) (lf 128106595147973) (lf 128106595147973)) (node (lf 66528037642313) (lf 792708304966385672) (lf 66528037642313) (lf 66528037642313)) (node (lf 3391773) (lf 801730897383931940) (lf 3391773) (lf 3391773))))) (node (node (node (node (lf 1138821) (lf 3162411) (lf 114360215797796) (lf 1138821)) (node (lf 57728185999397) (lf 9150341748868272947224) (lf 57728185999397) (lf 57728185999397)) (node (lf 15906513099) (lf 105565330604086) (lf 15906513099) (lf 15906513099)) (node (lf 132506789159081) (lf 107761266884616) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 13490135177) (lf 3342701) (lf 103365904629808) (lf 13490135177)) (node (lf 1369129474381414440) (lf 11274616860) (lf 1369129474381414440) (lf 1369129474381414440)) (node (lf 102762974708232082422267924) (lf 8855337980866691924032) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 1144045712696983758) (lf 127555966140428) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 954846693886673028) (lf 819744752982736926) (lf 1044942878306795588) (lf 954846693886673028)) (node (lf 8120705081) (lf 7822176178857304195102) (lf 8120705081) (lf 8120705081)) (node (lf 614427) (lf 14966439950) (lf 614427) (lf 614427)) (node (lf 2023543) (lf 801722101290909716) (lf 2023543) (lf 2023543))) (node (node (lf 105014166282383) (lf 1144021519950659638) (lf 105014166282383) (lf 105014166282383)) (node (lf 106115624206496) (lf 138549740404776) (lf 106115624206496) (lf 106115624206496)) (node (lf 1990891) (lf 16376291444) (lf 1990891) (lf 1990891)) (node (lf 9335178535360133824700) (lf 11946688562) (lf 9335178535360133824700) (lf 9335178535360133824700)))) (node (node (node (lf 1409359877) (lf 3440961) (lf 1044938478783889446) (lf 1409359877)) (node (lf 792726454291169416) (lf 131951596797976) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 100948774286038799349235726) (lf 139650862661696) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 15906726091) (lf 9932275724) (lf 15906726091) (lf 15906726091))) (node (node (lf 1206988890263601156) (lf 3506553) (lf 8560226095687728234544) (lf 1206988890263601156)) (node (lf 1080969475564863656) (lf 12885426204) (lf 1080969475564863656) (lf 1080969475564863656)) (node (lf 729111) (lf 9298167925027583557696) (lf 729111) (lf 729111)) (node (lf 13577312604388730732592) (lf 8707664921597154050062) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 10671546515) (lf 819747502097350696) (lf 8707908152260916215888) (lf 10671546515)) (node (lf 16845873323) (lf 131951999451166) (lf 16845873323) (lf 16845873323)) (node (lf 2056347) (lf 1004399484933111844) (lf 2056347) (lf 2056347)) (node (lf 9372063017957968363702) (lf 8560226080294565445652) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 15101075617) (lf 1008922871206674467) (lf 15101075617) (lf 15101075617)) (node (lf 117111478853765) (lf 9371810772940340330536) (lf 117111478853765) (lf 117111478853765)) (node (lf 6778560549) (lf 8707529810309797806088) (lf 6778560549) (lf 6778560549)) (node (lf 3227907) (lf 1071984265401319528) (lf 3227907) (lf 3227907)))) (node (node (node (lf 1105927) (lf 3375445) (lf 7231925411090868355114) (lf 1105927)) (node (lf 1417261) (lf 7600959361861928157208) (lf 1417261) (lf 1417261)) (node (lf 62128917192783) (lf 139652204838996) (lf 62128917192783) (lf 62128917192783)) (node (lf 132507057873069) (lf 882795691481792524) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 11879440521) (lf 107212584484888) (lf 12617924658) (lf 11879440521)) (node (lf 1387139474911428628) (lf 954868679756480540) (lf 1387139474911428628) (lf 1387139474911428628)) (node (lf 1826967) (lf 9298167936022699835476) (lf 1826967) (lf 1826967)) (node (lf 1085497268139327664) (lf 1062937482922655764) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 84122774184073) (lf 13087801408) (lf 84122774184073) (lf 84122774184073)) (node (lf 138551351550124) (lf 9298023791147809767454) (lf 138551351550124) (lf 138551351550124)) (node (lf 778319) (lf 1004400585250062384) (lf 778319) (lf 778319)) (node (lf 136905574121688) (lf 936838893184614436) (lf 136905574121688) (lf 136905574121688))) (node (node (lf 1026915284316102818) (lf 1144046259834699888) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 57729259987013) (lf 100067101294636) (lf 57729259987013) (lf 57729259987013)) (node (lf 6912794663) (lf 8560027915313891016712) (lf 6912794663) (lf 6912794663)) (node (lf 3162383) (lf 7010528450110397169700) (lf 3162383) (lf 3162383)))) (node (node (node (lf 22541666164743) (lf 3490145) (lf 107763548586026) (lf 22541666164743)) (node (lf 130304812884139) (lf 9372026936926361485336) (lf 130304812884139) (lf 130304812884139)) (node (lf 1974481) (lf 9150449851752004452406) (lf 1974481) (lf 1974481)) (node (lf 69826572574827) (lf 801737494051029004) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 10134659219) (lf 107215269134364) (lf 12751192120) (lf 10134659219)) (node (lf 1107989974220161174) (lf 1117009263874179100) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 15101272277) (lf 9372081032898448162936) (lf 15101272277) (lf 15101272277)) (node (lf 8389566565) (lf 765693304271880212) (lf 8389566565) (lf 8389566565))) (node (node (lf 10671579283) (lf 16913031292) (lf 10671579283) (lf 10671579283)) (node (lf 1144019871287656606) (lf 9371954882630858309662) (lf 1144019871287656606) (lf 1144019871287656606)) (node (lf 1013431976714698912) (lf 1826872) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 68727732084845) (lf 1044928582776586282) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 1035927981061849222) (lf 6198817661073102192664) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 128107668906181) (lf 8265042159511796252716) (lf 128107668906181) (lf 128107668906181)) (node (lf 108807751488355205487820872) (lf 7231925392399170682888) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (node (lf 3522845) (lf 97867541135396) (lf 3522845) (lf 3522845))))) (node (node (node (node (lf 1138823) (lf 3326251) (lf 129753378816036) (lf 1138823)) (node (lf 57727649128457) (lf 7379472332187444281368) (lf 57727649128457) (lf 57727649128457)) (node (lf 15906611397) (lf 123157516910646) (lf 15906611397) (lf 15906611397)) (node (lf 8855486620552901755048) (lf 130851011411976) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 1138699) (lf 3342703) (lf 1071953475719856176) (lf 1138699)) (node (lf 1369155863667154984) (lf 927833887449874460) (lf 1369155863667154984) (lf 1369155863667154984)) (node (lf 121510330671253) (lf 8265069192104676802624) (lf 121510330671253) (lf 121510330671253)) (node (lf 62129856946225) (lf 12751192076) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 1237015) (lf 900827138461597726) (lf 15570796648) (lf 1237015)) (node (lf 35737953443865) (lf 9297915704756752678942) (lf 35737953443865) (lf 35737953443865)) (node (lf 1810643) (lf 1062972117538930708) (lf 1810643) (lf 1810643)) (node (lf 8523800679) (lf 97866467393556) (lf 8523800679) (lf 8523800679))) (node (node (lf 8191210140627843104910) (lf 954870336271843392) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 1614019) (lf 7600878305864728363048) (lf 1614019) (lf 1614019)) (node (lf 1990819) (lf 747672307484426248) (lf 1990819) (lf 1990819)) (node (lf 14093884496544902398014) (lf 129753110380600) (lf 14093884496544902398014) (lf 14093884496544902398014)))) (node (node (node (lf 2483134469) (lf 3178821) (lf 127554489745446) (lf 2483134469)) (node (lf 1044931881915957384) (lf 7084369463003828371480) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 131405666967755) (lf 138551887888456) (lf 131405666967755) (lf 131405666967755)) (node (lf 16040943787) (lf 96767761055756) (lf 16040943787) (lf 16040943787))) (node (node (lf 1171471) (lf 3375485) (lf 8707908134668730171440) (lf 1171471)) (node (lf 16308920467) (lf 15033171996) (lf 16308920467) (lf 16308920467)) (node (lf 581655) (lf 9372026958916594040896) (lf 581655) (lf 581655)) (node (lf 132507192074449) (lf 12617629710) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 12282159239) (lf 1008898681950724136) (lf 129756331606096) (lf 12282159239)) (node (lf 12819194011) (lf 7084369466302363254814) (lf 12819194011) (lf 12819194011)) (node (lf 8389402717) (lf 1044957720103157796) (lf 8389402717) (lf 8389402717)) (node (lf 13872496543863466164280) (lf 8781695095570539806740) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 352291) (lf 1117009268907638868) (lf 352291) (lf 352291)) (node (lf 8412670170696942895236) (lf 9371846801737359360040) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 15638241445) (lf 765699906710355976) (lf 15638241445) (lf 15638241445)) (node (lf 3514795) (lf 15973220462) (lf 3514795) (lf 3514795)))) (node (node (node (lf 4765048839) (lf 3539285) (lf 97867943788586) (lf 4765048839)) (node (lf 24741897609229) (lf 9371846792941266337816) (lf 24741897609229) (lf 24741897609229)) (node (lf 14027448521) (lf 139653010145376) (lf 14027448521) (lf 14027448521)) (node (lf 139104396091621) (lf 792724797103849484) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 14027202703) (lf 878307490654584856) (lf 8707908135768241799218) (lf 14027202703)) (node (lf 31339772796967) (lf 1135012667535654940) (lf 31339772796967) (lf 31339772796967)) (node (lf 9076798002143725928598) (lf 9372026969911710318676) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 16577880243) (lf 6272631656766815633428) (lf 16577880243) (lf 16577880243))) (node (node (lf 720660063086346376) (lf 14227767363) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 69823350956063) (lf 8855337962174994251806) (lf 69823350956063) (lf 69823350956063)) (node (lf 1827023) (lf 122608164405296) (lf 1827023) (lf 1827023)) (node (lf 8523833459) (lf 11007164452) (lf 8523833459) (lf 8523833459))) (node (node (lf 1368103) (lf 711652306021744664) (lf 1368103) (lf 1368103)) (node (lf 44535120437257) (lf 116559775957036) (lf 44535120437257) (lf 44535120437257)) (node (lf 15638257831) (lf 747672308692598792) (lf 15638257831) (lf 15638257831)) (node (lf 3326223) (lf 6567833613938326896676) (lf 3326223) (lf 3326223)))) (node (node (node (lf 9740205152082650513412) (lf 3195235) (lf 9003074050948594499626) (lf 9740205152082650513412)) (node (lf 130304812884133) (lf 756691601501437980) (lf 130304812884133) (lf 130304812884133)) (node (lf 16175079633) (lf 9371846809433940754486) (lf 16175079633) (lf 16175079633)) (node (lf 13503521126143666995278) (lf 1044931877552914444) (lf 13503521126143666995278) (lf 13503521126143666995278))) (node (node (lf 7748434236364146507923) (lf 116553870237724) (lf 1098992666072973368) (lf 7748434236364146507923)) (node (lf 4362543159) (lf 1117015860944044060) (lf 4362543159) (lf 4362543159)) (node (lf 15101272265) (lf 1004400582565707784) (lf 15101272265) (lf 15101272265)) (node (lf 136905641320661) (lf 8707628896098669903892) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 1269899) (lf 878307492667850806) (lf 1269899) (lf 1269899)) (node (lf 175926223028280) (lf 9298275992726942973982) (lf 175926223028280) (lf 175926223028280)) (node (lf 876647) (lf 1540179) (lf 876647) (lf 876647)) (node (lf 1711436586065690716) (lf 96767761121328) (lf 1711436586065690716) (lf 1711436586065690716))) (node (node (lf 22542605918217) (lf 7084261376612771282968) (lf 22542605918217) (lf 22542605918217)) (node (lf 7969930299079227113608) (lf 8265096202707324796972) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 108807751488355205487591464) (lf 9002812823478508863496) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (node (lf 3490079) (lf 1044925280483213348) (lf 3490079) (lf 3490079))))) (node (node (node (node (lf 1204363) (lf 3309873) (lf 93469628776486) (lf 1204363)) (node (lf 128104447402149) (lf 9150359763266782461976) (lf 128104447402149) (lf 128104447402149)) (node (lf 129757137731786) (lf 139650191573046) (lf 129757137731786) (lf 129757137731786)) (node (lf 7449976939) (lf 738671705165299724) (lf 7449976939) (lf 7449976939))) (node (node (lf 10403045515) (lf 3506545) (lf 936852088397889584) (lf 10403045515)) (node (lf 132503030833321) (lf 1116985074618007580) (lf 132503030833321) (lf 132503030833321)) (node (lf 8117540287063797563540) (lf 9371873836529263165504) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 62129722695761) (lf 15838576652) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 3691192343) (lf 1080971123556745246) (lf 107764890763326) (lf 3691192343)) (node (lf 12819341491) (lf 9150359766565317345310) (lf 12819341491) (lf 12819341491)) (node (lf 1827019) (lf 122607493185586) (lf 1827019) (lf 1827019)) (node (lf 17114800375) (lf 1071938082557067284) (lf 17114800375) (lf 17114800375))) (node (node (lf 106113677910169) (lf 1080971125838446656) (lf 106113677910169) (lf 106113677910169)) (node (lf 11953868501719538221060) (lf 9297978760649094119464) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 7852597349) (lf 103363219914760) (lf 7852597349) (lf 7852597349)) (node (lf 140204578824383) (lf 129754989854828) (lf 140204578824383) (lf 140204578824383)))) (node (node (node (lf 4630814725) (lf 3424585) (lf 792726996664057898) (lf 4630814725)) (node (lf 1342130966025822242) (lf 9297978751853001097240) (lf 1342130966025822242) (lf 1342130966025822242)) (node (lf 8781650092566125297862) (lf 131955220676686) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 68727060930605) (lf 127554087092236) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 1216014782356905990) (lf 3506557) (lf 9003074054247129382960) (lf 1216014782356905990)) (node (lf 7852204083) (lf 17046683676) (lf 7852204083) (lf 7852204083)) (node (lf 1827033) (lf 9150539933640156676168) (lf 1827033) (lf 1827033)) (node (lf 132507057856689) (lf 747685509006147604) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 48932092846089) (lf 11544059948) (lf 129757942218856) (lf 48932092846089)) (node (lf 1126004373065187482) (lf 9150404802561591132190) (lf 1126004373065187482) (lf 1126004373065187482)) (node (lf 8389369885) (lf 1004399485067329574) (lf 8389369885) (lf 8389369885)) (node (lf 13872496542763149099064) (lf 129752305074196) (lf 13872496542763149099064) (lf 13872496542763149099064))) (node (node (lf 1466531) (lf 1080987063388209187) (lf 1466531) (lf 1466531)) (node (lf 15503794375) (lf 9371900844932887904296) (lf 15503794375) (lf 15503794375)) (node (lf 16443547845) (lf 1044923083607834632) (lf 16443547845) (lf 16443547845)) (node (lf 3227913) (lf 846768000416923684) (lf 3227913) (lf 3227913)))) (node (node (node (lf 13355786375) (lf 3490135) (lf 882808892466692138) (lf 13355786375)) (node (lf 59926672416805) (lf 9150539907251877609496) (lf 59926672416805) (lf 59926672416805)) (node (lf 14027448521) (lf 138555109113976) (lf 14027448521) (lf 14027448521)) (node (lf 139104396091565) (lf 792726996127137804) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 14027202721) (lf 1135014318682636312) (lf 129754318340146) (lf 14027202721)) (node (lf 93696104703966975552176150) (lf 1008916274136809500) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 8120901717) (lf 9150666047623862812768) (lf 8120901717) (lf 8120901717)) (node (lf 68727597867123) (lf 846766899831537684) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 972865490711134344) (lf 16107044899) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 17114341567) (lf 8265069173412979130398) (lf 17114341567) (lf 17114341567)) (node (lf 12986944728738600517712) (lf 1062965522482430002) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 16980599019) (lf 103365234393126) (lf 16980599019) (lf 16980599019))) (node (node (lf 88859811120682653817520134) (lf 819738698689249304) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 99135754527527676485877828) (lf 138550008840236) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 16577781927) (lf 6567806576947399835656) (lf 16577781927) (lf 16577781927)) (node (lf 3424537) (lf 8560081973902582349860) (lf 3424537) (lf 3424537)))) (node (node (node (lf 10268778631) (lf 3211625) (lf 801737494453698608) (lf 10268778631)) (node (lf 1062952877965025450) (lf 900806791724777500) (lf 1062952877965025450) (lf 1062952877965025450)) (node (lf 1728707) (lf 9150593966940080570422) (lf 1728707) (lf 1728707)) (node (lf 140203907735759) (lf 882803388063301644) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 1946361877) (lf 136352529055772) (lf 15570108472) (lf 1946361877)) (node (lf 35737953558569) (lf 1135039055815114780) (lf 35737953558569) (lf 35737953558569)) (node (lf 14564270233) (lf 14966390792) (lf 14564270233) (lf 14564270233)) (node (lf 136905641205973) (lf 792714902036152340) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 10478164980977407000588) (lf 1008913531129298998) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 106115691421873) (lf 9150359772062875484200) (lf 106115691421873) (lf 106115691421873)) (node (lf 1925349) (lf 14161526846) (lf 1925349) (lf 1925349)) (node (lf 139104664527069) (lf 1071953479075741744) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 57727649128487) (lf 9150296712871999160344) (lf 57727649128487) (lf 57727649128487)) (node (lf 8560262142083443753096) (lf 9150593961442522431532) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 136904835915977) (lf 1098953083654176776) (lf 136904835915977) (lf 136904835915977)) (node (lf 3227941) (lf 882808892064038948) (lf 3227941) (lf 3227941)))))) (node (node (node (node (node (lf 90119) (lf 3227943) (lf 12617809956) (lf 90119)) (node (lf 26940786647049) (lf 7084306412609045069848) (lf 26940786647049) (lf 26940786647049)) (node (lf 1663115) (lf 9298276000423524368428) (lf 1663115) (lf 1663115)) (node (lf 128108474212521) (lf 1071960074534895624) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 11342520453) (lf 3195245) (lf 8781451916583824146480) (lf 11342520453)) (node (lf 62125695672361) (lf 1116979577059786780) (lf 62125695672361) (lf 62125695672361)) (node (lf 102762974726248130400632900) (lf 7600959383852160712768) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 1080995317913796814) (lf 458764) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 117108257235091) (lf 10940039198) (lf 16375513144) (lf 117108257235091)) (node (lf 66524279136281) (lf 6715371534432717832222) (lf 66524279136281) (lf 66524279136281)) (node (lf 761883) (lf 129757338238988) (lf 761883) (lf 761883)) (node (lf 1117027414004498644) (lf 8781442893991406600212) (lf 1117027414004498644) (lf 1117027414004498644))) (node (node (lf 10551960982613777399822) (lf 1144014369366392867) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 106115624304816) (lf 123156577386536) (lf 106115624304816) (lf 106115624304816)) (node (lf 1990887) (lf 15839518828) (lf 1990887) (lf 1990887)) (node (lf 1139548161054703804) (lf 936846589766008882) (lf 1139548161054703804) (lf 1139548161054703804)))) (node (node (node (lf 7158066364012550996100) (lf 3350935) (lf 1062940778772758566) (lf 7158066364012550996100)) (node (lf 128104984289445) (lf 113259898847256) (lf 128104984289445) (lf 128104984289445)) (node (lf 61028331806735) (lf 131954281152576) (lf 61028331806735) (lf 61028331806735)) (node (lf 7181262891) (lf 882786895388639244) (lf 7181262891) (lf 7181262891))) (node (node (lf 909820593553129611) (lf 3424633) (lf 104465416306736) (lf 909820593553129611)) (node (lf 132504104607913) (lf 1116987273641295900) (lf 132504104607913) (lf 132504104607913)) (node (lf 778329) (lf 9371900858127027437632) (lf 778329) (lf 778329)) (node (lf 13577312605488510992432) (lf 846770197963816974) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 10671562903) (lf 1144021518340046878) (lf 129755526299716) (lf 10671562903)) (node (lf 12685041819) (lf 113260301500446) (lf 12685041819) (lf 12685041819)) (node (lf 1728667) (lf 1826976) (lf 1728667) (lf 1728667)) (node (lf 17114783975) (lf 12617678868) (lf 17114783975) (lf 17114783975))) (node (node (lf 12953329817) (lf 1080973874818842696) (lf 12953329817) (lf 12953329817)) (node (lf 15369576645) (lf 8855301938875533361192) (lf 15369576645) (lf 15369576645)) (node (lf 7315693605) (lf 6493920521460625080328) (lf 7315693605) (lf 7315693605)) (node (lf 1148553160883421374) (lf 13154648132) (lf 1148553160883421374) (lf 1148553160883421374)))) (node (node (node (lf 13221666949) (lf 3457359) (lf 9002803834970951778346) (lf 13221666949)) (node (lf 15772000427) (lf 9150449835259330035736) (lf 15772000427) (lf 15772000427)) (node (lf 1712209) (lf 131955623329876) (lf 1712209) (lf 1712209)) (node (lf 13429788193594314358828) (lf 801730896981164044) (lf 13429788193594314358828) (lf 13429788193594314358828))) (node (node (lf 13892837519) (lf 3441023) (lf 1062947375842525234) (lf 13892837519)) (node (lf 7852204069) (lf 1144014369366392860) (lf 7852204069) (lf 7852204069)) (node (lf 2023635) (lf 9150539936938691559502) (lf 2023635) (lf 2023635)) (node (lf 8892402629997261095088) (lf 103364831641620) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 10330573028832560988168) (lf 12885426211) (lf 134156391448686) (lf 10330573028832560988168)) (node (lf 16980123837) (lf 8265006123018195828766) (lf 16980123837) (lf 16980123837)) (node (lf 16980353237) (lf 1062972119015325738) (lf 16980353237) (lf 16980353237)) (node (lf 136905708437720) (lf 792723705108496420) (lf 136905708437720) (lf 136905708437720))) (node (node (lf 125905692598437) (lf 1144037461594194016) (lf 125905692598437) (lf 125905692598437)) (node (lf 8486430125394151096454) (lf 9298239969427482083368) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 7986864231) (lf 738665109437841416) (lf 7986864231) (lf 7986864231)) (node (lf 3244301) (lf 6567806592340562624548) (lf 3244301) (lf 3244301)))) (node (node (node (lf 13356032135) (lf 3408225) (lf 8707718980185845383210) (lf 13356032135)) (node (lf 130304007577771) (lf 9298167903037351002136) (lf 130304007577771) (lf 130304007577771)) (node (lf 1712329) (lf 7822284278442500816950) (lf 1712329) (lf 1712329)) (node (lf 16980484269) (lf 1062942977795899404) (lf 16980484269) (lf 16980484269))) (node (node (lf 114361021759624) (lf 100066497314844) (lf 129754989428792) (lf 114361021759624)) (node (lf 135802505322663) (lf 1008919572671741980) (lf 135802505322663) (lf 135802505322663)) (node (lf 8120901705) (lf 9372081019704308629600) (lf 8120901705) (lf 8120901705)) (node (lf 8389599349) (lf 9002758786880050085908) (lf 8389599349) (lf 8389599349))) (node (node (lf 1946378251) (lf 16644595832) (lf 1946378251) (lf 1946378251)) (node (lf 17114325175) (lf 9371900839435329765406) (lf 17114325175) (lf 17114325175)) (node (lf 1013431976714764496) (lf 127550328823864) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 2056435) (lf 93469226237994) (lf 2056435) (lf 2056435))) (node (node (lf 1035927981128999074) (lf 1116976278524887064) (lf 1035927981128999074) (lf 1035927981128999074)) (node (lf 128106595147913) (lf 9150404810258172526636) (lf 128106595147913) (lf 128106595147913)) (node (lf 66528037642281) (lf 846773496096096264) (lf 66528037642281) (lf 66528037642281)) (node (lf 3440925) (lf 7674647265562168016932) (lf 3440925) (lf 3440925))))) (node (node (node (node (lf 1204357) (lf 3195179) (lf 8781695104366632828964) (lf 1204357)) (node (lf 57727112224777) (lf 9297915701458217795608) (lf 57727112224777) (lf 57727112224777)) (node (lf 15906463941) (lf 109963377180726) (lf 15906463941) (lf 15906463941)) (node (lf 136904835670185) (lf 114358336749576) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 13490266249) (lf 3162479) (lf 882802288551723056) (lf 13490266249)) (node (lf 11216124835161333661736) (lf 819747494782369820) (lf 11216124835161333661736) (lf 11216124835161333661736)) (node (lf 102762974726246480931749908) (lf 9150485886046581620800) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 1974385) (lf 129754989428748) (lf 1974385) (lf 1974385))) (node (node (lf 116558434312338) (lf 819741998096760862) (lf 13154877508) (lf 116558434312338)) (node (lf 3825541145) (lf 8264898036627138740254) (lf 3825541145) (lf 3825541145)) (node (lf 1007643) (lf 1004410478975811604) (lf 1007643) (lf 1007643)) (node (lf 8523817079) (lf 7674647256766074994708) (lf 8523817079) (lf 8523817079))) (node (node (lf 87421577519247) (lf 900825489529700416) (lf 87421577519247) (lf 87421577519247)) (node (lf 106115489988768) (lf 139649252048936) (lf 106115489988768) (lf 106115489988768)) (node (lf 1925315) (lf 16376389748) (lf 1925315) (lf 1925315)) (node (lf 1139544861982818492) (lf 12617777208) (lf 1139544861982818492) (lf 1139544861982818492)))) (node (node (node (lf 2483101701) (lf 3506497) (lf 12617826342) (lf 2483101701)) (node (lf 1044931881915957412) (lf 136349643374616) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 100949364644900102929465358) (lf 123158724870216) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 15906726059) (lf 90170691190796) (lf 15906726059) (lf 15906726059))) (node (node (lf 1206988891270258698) (lf 3539321) (lf 8707800048277673082928) (lf 1206988891270258698)) (node (lf 1466419) (lf 13422362652) (lf 1466419) (lf 1466419)) (node (lf 974931) (lf 9371954901322555981888) (lf 974931) (lf 974931)) (node (lf 132507192107241) (lf 9529917454) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 12282159251) (lf 864783498371137576) (lf 8781695128555888640080) (lf 12282159251)) (node (lf 12819259563) (lf 136350046027806) (lf 12819259563) (lf 12819259563)) (node (lf 9224371956932425629850) (lf 122606552809508) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 2039929) (lf 9002947938064399990804) (lf 2039929) (lf 2039929))) (node (node (lf 1008911880453079192) (lf 1008922875703066708) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 15369674949) (lf 8265042157312772997160) (lf 15369674949) (lf 15369674949)) (node (lf 15906709733) (lf 9002677715489687502856) (lf 15906709733) (lf 15906709733)) (node (lf 3252619) (lf 15570567272) (lf 3252619) (lf 3252619)))) (node (node (node (lf 1006706695) (lf 3391829) (lf 8560090984400371990570) (lf 1006706695)) (node (lf 26941055131685) (lf 7822320290746845429784) (lf 26941055131685) (lf 26941055131685)) (node (lf 62128917192777) (lf 131956428636256) (lf 62128917192777) (lf 62128917192777)) (node (lf 16980484331) (lf 1062939679260966924) (lf 16980484331) (lf 16980484331))) (node (node (lf 14026924169) (lf 878288798956634136) (lf 104465550524466) (lf 14026924169)) (node (lf 1387172460663029780) (lf 1008911876090232860) (lf 1387172460663029780) (lf 1387172460663029780)) (node (lf 2023623) (lf 9371954912317672259668) (lf 2023623) (lf 2023623)) (node (lf 16577896691) (lf 1071944682177413140) (lf 16577896691) (lf 16577896691))) (node (node (lf 88520954912905) (lf 13423370312) (lf 88520954912905) (lf 88520954912905)) (node (lf 1564735) (lf 9371810767442782191646) (lf 1564735) (lf 1564735)) (node (lf 1040479) (lf 116010288349232) (lf 1040479) (lf 1040479)) (node (lf 2056315) (lf 1044925284241702948) (lf 2056315) (lf 2056315))) (node (node (lf 8412490009117514285188) (lf 1135043458626453624) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 40136939708425) (lf 105564659515436) (lf 40136939708425) (lf 40136939708425)) (node (lf 16040927463) (lf 8781388844198808289288) (lf 16040927463) (lf 16040927463)) (node (lf 3211535) (lf 8707628904894762926116) (lf 3211535) (lf 3211535)))) (node (node (node (lf 40134926082057) (lf 3514795) (lf 114360618450986) (lf 40134926082057)) (node (lf 103915728511141) (lf 9298275989428408090648) (lf 103915728511141) (lf 103915728511141)) (node (lf 132506252353737) (lf 9298023804341949300790) (lf 132506252353737) (lf 132506252353737)) (node (lf 69826572574799) (lf 96760781733900) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 10403094675) (lf 109964249595932) (lf 1062957271447273528) (lf 10403094675)) (node (lf 1107986125593821334) (lf 1135023662652096540) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 14564368585) (lf 1004384089891045384) (lf 14564368585) (lf 14564368585)) (node (lf 8389566549) (lf 846770198366470164) (lf 8389566549) (lf 8389566549))) (node (node (lf 10671579275) (lf 17046986878) (lf 10671579275) (lf 10671579275)) (node (lf 1581121) (lf 9150666011339979096094) (lf 1581121) (lf 1581121)) (node (lf 1013431976446263456) (lf 122609506680912) (lf 1013431976446263456) (lf 1013431976446263456)) (node (lf 14020088513050675347548) (lf 1062942981286101034) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 1384489) (lf 6346391613663047041048) (lf 1384489) (lf 1384489)) (node (lf 128106595131529) (lf 8855337969871575646252) (lf 128106595131529) (lf 128106595131529)) (node (lf 108807751488355205487820840) (lf 8560090965708674318344) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (node (lf 3359007) (lf 103365099323428) (lf 3359007) (lf 3359007))))) (node (node (node (node (lf 1204359) (lf 3178801) (lf 130852890460196) (lf 1204359)) (node (lf 57728185999369) (lf 7600833261072361553944) (lf 57728185999369) (lf 57728185999369)) (node (lf 1062970472298791108) (lf 131953610063926) (lf 1062970472298791108) (lf 1062970472298791108)) (node (lf 9150634525732254580904) (lf 134149546344456) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 1006739467) (lf 3375473) (lf 1098975073886732336) (lf 1006739467)) (node (lf 11216124835161333661736) (lf 954855485616750620) (lf 11216124835161333661736) (lf 11216124835161333661736)) (node (lf 134705007206549) (lf 8855365002464456196160) (lf 134705007206549) (lf 134705007206549)) (node (lf 62129856913489) (lf 13153894412) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 1677910035) (lf 954852741804097566) (lf 15839232108) (lf 1677910035)) (node (lf 66524816023593) (lf 9371702681051725103134) (lf 66524816023593) (lf 66524816023593)) (node (lf 1810635) (lf 14161182740) (lf 1810635) (lf 1810635)) (node (lf 8523800631) (lf 103364025581588) (lf 8523800631) (lf 8523800631))) (node (node (lf 8191210140627843072142) (lf 1008911880586788928) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 1630403) (lf 7822239234749645635624) (lf 1630403) (lf 1630403)) (node (lf 8929278100447367282850) (lf 792708304429219848) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 14093884496544365527102) (lf 134151156957240) (lf 14093884496544365527102) (lf 14093884496544365527102)))) (node (node (node (lf 4630618117) (lf 3195205) (lf 129753513033766) (lf 4630618117)) (node (lf 1044931881915941000) (lf 7600878297068635340824) (lf 1044931881915941000) (lf 1044931881915941000)) (node (lf 131405666967695) (lf 139651399532616) (lf 131405666967695) (lf 131405666967695)) (node (lf 15772246187) (lf 10737877004) (lf 15772246187) (lf 15772246187))) (node (node (lf 43432789794823) (lf 3391869) (lf 8781695110963702595632) (lf 43432789794823)) (node (lf 1089971177395601554) (lf 16107044892) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 974871) (lf 9298276011418640646208) (lf 974871) (lf 974871)) (node (lf 132507192074417) (lf 104463134605326) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 6715326495144419672198) (lf 1080956280485314600) (lf 130855843250256) (lf 6715326495144419672198)) (node (lf 16845889707) (lf 7379517371482252951582) (lf 16845889707) (lf 16845889707)) (node (lf 6510321693) (lf 1062972118612672548) (lf 6510321693) (lf 6510321693)) (node (lf 13872496543863466033208) (lf 127553281785876) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 1351843) (lf 1135023667417153620) (lf 1351843) (lf 1351843)) (node (lf 1630279) (lf 8265069178910537269288) (lf 1630279) (lf 1630279)) (node (lf 16443613413) (lf 792721504474628104) (lf 16443613413) (lf 16443613413)) (node (lf 3547567) (lf 16375873652) (lf 3547567) (lf 3547567)))) (node (node (node (lf 9597689991) (lf 3359063) (lf 1062942977796014122) (lf 9597689991)) (node (lf 59926403964965) (lf 8855364980474223640600) (lf 59926403964965) (lf 59926403964965)) (node (lf 15101206735) (lf 136355548954736) (lf 15101206735) (lf 15101206735)) (node (lf 16175177957) (lf 103365233393676) (lf 16175177957) (lf 16175177957))) (node (node (lf 11879587977) (lf 900827138058944536) (lf 8781695112063214223410) (lf 11879587977)) (node (lf 34638441930791) (lf 1144019866924613660) (lf 34638441930791) (lf 34638441930791)) (node (lf 1777753) (lf 9298276022413756923988) (lf 1777753) (lf 1777753)) (node (lf 16846315699) (lf 6493992585651732906004) (lf 16846315699) (lf 16846315699))) (node (node (lf 7969714099905612644488) (lf 14228676692) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 69823216672799) (lf 9150485867354883948574) (lf 69823216672799) (lf 69823216672799)) (node (lf 2089183) (lf 1044957720908464176) (lf 2089183) (lf 2089183)) (node (lf 8523833451) (lf 765703206855852070) (lf 8523833451) (lf 8523833451))) (node (node (lf 10846928731713944436742) (lf 756688302966538264) (lf 10846928731713944436742) (lf 10846928731713944436742)) (node (lf 48933166948361) (lf 123156845821996) (lf 48933166948361) (lf 48933166948361)) (node (lf 16577847527) (lf 8560036922513145774088) (lf 16577847527) (lf 16577847527)) (node (lf 3391763) (lf 792723698129174564) (lf 3391763) (lf 3391763)))) (node (node (node (lf 79791760605869319544422404) (lf 3260771) (lf 129753781469226) (lf 79791760605869319544422404)) (node (lf 846773498580123812) (lf 10603446300) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 696403) (lf 9298086854736732602422) (lf 696403) (lf 696403)) (node (lf 140203907735787) (lf 1062946276330831884) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 1220629) (lf 116561319460892) (lf 13959299128) (lf 1220629)) (node (lf 3825655849) (lf 1135030259721961500) (lf 3825655849) (lf 3825655849)) (node (lf 16711950553) (lf 122604673761288) (lf 16711950553) (lf 16711950553)) (node (lf 139104664576213) (lf 9002776801278559600660) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 1279038238836817932) (lf 900827140072210486) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 175926223028272) (lf 9372062969021915398174) (lf 175926223028272) (lf 175926223028272)) (node (lf 843843) (lf 1728700) (lf 843843) (lf 843843)) (node (lf 1711436585663037532) (lf 103365905481776) (lf 1711436585663037532) (lf 1711436585663037532))) (node (node (lf 57727112241189) (lf 7379409281792660979736) (lf 57727112241189) (lf 57727112241189)) (node (lf 8560226109437932765320) (lf 8855392013067104190508) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 108807751488355205353373736) (lf 103363220275208) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (node (lf 3522847) (lf 1062939679261130788) (lf 3522847) (lf 3522847))))) (node (node (node (node (lf 1335435) (lf 3391797) (lf 792724797640802342) (lf 1335435)) (node (lf 97318121824393) (lf 9371720692151699734552) (lf 97318121824393) (lf 97318121824393)) (node (lf 129757137682628) (lf 109964048269376) (lf 129757137682628) (lf 129757137682628)) (node (lf 8255283307) (lf 765693303332175884) (lf 8255283307) (lf 8255283307))) (node (node (lf 11476787339) (lf 3252619) (lf 1044938479454978096) (lf 11476787339)) (node (lf 12953460909) (lf 1134999473395925020) (lf 12953460909) (lf 12953460909)) (node (lf 9003002018649834406036) (lf 8265096213702441074752) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 62129722695729) (lf 15972810764) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 2080563219) (lf 1116999920575774750) (lf 114361960628286) (lf 2080563219)) (node (lf 12819341483) (lf 9371720695450234617886) (lf 12819341483) (lf 12819341483)) (node (lf 2056415) (lf 14966587448) (lf 2056415) (lf 2056415)) (node (lf 16712130791) (lf 1098959680723943444) (lf 16712130791) (lf 16712130791))) (node (node (lf 123705863954585) (lf 1135014321366990912) (lf 123705863954585) (lf 123705863954585)) (node (lf 11953940559313576148996) (lf 9371765736944066543656) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 7047258181) (lf 882780298318807048) (lf 7047258181) (lf 7047258181)) (node (lf 140204310388927) (lf 134153036365940) (lf 140204310388927) (lf 140204310388927)))) (node (node (node (lf 10000343173) (lf 3457353) (lf 846773498377797674) (lf 10000343173)) (node (lf 10994736873683535806474) (lf 9371765728147973521432) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 8191291231262545068174) (lf 136353267253326) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 13429788193594314408036) (lf 129753110380556) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 10671480971) (lf 3539325) (lf 129754184122416) (lf 10671480971)) (node (lf 3422855189) (lf 864791188308672540) (lf 3422855189) (lf 3422855189)) (node (lf 1777863) (lf 9298167929425630068808) (lf 1777863) (lf 1777863)) (node (lf 132507057660081) (lf 765699907515662356) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 10330428896601853558792) (lf 12214255651) (lf 130857453863016) (lf 10330428896601853558792)) (node (lf 1126004373065121946) (lf 9297978755151535980574) (lf 1126004373065121946) (lf 1126004373065121946)) (node (lf 15101305045) (lf 122606687027238) (lf 15101305045) (lf 15101305045)) (node (lf 136905775554793) (lf 130851816718356) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 1351717) (lf 1080987063388209219) (lf 1351717) (lf 1351717)) (node (lf 13490512007) (lf 8855446054063609479208) (lf 13490512007) (lf 13490512007)) (node (lf 16443547813) (lf 1062937482117349384) (lf 16443547813) (lf 16443547813)) (node (lf 3293449) (lf 8560036937906308562980) (lf 3293449) (lf 3293449)))) (node (node (node (lf 10134610055) (lf 3359067) (lf 936852087995236394) (lf 10134610055)) (node (lf 59926672416781) (lf 9298113859841822457880) (lf 59926672416781) (lf 59926672416781)) (node (lf 15101206735) (lf 139654620758136) (lf 15101206735) (lf 15101206735)) (node (lf 16175177901) (lf 801734195516096524) (lf 16175177901) (lf 16175177901))) (node (node (lf 96767761825928) (lf 1144021517937393688) (lf 130853829984306) (lf 96767761825928)) (node (lf 93696104730989123407757334) (lf 1080973869248479260) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 5973385241) (lf 9298240000213807661152) (lf 5973385241) (lf 5973385241)) (node (lf 68727329415253) (lf 7674584206371291693076) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 972865490711117960) (lf 16107462768) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 106115691372703) (lf 8855364983772758523934) (lf 106115691372703) (lf 106115691372703)) (node (lf 12986944728738600517712) (lf 1062972119552196658) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 2072827) (lf 1044926383753330726) (lf 2072827) (lf 2072827))) (node (node (lf 100616656707719) (lf 864774695634042904) (lf 100616656707719) (lf 100616656707719)) (node (lf 99135164195684672269221896) (lf 139649520484396) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 15503777959) (lf 765686707202113544) (lf 15503777959) (lf 15503777959)) (node (lf 3490073) (lf 8707655926492527198244) (lf 3490073) (lf 3490073)))) (node (node (node (lf 11342520455) (lf 3228009) (lf 846774598292095024) (lf 11342520455)) (node (lf 1062952877763674276) (lf 927828389891653660) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 1990867) (lf 9298167919530025418806) (lf 1990867) (lf 1990867)) (node (lf 140203773485263) (lf 1044932977064558604) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 46731190542357) (lf 138551552344092) (lf 1071986461069115448) (lf 46731190542357)) (node (lf 35737953558553) (lf 1135043453861691420) (lf 35737953558553) (lf 35737953558553)) (node (lf 16711884953) (lf 122606552645644) (lf 16711884953) (lf 16711884953)) (node (lf 139104664461525) (lf 846773496901402644) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 1279072873654419468) (lf 1080971125167358006) (lf 1279072873654419468) (lf 1279072873654419468)) (node (lf 106115691421857) (lf 100066832859176) (lf 106115691421857) (lf 106115691421857)) (node (lf 1990885) (lf 14966833214) (lf 1990885) (lf 1990885)) (node (lf 139104664527037) (lf 1098975076840013872) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 31338833174537) (lf 9297870665461944008728) (lf 31338833174537) (lf 31338833174537)) (node (lf 1663051) (lf 9298167914032467279916) (lf 1663051) (lf 1663051)) (node (lf 136904835915945) (lf 9127264264) (lf 136904835915945) (lf 136904835915945)) (node (lf 3309861) (lf 936852087592583204) (lf 3309861) (lf 3309861)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3309863) (lf 8707718976887310499876) (lf 77978150488493595035746308)) (node (lf 57727649128485) (lf 7379454317788934766616) (lf 57727649128485) (lf 57727649128485)) (node (lf 13893197963) (lf 9372062976718496792620) (lf 13893197963) (lf 13893197963)) (node (lf 136905372803273) (lf 12617580552) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 92919001325701) (lf 3244397) (lf 9002812845468741419056) (lf 92919001325701)) (node (lf 62126769446957) (lf 1134993975837704220) (lf 62126769446957) (lf 62126769446957)) (node (lf 102762089264516544363790356) (lf 7822320312737077985344) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 1144046262788374734) (lf 107764756545548) (lf 1144046262788374734) (lf 1144046262788374734))) (node (node (lf 117108257235077) (lf 13087522846) (lf 12752224318) (lf 117108257235077)) (node (lf 4362543145) (lf 7084306415907579953182) (lf 4362543145) (lf 4362543145)) (node (lf 1007699) (lf 1728524) (lf 1007699) (lf 1007699)) (node (lf 1135041812513980628) (lf 9002803822876323872788) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 10551960982613777367054) (lf 1144014371850010678) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 106115624304800) (lf 131952670539816) (lf 106115624304800) (lf 106115624304800)) (node (lf 1892547) (lf 15972810835) (lf 1892547) (lf 1892547)) (node (lf 1139548161054572732) (lf 1062947379332612146) (lf 1139548161054572732) (lf 1139548161054572732)))) (node (node (node (lf 1089541) (lf 3375425) (lf 11140530214) (lf 1089541)) (node (lf 128104447385737) (lf 116558433779736) (lf 128104447385737) (lf 128104447385737)) (node (lf 43435743043599) (lf 136352327729216) (lf 43435743043599) (lf 43435743043599)) (node (lf 16040960235) (lf 1044916484389896204) (lf 16040960235) (lf 16040960235))) (node (node (lf 9887652997285959254020) (lf 3449251) (lf 8707746005082144538672) (lf 9887652997285959254020)) (node (lf 16174686377) (lf 1144008871808172060) (lf 16174686377) (lf 16174686377)) (node (lf 729159) (lf 8855446067257749012544) (lf 729159) (lf 729159)) (node (lf 13577312605488510795824) (lf 93468018163726) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 10268893319) (lf 11275624488) (lf 130855037943876) (lf 10268893319)) (node (lf 16845873331) (lf 116558836432926) (lf 16845873331) (lf 16845873331)) (node (lf 2056395) (lf 1004393987374891044) (lf 2056395) (lf 2056395)) (node (lf 17114783927) (lf 9002866873271107174420) (lf 17114783927) (lf 17114783927))) (node (node (lf 15100813465) (lf 1135017070347386952) (lf 15100813465) (lf 15100813465)) (node (lf 13490495621) (lf 9150449844055423057960) (lf 13490495621) (lf 13490495621)) (node (lf 7852564549) (lf 6567707497755597504520) (lf 7852564549) (lf 7852564549)) (node (lf 9408965512754617893054) (lf 13959954512) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 13221798021) (lf 3490127) (lf 96768432144426) (lf 13221798021)) (node (lf 15771984011) (lf 9298023787849274884120) (lf 15771984011) (lf 15771984011)) (node (lf 53331750412361) (lf 136353669906516) (lf 53331750412361) (lf 53331750412361)) (node (lf 139104396091627) (lf 90163711868940) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 927828394254614662) (lf 3473791) (lf 1098976173398360114) (lf 927828394254614662)) (node (lf 7852204053) (lf 900825483422728220) (lf 7852204053) (lf 7852204053)) (node (lf 1728663) (lf 9371954909019137376334) (lf 1728663) (lf 1728663)) (node (lf 1085498367919390896) (lf 936836693356052500) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 10330573028832560971784) (lf 12886237248) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 16980091053) (lf 8855301933377975222302) (lf 16980091053) (lf 16980091053)) (node (lf 2072797) (lf 14161362986) (lf 2072797) (lf 2072797)) (node (lf 1121531563521933528) (lf 90170691354660) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 125905424130181) (lf 1144037463741677664) (lf 125905424130181) (lf 125905424130181)) (node (lf 1646665) (lf 9298275998224501112872) (lf 1646665) (lf 1646665)) (node (lf 7449927719) (lf 846766899026231304) (lf 7449927719) (lf 7449927719)) (node (lf 3293453) (lf 765702100364902436) (lf 3293453) (lf 3293453)))) (node (node (node (lf 7305658333200028598407) (lf 3440993) (lf 104465013653546) (lf 7305658333200028598407)) (node (lf 103915460059301) (lf 9371954879332323426328) (lf 103915460059301) (lf 103915460059301)) (node (lf 16175079633) (lf 8265006136212335362102) (lf 16175079633) (lf 16175079633)) (node (lf 9298240007368016167084) (lf 1098971775351734284) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 3422724115) (lf 107214597963804) (lf 134153036005432) (lf 3422724115)) (node (lf 855784546461073558) (lf 1008922871206674460) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 5973286937) (lf 9298276037806919712880) (lf 5973286937) (lf 5973286937)) (node (lf 8121131093) (lf 6494019607249497178132) (lf 8121131093) (lf 8121131093))) (node (node (lf 2080595987) (lf 16912449571) (lf 2080595987) (lf 2080595987)) (node (lf 17114325151) (lf 9150593953745941037086) (lf 17114325151) (lf 17114325151)) (node (lf 8302034753247350751392) (lf 127558314950712) (lf 8302034753247350751392) (lf 8302034753247350751392)) (node (lf 2056427) (lf 103365502828586) (lf 2056427) (lf 2056427))) (node (node (lf 1035920284480454790) (lf 1134990677302804504) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 128107132035269) (lf 9297978762848117375020) (lf 128107132035269) (lf 128107132035269)) (node (lf 62129453998121) (lf 8560081958509419560968) (lf 62129453998121) (lf 62129453998121)) (node (lf 3473693) (lf 8707664933691781955620) (lf 3473693) (lf 3473693))))) (node (node (node (node (lf 1335429) (lf 3244331) (lf 127554355527716) (lf 1335429)) (node (lf 31339370061833) (lf 94568200896536) (lf 31339370061833) (lf 31339370061833)) (node (lf 15906513093) (lf 113261912113206) (lf 15906513093) (lf 15906513093)) (node (lf 9150666052579048063176) (lf 8781695088973470040072) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 110512261243017) (lf 3244399) (lf 1044931877552980016) (lf 110512261243017)) (node (lf 1369155862660481064) (lf 864783491727163420) (lf 1369155862660481064) (lf 1369155862660481064)) (node (lf 134704738771141) (lf 9371846814931498893376) (lf 134704738771141) (lf 134704738771141)) (node (lf 62129856946281) (lf 130854501072908) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 116558232961156) (lf 878301993499017246) (lf 1044949475376562256) (lf 116558232961156)) (node (lf 8120639529) (lf 8855193846986918133790) (lf 8120639529) (lf 8120639529)) (node (lf 104576584825608356753915930) (lf 1044957719029415956) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 8121147447) (lf 8707664924895688933396) (lf 8121147447) (lf 8121147447))) (node (node (lf 8191075032088930599054) (lf 900827140743299136) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 565315) (lf 7084369471799921393704) (lf 565315) (lf 565315)) (node (lf 1925283) (lf 666607512983797768) (lf 1925283) (lf 1925283)) (node (lf 2089087) (lf 114359947362360) (lf 2089087) (lf 2089087)))) (node (node (node (lf 4630585349) (lf 3522881) (lf 104464745218086) (lf 4630585349)) (node (lf 8560081976655523119240) (lf 138548666662936) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 100949364644900102929432590) (lf 131954818023496) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 16846282987) (lf 91270202834956) (lf 16846282987) (lf 16846282987))) (node (node (lf 9887652997285959254020) (lf 3187075) (lf 8781587024572645507120) (lf 9887652997285959254020)) (node (lf 12282388627) (lf 13825064988) (lf 12282388627) (lf 12282388627)) (node (lf 778263) (lf 9150666030031676768320) (lf 778263) (lf 778263)) (node (lf 132507192107217) (lf 1044938477173276686) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 10671546503) (lf 900827139132686376) (lf 127557308317776) (lf 10671546503)) (node (lf 12819259547) (lf 138549069316126) (lf 12819259547) (lf 12819259547)) (node (lf 1810525) (lf 116011094540324) (lf 1810525) (lf 1810525)) (node (lf 66528306077753) (lf 114359142055956) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 303139) (lf 1008922871206674499) (lf 303139) (lf 303139)) (node (lf 14295801989) (lf 9150485872852442087464) (lf 14295801989) (lf 14295801989)) (node (lf 16443580645) (lf 81372987424776) (lf 16443580645) (lf 16443580645)) (node (lf 3293443) (lf 1071986464424575084) (lf 3293443) (lf 3293443)))) (node (node (node (lf 2617319431) (lf 3424597) (lf 8707664936990316838954) (lf 2617319431)) (node (lf 26941055131661) (lf 8855337958876459368472) (lf 26941055131661) (lf 26941055131661)) (node (lf 1513262256791076936) (lf 136354475212896) (lf 1513262256791076936) (lf 1513262256791076936)) (node (lf 139104127639725) (lf 1098968476816801804) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 11879587983) (lf 13087473688) (lf 8707746006181656166450) (lf 11879587983)) (node (lf 1387172460662915092) (lf 1080969471201902620) (lf 1387172460662915092) (lf 1387172460662915092)) (node (lf 1630359) (lf 9150666041026793046100) (lf 1630359) (lf 1630359)) (node (lf 16846332147) (lf 1098966279941685268) (lf 16846332147) (lf 16846332147))) (node (node (lf 119307817394325) (lf 13826023502) (lf 119307817394325) (lf 119307817394325)) (node (lf 35738356211743) (lf 7600959365160463040542) (lf 35738356211743) (lf 35738356211743)) (node (lf 778271) (lf 122607358115888) (lf 778271) (lf 778271)) (node (lf 8523849851) (lf 1062939682751217700) (lf 8523849851) (lf 8523849851))) (node (node (lf 1026913085091496068) (lf 1144050655733727352) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 57729259986953) (lf 109962706092076) (lf 57729259986953) (lf 57729259986953)) (node (lf 16577798375) (lf 90169080578056) (lf 16577798375) (lf 16577798375)) (node (lf 3244303) (lf 9002776810074652622884) (lf 3244303) (lf 3244303)))) (node (node (node (lf 9740061028098481635332) (lf 3539297) (lf 8707908131370195288106) (lf 9740061028098481635332)) (node (lf 130304007577765) (lf 9372062965723380514840) (lf 130304007577765) (lf 130304007577765)) (node (lf 15101206729) (lf 9371810780636921724982) (lf 15101206729) (lf 15101206729)) (node (lf 69826438324303) (lf 103365904564236) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 12013707411) (lf 116553869975580) (lf 13153894456) (lf 12013707411)) (node (lf 1107989974220062870) (lf 1144030862041055260) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 16711885013) (lf 1004392885984198664) (lf 16711885013) (lf 16711885013)) (node (lf 7852564565) (lf 7231889370199221420052) (lf 7852564565) (lf 7852564565))) (node (node (lf 1302683) (lf 17047249022) (lf 1302683) (lf 1302683)) (node (lf 35738356228145) (lf 9298239963929923944478) (lf 35738356228145) (lf 35738356228145)) (node (lf 843877) (lf 129757338894444) (lf 843877) (lf 843877)) (node (lf 1711436586065756268) (lf 1098971778305130538) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 26940786663461) (lf 86871619387416) (lf 26940786663461) (lf 26940786663461)) (node (lf 128107132035209) (lf 9150485875051465343020) (lf 128107132035209) (lf 128107132035209)) (node (lf 108807456308923179341512744) (lf 8707664918298619166728) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3408159) (lf 855774093315080228) (lf 3408159) (lf 3408159))))) (node (node (node (node (lf 1335431) (lf 3211569) (lf 134151425392676) (lf 1335431)) (node (lf 97318121824421) (lf 7822194189957278826520) (lf 97318121824421) (lf 97318121824421)) (node (lf 120960239354052) (lf 136351656640566) (lf 120960239354052) (lf 120960239354052)) (node (lf 9150666052579047833768) (lf 103363622584332) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 2885787659) (lf 3457393) (lf 11811618864) (lf 2885787659)) (node (lf 106114751766697) (lf 1008898681950502940) (lf 106114751766697) (lf 106114751766697)) (node (lf 134704470204565) (lf 9150512907644345892928) (lf 134704470204565) (lf 134704470204565)) (node (lf 62129856913457) (lf 13959299084) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 2080579607) (lf 954870333990141982) (lf 15973449838) (lf 2080579607)) (node (lf 66524816023577) (lf 94568603549726) (lf 66524816023577) (lf 66524816023577)) (node (lf 2056413) (lf 14966489108) (lf 2056413) (lf 2056413)) (node (lf 113039213253971786519593014) (lf 936830091722686484) (lf 113039213253971786519593014) (lf 113039213253971786519593014))) (node (node (lf 8191210140077751713934) (lf 1008913531800387648) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 1663171) (lf 8264961092519480180776) (lf 1663171) (lf 1663171)) (node (lf 1876069) (lf 801715503818178568) (lf 1876069) (lf 1876069)) (node (lf 14093884494345342271550) (lf 1310776) (lf 14093884494345342271550) (lf 14093884494345342271550)))) (node (node (node (lf 2483200005) (lf 3227973) (lf 134151559610406) (lf 2483200005)) (node (lf 1400875) (lf 8264961083723387158552) (lf 1400875) (lf 1400875)) (node (lf 131405532717199) (lf 116562057658446) (lf 131405532717199) (lf 131405532717199)) (node (lf 9224444023324234301610) (lf 12617777164) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 1215988393071165446) (lf 3416479) (lf 127555160834096) (lf 1215988393071165446)) (node (lf 3825623077) (lf 16643981340) (lf 3825623077) (lf 3825623077)) (node (lf 103367511432038938879508502) (lf 9372062987713613070400) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 132507191877809) (lf 129751902421006) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 1253401) (lf 1080971124227833896) (lf 134154378182736) (lf 1253401)) (node (lf 855787295240175770) (lf 7822239229252087496734) (lf 855787295240175770) (lf 855787295240175770)) (node (lf 8389369941) (lf 14161313828) (lf 8389369941) (lf 8389369941)) (node (lf 113643491687329514818043960) (lf 8781713109969049321492) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 1368227) (lf 1144030864524427348) (lf 1368227) (lf 1368227)) (node (lf 5302198343) (lf 8855364989270316662824) (lf 5302198343) (lf 5302198343)) (node (lf 15906676933) (lf 87970057486344) (lf 15906676933) (lf 15906676933)) (node (lf 3178761) (lf 6494001601647080685604) (lf 3178761) (lf 3178761)))) (node (node (node (lf 10134560903) (lf 3408215) (lf 1098971775351849002) (lf 10134560903)) (node (lf 59926403964941) (lf 9371873814539030609944) (lf 59926403964941) (lf 59926403964941)) (node (lf 16174948559) (lf 138554572243056) (lf 16174948559) (lf 16174948559)) (node (lf 132507057823917) (lf 1044926379994693644) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 14027071625) (lf 954870333587488792) (lf 8781713126461723738162) (lf 14027071625)) (node (lf 34638307680279) (lf 927851479636181020) (lf 34638307680279) (lf 34638307680279)) (node (lf 6510288981) (lf 9372062998708729348180) (lf 6510288981) (lf 6510288981)) (node (lf 9224480056519836713138) (lf 6567779561946705330196) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 972865490711134356) (lf 15033720928) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 12953575607) (lf 9298059819944828796958) (lf 12953575607) (lf 12953575607)) (node (lf 1826975) (lf 14161412144) (lf 1826975) (lf 1826975)) (node (lf 17114833147) (lf 792724804620124198) (lf 17114833147) (lf 17114833147))) (node (node (lf 10847144912192706764834) (lf 774702701744455704) (lf 10847144912192706764834) (lf 10847144912192706764834)) (node (lf 57729259970569) (lf 131952938975276) (lf 57729259970569) (lf 57729259970569)) (node (lf 16040911047) (lf 8781397851398063046664) (lf 16040911047) (lf 16040911047)) (node (lf 3375385) (lf 846773497975144484) (lf 3375385) (lf 3375385)))) (node (node (node (lf 9740205152083657170950) (lf 3309923) (lf 130853293113386) (lf 9740205152083657170950)) (node (lf 8707709976289488486564) (lf 819741997224149020) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 679955) (lf 9371873831031705026614) (lf 679955) (lf 679955)) (node (lf 140203907735783) (lf 1098975073886666764) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 46730922074131) (lf 123158389325852) (lf 1062977062656868408) (lf 46730922074131)) (node (lf 3825655833) (lf 1144037459110920220) (lf 3825655833) (lf 3825655833)) (node (lf 15101272217) (lf 1044957718224109576) (lf 15101272217) (lf 15101272217)) (node (lf 139104933028069) (lf 93468420816916) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 1279072873654468628) (lf 927841589735833654) (lf 1279072873654468628) (lf 1279072873654468628)) (node (lf 1441187619047669808) (lf 9372080983420424912926) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 106994141370981130044981282) (lf 1540191) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 139105067245757) (lf 1044931881311469616) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 31339370061863) (lf 8264852997332330070040) (lf 31339370061863) (lf 31339370061863)) (node (lf 8560262138234951729288) (lf 9150539918246993887276) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 136905372803303) (lf 1044909887320424456) (lf 136905372803303) (lf 136905372803303)) (node (lf 3178789) (lf 1098968476816965668) (lf 3178789) (lf 3178789))))) (node (node (node (node (lf 1597579) (lf 3522869) (lf 8560081975002093977638) (lf 1597579)) (node (lf 128104984289447) (lf 100065759117336) (lf 128104984289447) (lf 128104984289447)) (node (lf 129757137731780) (lf 113262583201856) (lf 129757137731780) (lf 129757137731780)) (node (lf 7315742795) (lf 792714901499052044) (lf 7315742795) (lf 7315742795))) (node (node (lf 13624270987) (lf 3277175) (lf 1062952877964492848) (lf 13624270987)) (node (lf 132504104607917) (lf 1144006672784883740) (lf 132504104607917) (lf 132504104607917)) (node (lf 9002984002601856041108) (lf 8855392024062220468288) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 62129722499121) (lf 16375513100) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 2080563207) (lf 1134996726899245086) (lf 129755123646526) (lf 2080563207)) (node (lf 12819341467) (lf 100066161770526) (lf 12819341467) (lf 12819341467)) (node (lf 1826971) (lf 130856850292846) (lf 1826971) (lf 1826971)) (node (lf 16712130743) (lf 9932570644) (lf 16712130743) (lf 16712130743))) (node (node (lf 12953329823) (lf 1144019869408149568) (lf 12953329823) (lf 12953329823)) (node (lf 97926681115941660810297348) (lf 7379562412976084877352) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7047258149) (lf 1044909887320064008) (lf 7047258149) (lf 7047258149)) (node (lf 1148555360443678942) (lf 1540256) (lf 1148555360443678942) (lf 1148555360443678942)))) (node (node (node (lf 11074084997) (lf 3490121) (lf 7010555475006696325162) (lf 11074084997)) (node (lf 10994736873683535806474) (lf 7822284261949826400280) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 8781650092566125297806) (lf 138552290541646) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 13429734148749317144620) (lf 1310732) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 13892706443) (lf 3359103) (lf 130853695766576) (lf 13892706443)) (node (lf 7852154917) (lf 1008906378532012060) (lf 7852154917) (lf 7852154917)) (node (lf 2023641) (lf 9371954905720602493000) (lf 2023641) (lf 2023641)) (node (lf 132506789224625) (lf 792721505279934484) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 10330573011789929414664) (lf 12215148598) (lf 134155988795496) (lf 10330573011789929414664)) (node (lf 1126003272882405530) (lf 9371765731446508404766) (lf 1126003272882405530) (lf 1126003272882405530)) (node (lf 1843421) (lf 1044957720237375526) (lf 1843421) (lf 1843421)) (node (lf 136905641238745) (lf 134150351650836) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 3020234789) (lf 1080987068958376032) (lf 3020234789) (lf 3020234789)) (node (lf 15503843527) (lf 9150593959243499175976) (lf 15503843527) (lf 15503843527)) (node (lf 15369543845) (lf 10738532360) (lf 15369543845) (lf 15369543845)) (node (lf 3326217) (lf 8781397866791225835556) (lf 3326217) (lf 3326217)))) (node (node (node (lf 11208351879) (lf 3391835) (lf 1044938479052324906) (lf 11208351879)) (node (lf 59926403915789) (lf 9371900836136794882072) (lf 59926403915789) (lf 59926403915789)) (node (lf 16174948559) (lf 139654889193596) (lf 16174948559) (lf 16174948559)) (node (lf 16980484325) (lf 93462246801420) (lf 16980484325) (lf 16980484325))) (node (node (lf 114359947870344) (lf 107212987154460) (lf 134152364916786) (lf 114359947870344)) (node (lf 100617327796375) (lf 1117002666804314140) (lf 100617327796375) (lf 100617327796375)) (node (lf 6510288969) (lf 9372026976508780085344) (lf 6510288969) (lf 6510288969)) (node (lf 8389566579) (lf 8707601874500905631764) (lf 8389566579) (lf 8389566579))) (node (node (lf 1269787) (lf 16107044931) (lf 1269787) (lf 1269787)) (node (lf 140200686117047) (lf 9371873817837565493278) (lf 140200686117047) (lf 140200686117047)) (node (lf 1585320401457348696) (lf 14161428530) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 17114816755) (lf 1062940782262845478) (lf 17114816755) (lf 17114816755))) (node (node (lf 127005875314855) (lf 900803493189877784) (lf 127005875314855) (lf 127005875314855)) (node (lf 99135754527523827993837576) (lf 7379517379178834346028) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 9076870068535266164902) (lf 846770197561163784) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3522841) (lf 9002803831672416895012) (lf 3522841) (lf 3522841)))) (node (node (node (lf 92919001325703) (lf 3309929) (lf 7231925414389403238448) (lf 92919001325703)) (node (lf 1062952877965025444) (lf 954849988058529820) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 1728659) (lf 9371954895824997842998) (lf 1728659) (lf 1728659)) (node (lf 140203773452495) (lf 1062947375842476044) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 5704458261) (lf 139648916504604) (lf 1099008059235991608) (lf 5704458261)) (node (lf 66524816023607) (lf 1144050653250650140) (lf 66524816023607) (lf 66524816023607)) (node (lf 778333) (lf 122606955347980) (lf 778333) (lf 778333)) (node (lf 9298276040563618513108) (lf 7231916391796985692180) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 1302559) (lf 1116992774085738550) (lf 1302559) (lf 1302559)) (node (lf 106115691323553) (lf 105564391079976) (lf 106115691323553) (lf 106115691323553)) (node (lf 1876163) (lf 1071972723750453328) (lf 1876163) (lf 1876163)) (node (lf 139104664395965) (lf 11812470832) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 57728185999399) (lf 9371657641756916432920) (lf 57728185999399) (lf 57728185999399)) (node (lf 12175328513094792527882) (lf 9371954890327439704108) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 128108608430249) (lf 882808890184990728) (lf 128108608430249) (lf 128108608430249)) (node (lf 3326245) (lf 1044938478649671716) (lf 3326245) (lf 3326245)))))))
set_option maxRecDepth 524288 in
private def p38285 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xef426952658c0249923a5c5cd0b5a1d2a967c4ab0abd4b2e8659005056e43a237bc71b0aaa1bc437b875725954b3607e926b88ea49aa965c79f259319d433b8594a58f13f40ab52738a9a49ca962c8c110c549ce2af886311821fb445f9272a58713f493152918a9a4a4293ac53b24e94b0643687e902ed4afe0b680bd031d4ad618492b4a4ef137423a9276a57b453c95dc373257321ac95bc86d10594ad623a84dd022e03fc0a087d70fb2230445b87ed109a060c2828488a54b14c495252b389f2181c3a452b1a5424abe43192ad918222fa955c75d2553151c32c8788a54f153438a83510f254a9607f927ca547040c93f52a18a9a1c541aa8792a53f0d8c0989152a4eb0d4c93a5281a5021fa294ec6070d914a6e271855ea5331e4c94bc8bf11824a564138372a5270d4c2a792918a66492c93d88b5095222dc432855ea51f1c541a8927aa51b1544936528b87720fe2944c8470ee14a1e45b88b4a50b22e44278488a5072144940c86d11761dc2427c8a7109d49fe29c927d88ea135c2449171229d49ee2a6874f24961e4c93cc8b5116e230a93bc4890282213445b87d8a4eb15343a7924b116a22dc3f788c324e7060c25a8792a4e31d8c38d926f8aaa0d6c3d0526d89ea4962935c489109e229c3f28176a4d317343cf52678ee2157c423c8471169499638d85550bee16543b086750f3d498e0948156a4c311e437d91750b29497e37886f70b2949768b78176a4b722dc3f152598a8215a292bc73524ab21ac43688aaa4a70d3c8aa925186e6493e3f688c1104d4936094872705d5492e3a78770a49305848aa924782ee49163f6924391821f82920c12522a548fe204852ca47b13bc3a241c18076070291dc5430746126a91cc31709d20512400c073100222bc3db45db8bba176c26952378c661a0a91ac76324671c9c3d052318b1e160c02c81e6a45f06e41949181049148b645587dd90da1f72915c4cf07e548a62dd84970e11489e2d68610a44b16bc3085223851647243fc51e98ba647a2910c5d90d05487e27c84d2a347176431991a303d5487607e8a0ea43713440ac52198d7616b42e9821f0c21485e2dd8700a42b189c13e52138c4608f2908c5d3043e473a907c05d09a548362e68682847b026411e520b8a7a1272904c71f09f218343a35207813a09221d0c38f0741481640587f6a407471c3fb52018efa0d2a321c6210c8547fe2e78594a3fb0ef401251fb812e02ba8fcc38f09060e7a8fbc7f923920a328fac095014d47ce27684d2a3e316bc30951ef808a125c087474b8d5a184a3a1c743097e1d2a43ec89d10f947b63138666a3d705cc0b88024a3d3017c0f547c391621f0a8f3c5470f0d479640787ad2319478e2c586828f531ea400351e1900222bc8efc815051547762dc8666a3b746e414951d9871e169c24183a0a28f06d48a351d78826103429647df828a1ed63da87de8f1b149c20d47858f0a145c3c651d580ca134a8e9c5cd0c2547468e48884a32318840d99190a39f017c0f351cd8522472e3e191c99162205a445c015021d1ec63d8888aa38f22bc4005191812e464411f51c5836a011c2df81cea38716841c7803507421bb43214805910618fa3d6c7ad100947061ca80610872175c1e251bf8c4208ea315c6290c5614b28dec6270d0546ee14691b9900222bc40a51b78b2a00940f08595004a1ca48dac13305dd46ce0da85bd0da2074400682b4a3631b4438051af900646b6458880ca34b085c0da91ad039a15e42bd91a4a35b002400581e70b0609228d5c62d049146a640587c0a34f0e4c02385bf0765202e457880aa34b079c8d1c0130491107e26082ee8833107c28a8418a343101420d519f8c8602bc8cec8890f8f21843e3519b8f8a20de44e8836a33306d402385bf0399465e44387fb913a1fea8cac09d232718cc12451918c7e463e40588af110546360d9805103b1462e46087eca313173430751878a52105a894c6d10e092d565aa83d72251461602785c303b12dee5bd85e717dd2946646830914a1460e119822b0b66183a8c0c0a30a592d566fe872f1c29027e04f852c91532294453882a8c3318645848b550bca2d4a41ec8a9113220f28bfc55109e62c4623785668c33186458885e3161d18662f385e916d9185e30c85790c2d45f62a8847909d6134a8bdc1fb03de372a220c55109ea15a21f5c55308810f8e1f583e309a545e63198684a2ef1d9c3b2859487f705b401243f587f612f41fa51758c6218bc296517389f6056a8b8c8650beb22dc42645f38bea15bc2f9516f8fc6211e45b886486e30c2c1b847b38f66211a8b6c363182512be25a84af0f2545ae2a983b90802114c21e4441877211028b4c7630f45459e2a884610a7e15928b2c75d0f151a266e88de303fe379a343c6890b061a1a8b1c7ed11821f5a8b0c4fd02b514ae3c983398fe621b4464415d8c6a14b20a9c15d0982054a19bc3390a560cda8afc5c10c4619ca8aec12b02d6065a8adc5af0c1d45661858372a2af193432f8594a2ab153c0b084fe8c9f193c3308594a2a705bc0c8515189d20c1439a44ff869e452a252c475094a13fc244514f8a92135c298855ea29b453418482f718d5453652282f31471452e0908182a293163c2bd914780860742725c0ef056937260d781c09b3b3724019802d1b39372672580291b91) (ReplayFast.packedGroup 6 0x584983c54f260d4ece1838372a75f0cdc0b991938372464a9cdc11702814cf623c8545267921ae0b984050a59127616b8bcd16f205fc9cd81ad27664a742a7932f10d621b44558865116e1f8c18a84e10a6a05849d7847909e2127436c87350e1a2f729d9c54f265e218c46087ed27394ebe2a7932f10ca22dc42684e10a6a4ebc9d8c353274d4ebe7b98bf8a73b45545e5539b96f20c547cb449d8a8a12749a0c0f502ed452e2a7835522954a762aa9234a53708546e74f7388ea040c37384889baf133c0aa42d785ae3dcc58b485190da21426e6ce0f1b9a07d46eb48439182210a7b9cbcd16f20c1c7b951aba2ea17343404f73979a06842a08551265a2de49cb8f72828f06e48d5413d828e12ac09e42d785ae2c5a49dc741256e499216bc93b05ad2fa6286850302ed285607a810326162fca509c463083124ee5ea8b79179a0c1c2a4853512760d8c9c1929f0166208406880c5019e2fa41bc882d10da21ac9848561229e157c50a8447142e13549cc8a1297d314d42a48307272e283c5e884e301f64a6c980886310ca219c25988c1116e229c42187e30fb605dc0a3850b00da10c45e78669253924ee5e68b79060e1d7449d93af27364d042a48a1d273a2fa29d7c30726820d9c5ee53ad82824eae97e882a9277155c49d836717ba14d42a48b79060e0d341b9882d10da21ac2af84a9229e20a445b87e309fa4a64286817701ea2f4c985c4792615226625584a905b90b5e16b8bcd16f222645ea53a988ea136c08186e70a721222972c47925c948ee23c923a913322645ec4be5905e0de244cc549060e1384997886b10ce21b4453882d11561f6c1bc8821141e03ec9808147096a084c39c482183324a7a16bcbcd16f2226416b8bd485b70d441b942d7860e152416b8be5273a286a16bc549060e4cbc9d3886310d6219c460886d114e208445587db09c2152416d8bcb141e0b5c07d9300a74f152499792b922b122665e68557113224ee0cc924091332f641b3816f12762f7244bc899112d4e9626084d10e894e8e2a393a18cb21e0a9cfc71d0bee1d029cec0fb1b63046c98044998a9236c21d4c3a909310b6e5e58a0f0e1e0b6c39c539b8aaa1c6c3d051958e4e4654976539988f21be42a292e4a6171be4985539785122f5a9a0cbcb06a24d029cac4dd26651a2680f82150d114e4e435886d105a0de21bbc8c1104e22843eb83770e72084c0a25341a5b2283a49dc34d033204942ab893b031d36c69a0932e9277153438680c116f20c5449d8bd503c61384997886b10da20b445583770e7217a410981fb179e022c6d842db82360b6c1008144a2c7458c0c1539181fa05da928c54f24a122d639a82e985d222d29c7d28710514e3629d938b81f64c5496a8140a32b1d8c1b2816f232a4e0a295c54d0a554e2618880fb0dca4dce2749372a70f4d5439a52998a9a4a629c2c74f27014d8e23a80fd26c54e0e2ab813102de065a9c0c6e524cd4dfe200852ca6fb14a420e537b820a00929bcc6f50b294dde270914f0dce495a957c5490a661d3c95753758fda22fc0c1850d0f254d5e29b9356a6e705049168734a6e3040c29c86e724d50ba645b88a285cf0b9c26882e8a6df1fa443688baa6af1d3c386847509b61b8c9ab536d822e49da9b5c6e50ee114ae2958182a3931c9c99a480d901a47241455369825213c40ab53358aaa4cd29b3c5170a320cea9b2c47526c71b8c244529f8aae4a7a91ac36524694d8629d84e90dc64b32927c183249e0dda9afc4f125d14d7605980dca6b7022c8b953598aa24cb29abc489109a214445b886d1146230c45d87310f221a3c3b653558bea228a9a9c08300f600929a8c2a907194d3e3738734a69b1c3493d52678a9213842999266a6972304410534991461cd29a3d2ad11414d161db88559182215425b53438e421c942ca5341a5720dda99fc50d25414cf6278849ca6771b6439a53398aa211b42798564905f20c441748459132211299bc65908d6106a99ac7570f414cce07e8140a5f3153c1aa92f8a6631b9439a532f89c214d42af52af8f264abc2af532d88e615aa8cad19506794cae2ab836722a54ca627293278bc61ce2992c2c7027d156e26f844d0ab54c8e23e852ca643174c309531f8e3e1d1298ec74f25414c6e29f931988ce159298bc6012626165297ac34525e94c5607d8176a627191c3ad8782a62316cc0e5524382ee490c45f530d8aae4c3297cc74f25f2452a987c4c909a24c361ac9152a617151424e53098a6a4a6a967c827105a230443687ed10d64b3c0c1520b88f2482a983d29b022e21bc0c187f590621fd2982cf8d1f3a0b147a453038a7e11a42b353018a6a138c94d814125ff219c97ec8a70fb54bee38e87190b294be619c92a0a4a349440c152f78e9e4a5a97ac75d0f0d4bce25b87d711822152978c827105a230443687ed10d6060c282855ea52f0d4494b92a6a5b3153429a92d8a58b4b143f652ef886a1a123b0c7610ebe165295bc47d0ebe1b5a3f9c7f3256e0dd2976c5550ec60d9c3d352eb818a10f2974c4790a861272973c47909394b961d18498a5c711642008416a5c314cc2a4882710c622cc1ba85610d3e1dca96fc5ad0ccd3dce1558f72a5bb11e424c52db90da21aa96cc4e32576157a96bc17725ab496c3ec524782c2045c9238182a5a7458c0a052d1825e)) (q (ReplayFast.packedGroup 6 0x1e562a687948f2315343c847998a9a1e62218c54b086110be2a5842e8853152c214442d8a9610b240fc831103d1f5643687d48fd321b43f4483f90da20fa003c89d000d1eee44e87ba90af22c442b4835916220d23fcc8b10ff121c64588884896f229c25b4861914e2292420c8b7108103a645b80e8903b22dc40e450f9182143a412c8251125217e4128880909320944244839904a20e23e8c8610fa11ef643087bc8e2f224438b485b915e216a1ffc8af07fd1ea645787a890bb22bc44647cb915e1f2a38bc89f0e2d15de43a857690b721c42bb485990ee15da42bc8730aed143e42e850e9083217c28744b790b212da3eac85b096d1eae42b84b687ff21041ff40e98faa03a2003c7ab000d4fde2e181db8362076a2adc5490ab54fd609081838a9e060a2aec5490ab94b96276854325c94fce09281908f2f15343cb51518e1e454227fc54f09fd0ea62a283a8a4d3155493453038aa24c0a9f8c4fd109945fe27d917ea6b306ac9ac52418aae490292cc55524b1476601c91d8a3d306dc8f452138366484a903c1b9240d473e0db91cea25316f489453ef8bb245e28b4c55522d107460da81d0839f06d40e743b387260eca36bc47d0dad03ce23f80f2839706d40e541cd836a07320e4c1b5039107a60db81e883d706dc0f5456b8aa215aa2b4c5510ad1159e2a885668acb15442b241e7836e079a0f2c1b703c9078e0db81e2894311e4250449b88f2126a24fc479093d10f62a9843c8adb15442b643c5872a0f12124c1b9049110fe2a9843e8877154c21d44438aa6110a3d3c5550f4d1e7e2aa879e8f4715543d142b583760ad2725c1bb1c954fb60949160832b155c0ca418f8aae063a8a9c55722a506462ab81908327155c0c947a18aaa1e823d2c5550f492c462798b10a7070d8c9c151c986be472295bc721256d48460db9210a34b09848d2516789e6459a8aec55722b94fae0918154a62f1d143a1939f0e324c5a0cbc557032d4fa61dd84d2a7cf0ee422d83f8a7cb100420d47df8fbe21ba9f1c4f927c3181c3a053dfa68e1cd29eec46507e54f6e2c28610a7b314cc3a7870d11690ea623c86fd075149a63929268a7af1bf437a92c8a7ab1d5c1bb53d38c8e4d0a9e8c2c705923fb29e7c15702b604149a952bf8aae4afa9e6c36302620baa942c3990c7210626d8c6ed25092c462a8853f16210c062a483011b614ede37693b6a797058497c528588ea14ec94253c990a222ea98dc55126354f1e2d98612a78704a40ac52858ee2040c94253098a924c229dfc0bd018200929b1c4e90a764d8a9dcc3f507e616bc2e88610a76f14ec9de5399824a4caa2afc5490abd22d627088b4a7170ba43b8431989d20c6403685e9028a48b439c5339833a4a7a996c551033a4902988c70d0e9e14ec37288b5916a1dc297fc54f022e060a975c44707c149ce0da93108eb71d6c3ac85949077229c41d5235a5fe04f23edc7db114e20ac1b947eb90621faa919c5410fd945fe092819901160552603c739114222fe460854d117e1e4a5fbc55124b12fb692a8738942349cc25584a90a55213638f87488fdb15440d0932c8fc7155c1dc845b25d5127618184878e1e1ce21bbc55706d248ca1b8c475090d0b5e24e85510a820b5c27a84690ac90b7607d93ad06f10b5e16b8b79179a45fc9c5849d0a820b741bb84f30c2e0dc45f78c010bce0aac847437185ae12742a08bcd22fe0b741bb84f305560dc21bbc55116f215a42b280db01ae11bc30b837114362fbc600806d0bce379a1b8c61716f24e2c5f642dda72e2de216bcb79179a45fc16b849d0a82154499c9319097e1354275837705ba4e2c3ae8a1117ee05842a78371104e20a446088b70fda21340c187e3022e285a16ed38b0eba0b74508c34d0f4228746038bf9022e208e07d85390dce49da16ed38b17ee05842a782dd142248d450e8bf90dce4ad216ec1610a9e13fc090870f0fda1fc446088a70fae212c41187e305ba285c0fc923886ef12742a083772633154498c538b862a0c4c50d4377893a13ac8bf82d706ee2f32999c0fd24ed0dde5bc835317ee0ddc5074bf78a9e286c5fb80fb0a72491a936c551034e49b2927c54f249d45fe24e84f70aa215040d3856897db458c5f685e9211d458e2f290b69ee717942f48bec97d7179c85b43e1876e0f8250ac1a722fd1f8e29c8f72893b0b5c5bc849d179a1f8c50a8a190626045c99987ed11821f5c8b184d509ce13745f5939917e54cce0b0854f22aa060c5f1835326174a745ff5163a66605045f980f517bf13bc9854a158fc60b5c5e68a1516f128462a78bdf142201b4189811722c6051250ad3b7142a138c9e18a1d17e34a745e54a15a76e0c1c29a816127724a7450e811727151f8e16b8bcd093a2de45f884fd142a0c1c0b0925317c64a745ff83532766494441484b5116e4a643f18be8a4d71b6437c8bf30a7249aa5f8c49d179a0b5c5bc93bf09ae137c5f853c589fa1d125f8c4fd276e4f0c5e5929d17e24e645fc53c3860e494a9dfc49d09fa0b5c5e68b7927721c7c94e93bea7831d242e884d2a77f14d40b093b70e8a1b6437c8bf9277b040c93553bb8e361d129dcc30724a62f2a9dbc53502c2153c1a992cf27654dd60818176893b12745ea437786a61c3418a854f022e13a41bb93748f5f001c43087ae893b12745ec53b58a6a) (q (ReplayFast.packedGroup 6 0x52ac5bc4c03a4e2300aa96c539229e54ae432925b297d21663388858aa5311ac0704bfd82360c1407e934911822ff2a93c2b10e0d2c665e681ab16315496943877096332c645e9552381f60c44460551f81f6547617b88c09633283c5e6819f15422c645ea80fd0a72453c432925b0bea4ea4a5f8b1aaa330274012521d86ae0e1258ccbcd2a322a8450b951d163248748a78bd4a43b14e443285f5243a1b64935c10309114876098871f06ba0bbc3a1835d068a4e0c908838496332f34a8e868d243a286458c80fd02c249ac38f951ea43b14e48a788650bea487438f8bcd0d1a1b64a8fc7430e8a130427c834506ae1e141c282ef0b5a0a8c990551d8a72547c50c8be301fa046ca8e86d92a1d54862d68742aa3f14e48a788650bea547c90ed21d0911547e36c951d8a8e4bd2a89d27117fd2fee5fe8be317f603f4a89551997a6283c50b8aa12a322f52a8dc74f1b6154665ed93092a2f21942fa9474aa2b11941fa51dd8c5a4772a89c3052691544607e853902c2497692e9308aa1f0bdc93b550d86224ddaa85c2f70281542699f8862aa0f0e5c296547f8dca51faa82c2a507090f2e1e58736aa070d341c255018a621572a7fc67b087553f6962914ea9f71b6497a433986721e5a916c6e3245953e62e687608c6b18d40518248a297045c07f82f7028249dc3eb85052316452aa7bc70d0e6918162ff86050b2953d62da94f38c4e1652a78c763067553be8cd839ca9db18343a454eb839a00240f34bf3840a425a50bd4eb142e138c5f954eb89ba135c50c54e990721ffa33fd0a909063c2233ec67f0cfa1652a73c161229553960b08182a9c70f1426954e182063c92242c48529bf4d5439854dd8e62536e3ea88aaa9b316bc8ad94d78b0a1c02a6ac40508391fd63fa88aca9a752fc8b7855ea9a322aca67d2db0abd53363678700a96b151437c94b4a9970be439a54c98252056aa63c3b90875531695f9184a987455c3ad8782a9832194a0fd25b250e507aa5fc16102ed52f603f812729154f4e32993d2a97711ac36554b989a2055aa5bc529083552d627e9316a96716ec1d954b189fa52be3048748a95b030c01254ab8c121d0aa15d42b091152a61d985b70835529e02f81ea893b17a424e485ba8e61e2a402c85b1009529630f850ea9471c6c3a454a187a20f5c706549fa58a1572a4ec08902a5526e3ab94998e361e7aa4bc08902b5525615886d6a92712f42678158a9231c54a11548f8c061652a46c1130301522e27e8158a91313440ad5487908a21a2a42c12502b5520e95688430e9e19b43c884b1085d520608d8305272951fe1888734a8fb4f5c360547b8b9a1a129c3d387091151e63348790a8ef153408d87150faa23243c843dd90760f72a3ac53701fe1bb424454738a4e1072a30c74f0e1a5182a38c36728d951be00a8108a8db1d8c3d0546b81fe49daa34c75b0a59519e3a78790a8cb0c440a09463896a1cd2a30c66d0f21517e2668748a8bb100c2ca545ba7521b9c9c35459a2ae100c20a54578a121e42a2ac50d0f254cfe8c592ad267e452aa29c3110dce03fc9b9524789d6491aa28c4e906224c42a27c74f289b1c343c8544ba5424d1c8a8544988ea0fe41fa83b507321eac2fa8484a88f05bc0cb544580360422a1ec09d232548b6a1e922d22a1510e3868792890f0c142435441877210f2a1fc75b0f0d50f608d8305028950ee2da8666a873100c296543789ea15b28dfc133237d50d627a8564a86714c4371914f22e212123bcc7790a5950c629a855f02c250be431918b03014f9e04684f90c1a4f9aa16c371285717d4432855ea85314c437394128f670dc42fa88650ab91a8e21486a30f66226aa13c0ed031d509638694238e9e1e4aa10c16f031d507e5f48770a7f713e430693fb07ed507645c8770a83701a409f4709880210ea381c7090afa1c0a9a4c4dd0dc614dc24492770bea12d49a454198e1e137423a86e30a6e454445088a310aa17d41e68484a82f47dc6e454158a1610aaa09c55d22e21222a08c5d903d5503e8ba8684a81b1d5c3d154058f5e21628dac1dd2369500e4309403280a0e6436c84a0a817011ca04c5bf03a1501e92a8562a80b178c39d5403907621842f183db09621ce2a00c7570f3d4ffe9eb879ea7fb496c44e53fb899a1d1a003c00701554fe6200843ca79f0e8c9cb53bd881614b29cbc60d07e9001e00387c4a65f1ff43e380b0a6031c7c3a352f181ea4ba2968c6d90ed94b3e01e804109354b36099805b80b6134a95ac3ad25b949f61dc83f2a4c303d424f52478a7a15928dfc12d0049468e3799260a30b13c49e742dd86120b7245ac533116945ee29c93bc9183152498048b78a924bc2458c54f248d22be29c92cc914f152496748a58a6249f244fc54f25690b6e17f82da913b14ec98a489384ae4642448c283272d07062d581c0911b14ec92548858a924cba440c55725a108f60d8823c90ef168c1d048758372468a439c1f922f521b61009184906306cc8df41858a9e06120eac1b103a9158e2a4856283b306c40ec41d78362075a11cc1b3047108fe0d9823e847706cc11d4241836609021cec38f07390e7e1c7839e87370e3c1cd448b88ea122a215c54b0855122623a8488890b11d4242448d88ea12322b0c5490ac11e4e2a687928313153c0c441818a9e06020c3c54f030d) (ReplayFast.packedGroup 6 0x15727ebc4f10106041c0aa4faf9cde3f5c12f909e9f5717942f18bac9ef73ebc7bd869d1f5557de06b8416abeb09a4ae755f385ea0bdc5054a03861e0be41888a02abe30bdc63d53478e1a4d1aaf7c345070d372eaf78ff31f7a07f46e555efabde07c41048dd4abdf37dc0f99022a6cf225c4344fc9abde3f2499a80230e42472415a9367068a432aaf7c1b9068a06ec19b55ed878e183a56ecadd0bca2a426e8ca990bc62a426e1cdc3040e07ec1098dc09b87370c10681f51ba1431eaf690a09b87431c6e155eda00a096474855eb9ffe3a2c12c909c9f930d143ab8fc91ee7151c32f87889b7736ec7ae81f31e992dee5bc8f7316f63002af4c03d0121579e21e8684abcb57748024ffd9ffa094c744506181b63e7a7e4c345266a1d5c3d195e5268539868308fc91cc209547244fc984ae3f22830ce8d2002094c83055e58c4e18cca738788abc7002400a810aabc31ab49135413852e0e129d7c4d728254d9e156834526ce4eba7f4c4d722f50c0e1818fe8a75f0ab41a287570f12578caf08265275d578e1568345066d57861a283849fdb57747f655df88aa1592aeece9104a6418aaedc1a917ed57662de81ca859f1b9c16755d79ffa3a2412c909a9f93097c7e453af868a1d5c3d193af06754046844909705760ae415b90c11e121cdc7f0481fa2de05e2167d3a90206214c40f82ce9fbf3f3c80882511fbd57567f08e5104ba404aae9c2b71ea557462a284bf036a57040e8857b0afe15143ab93430dfa57443c150c784023eda7f4c4e10bca2fb65f6855e9fc7088c0e44fc59f8a3f8c12a82531cfd3f8e7f382571c893f168278fc504be3972785cf0b1fc6420c1268fe69fc7094412a8fd29e23006c0874f0ba09e40e412d8fc49daf3c2c7888fe9058e3b5a788c2c505863c42785d0c71e160b247f155d1897e56ac96e85b70042008c9a155cf8b72072aa53c5d9294d05f6ab68dc882eb05d4282817cab9b011401255cb89c2157aae4c5450ca61bf43c155c781ea48eaae2c7a30f4a1c943b055c380861282ae0c043008e126aadfc5870b1a1a12adec57b0d091e9e0f587250bb21e9aab5c3a32ad55516090870f09c20d54aa29509aa12157a9e9d3d727a61b1aa03c4e1089a501c99355bb8a661572adcc4e9028156de275853d0ad156d62848428ab674ab43c855b18da256be2da8700ab574b74ad592e6ab5b4b9c96e80ef2b57011408454e78a2e146419e433986aa0ce4a7355a988e2182c1fc53478e6a4d1c3c8523b89da48ea9ffc5e322790feeacc83faa7a71d5c9e993fea77f16b411743fba77e56640ca8193025e0feaad3c4e30abd49be3b1926eab4b217c3ff55a3833e0d641c455a182de064aa7ec4c1099e0fda9fad4fd27e9567e1e080c308793f2e12d8fcaab3b162c382556b811a55aaaabc70d2aad566e38a92aeab3305ac0958190ab2f1bb4452542b8a6250aaacac8670abd564ea74839cab2304ac98642e98e6a0ba43ba558f822e54d2ac6c5470cca1e22ac5c5ef00e656263de887eab0f046ca9a558582d614b2ac1c11b118156060818ed0a8b7136ca2d537189b64dc2ab7c0ff2add552608d9548aae314fcab8557f81fa13740b092d2949b136c2728a4caa83046c08b8a76a9b7536c39c42cdaa820b32abec0fb1da14d162a59344aaf703f476855798bc63eb2999c53902364ccaabbc16125fd55d64308738aae7196c3c2557188d215aa236c4f308da15b250ec0ff14394db629b936caadf14dc93b52d382424b4c9fa5283a5061222ab6c7fb0f8955ae305956988e20fd2ab3c65b04fd40f6ab3956b2ad240f2ab5c24d04b23982ab4c2531cdd559e7eb8fc9049e3922ab2c24d04b2399a52cc0eb02691cde02184a58b7a07421e5c4e114b1050e23a83cb1096214c2fa88550f6a228c0a183cf0e6d122e08b92d325fd0f2e23a84a5091655940a187d70f6a215445683caaacb0f341eb885511421cdaab1c5030abd296626d84e914b155862e885cf09a53326298848894b7296c2718cc8aabf06cc12681c0aabb446486582bf2009556e38a8b1996321572aacc0c5031d555e2989386aaab046c0a053c9a792492aaa9c3551821512e3a786e52895554637293df8e9e4f7c3c9554f8e6a49542ae554d89d2218497e8739096a0502aa5c00b0491552608b8b3a943b14dc50e5547813208e2aa2c5050a0614aaaa1c2450b29550640f88ac94bb1b9c3728a5caa7f0f5c7d2553da35a205aa5fc535297d54ee1a78121116e0dcaa95c5352a562212a9cc12922e50c061808bd2aa6f12f42b2553581f62302a99c7b10c7d463e31f918f047d542e07d950aa553150423386590f1a4aa2a98c67b0e110c065e681ab060154be97e9394aa2f13d498d55138e3e4aca58cc8bf10c50c061808bcd163230163ae8c048223151c32c8414821b0444006810caa1f1224429881f05994c2e1a2921c981303f44604c05868a4aa258ccb1917ad285e36c93a286032a8450b830098071b8c39a4a17942e2f6a5fec4f90c0e0fc250bca172a35287608d86ed2a1d0c065508bcd0602286450e927114362fee8a788650bea4ea2180ca1706022fec94e8c0897f7545c98543019542285c58c830117992f9e2e981ea86030c045fd9517180a2ff45f343019806544c07e8539229e21942fa84890db2545c1808be6aa2f545c8a743018602)))) (q (q (ReplayFast.packedGroup 6 0x59bab17c25f2c5d587e0fd961eacfb14d4a8443038e1e0c0aaabc4e12aad55be376956eaa17046ca85532789be4c9aa14c4e1285150ceb3e8b86a75f093cb0a50038a624eba52dc2c72005121e1e58a5a88ef135ca1943ff89d2121a074c47701d10e461c883fea4eb058493a56e18aaa5b8292cc5bb24b15bb63a792a6abc31734af055df8a7e577a861c0632185296602b8a589fc700fc7f14a4d89d22932a3ac4f52775070626e9474835f06bc0e04877806a21dab75c54d26ad1ece26b85310f65066e092819aa58b13ac96255db89ee576aa1ac54128690ea627683a8add30bfc92956e789b636c2b72c66d2b6a1e52a96c1032a591e8e3a783531421066e0cd930c8ec31c94390876125921e8a8f9c47923e54ede22383b7085136c69db850d1b6158960b785570eba5892b71c199024a056c95f9352adc311ec1ca84fd0e36134a6e1c5870afe18546e18610adbf1b9c37289b4adbb4d6c0ad96db8112184ab6cc4c90a595b5e2358416a5071bb49414fbf91864a1c3b64e0f89d614f496e446f87260e542c3857f09e611bc1f883f3011a18426e6ce0f1b9a08041068fbeadab1194b5c56d3872616442bf84f10e024b72896c14b09a544ae89590ab0d2644b2770ced71e3a0adc77056b38d06110a82ec223039940c64b0900d8cda25ba707ce0f206207cc8064dc388e25ae2439cdc32d6621cc7de82051ba90fde1c9839509f60fda7fecffd20b95b463c996cf896a060ab66c2a50c1208cab65c349053a0e32b64c46b02210cce199852cad8f5b1482a825b20755b16126825521215b0e36c96c189b245eab5fc75d0f115876393961cad7b1d7429656bb888a04461c9839702215ae61c98395011613ec1f956b788be53fab5ace6d1d06094472f54ff872e0e54a7f56b39b86379c7ed81f3203d2ff61c9839517f95ac6277849aad5f13f423d83950e3e587609484d2ab7304c4177550d820614e492454eb862e56e2a47d17706754c1e386950c880f02fc203843ca58b14f424d5259892e0eca457c5fd291d1dd626e88ae8edf1dbc28187749adf13dc92c4d538ac24b140c24d438a0614349834d2d9aa634b46a14cefad5233ba6b3c51b0a220fbc1f684169a8b002400580c692d325a44b585949a7f174c10b85b329d534f66b78d029a6706ec0dc833e99e30144b0e486d836221b2677ccef19e134b61268d309a4f34b46938d3303e234fa693c1ff0416349a696cd3d1ace07d46964d0589ae542267fcd4519fe09546824d4584a6097c6a24d2999fa34a412b8d34ad5b35241298d08ad57353c12e8d68ad53174c0f256a3ad4634c2b53c20704b22de2b52c01304915a8e12c8d529b0b097c6c256a18f76203ab4fcd591a12093c6a4569da4060752b4dc6690d895a662d982272d1300fc0e641e9844207a26b7cd3104be35ba67ad68919ea34b2b4bc7fd0f7a01ba67accf5041a359ab15c7bd0ff933de127962a99df33bc67b82051a6533be1038cee9aab0fbc3094cf19a5633c41068d549a775a5c6a78d2b03e234eab4bd6971a4e080c69e569783ee07bc69648938b46224a0f4c5d300b207a2b4ac621047d33be1098ceead2719b461f56918bb20792b47c66d155d017e02f81e2ad1b186c31f568b86a60d54605515f884a457ab44d689042a0824699568999ee082c6775687ac725a2cb448d4f03e20824b43568bac7207b46958d2d03ee083c693968119dd5a260f681ef0406081469e968119e95a1e0f696391a765a04678568580b2079ab41c05903c554f6a9e8290ad030164b3fc5d303cd59f62a98555171a19b45c0567b809a01bab3cd1c72ca559de9f7822eaceb137c6435673aada029ab38c4df2a1159be0f380190b2959b63a78a10acd7013cb275669843a599e02c96658bb2079ab31c2d503ad598604c823eacbf013c0ed565d87b217bab2dc5530aaa1a1ab2cc623047d595e34b96558b8217bab29c0512c9d594602881d8ac9f171c0ec564d8aa615543568686ac97188cb1f56498ca21652b23c0510b860762b22c5530aaa590e3199642aa03135ca8056438bb21a2ab20c85f101158fe04c9629ac520a2ab1ec5d9239d58e6b1c8d671a9e081c696456989ee15a2b1dc4fd0e91400e1619002ac7358e46aa820b1a5558e610182111a6529660a58a58ac6f00d41ce919b015158d60168dc8ac67019402f843cac6318b41329206ac5f1694b169197a32e18fab15c0972c554bbe31385d90d5e4bbab16c0331b9158ae311828f2c5354f411f56278bb20e4c0dc91930eb6028405196258a8e14b2b0fc0512c3d588e1479621a39602aab0fc5c32c3b0a3c8dc81d8ac3715bc2b9863eac3301ccb0bc8390f7d585604b823eac2703ec18688c0ac2313dc0d39302ac1f0edc223842aac1b112c2164cc189c2137c66050c389a21e7c3d085d905c607aa7f8c6d105693b7676e8f171fe20af48614fe585860ae47e94edd9dba3c341618fe49dbb0adc15c8edcac17582c16182b91fcd582e7fa82bd218958267688f5305863e5ab03c057029657a2b02c4ef0a8a1be496e46798cf20efc21d56038a86100422b8655075a1052a34c54728d158061f685b100820ecaaffc4df088e1572afec0ed01360092afdc4df2b7557e626f8562a90f017c3d344a7889619b42538791095212c42ae909fa90e10a2253c8c71192211496d8429094e) (q (ReplayFast.packedGroup 6 0x308abc8c7330e621c34bc856038e5a11ac0948fd72ebe603427296032f4e219492d9810b03b219492d94beb0331974150827eaebf4b94a8a98190b5e5d7ac06d60309e25bc4b0897a919125e3c270929d3019580e0948fd709e25bc4235872d0a865b4c23c96112f52600c4748a8f0a661b94c0c8ac72f6e22ac96d95ff159219e62a984012c0619e48bb852d3037567c8f5581989e2150c91d83a30116605e08283f3096e10149075539811654e2c0ac0f52939604e56a929d1579603e8348024a91b16dc2da92dca6bb0584bfc97a909c25e9c431886723162184c07948d09e20224153815b02264d740c05811a6d25fd607a94bea91b0584c08808b26b65234bfa58118dca532c5c797b718c1603e51986e5299560369888c8eb0175fe4bfb580990c6462c0b0808b2fea0554a46c0b32919601e2db8666b00b133425f860b2ec5600ebd48acca7f311649fc580182c24ff698493fd10c95ffe1a58f9eaffb5fc460e57fbaf5230a2bfcc3111f2d5fdebd48a20afeb11c406f57f3af522aaabf8c72d0c2e3eb4bf7c5e30bd22e92bf6c2f9061e2e5abf5c70f02422152bf4c5830ccd06260908188afcf0d7cb8a57e590c21cc2bf1c0892fc55ede18797b6afc70a9c07257e18b1e199abefc6392d6a095c12e903aafbb0ebc20b57718a6e5dc2907c4650746105a030c061241d5f6e45d92db0ab5300e26d8c02893b139424e57d989b65f52bebc46b01c95f56371976eafa7558ca2154a9a952105abe8c2350456049c5f3524f8242493abe7c28917155f3694e8c5eaf9711ac20c577daefa0dcabe4c3ad09415f1e200845908355f16574828915295e5e27b9796af870a1c1bc57c18c761dbabdfc3ab259e570402447f38fe6060abdec24906815eee27083530e1a045cb7a8d432f5b218cbd6852aaf731384bd357b78bd21ccaa8ac3a301165452bdac3a307e95ece97283a3011611949dc57b1a38a09e2bd7c3ad1c1d0f761ee8866af5b14142af57ab8e06149c28b94cd075a16d420a57a986163e5abd3c5330abd5e961a6946ca13f0edc223909eaf470d3c60c4be597ca22b2bd0c53f0ad15bee372830b06e620ac43094632df6141492854638956518abbed77d24a155d625a9574a42f126c90b92e6af3f4dbc0bc579d88e21b2abbec82b09565df2bcdc2810d855e661448378af2f11cc2b6579589b61b9c0b0917aaf27138417f953aaf070c3cbc15791861e2eaabc7c30f173d47ce09391f2a7d31ca49f4578da59e0562bc5c72706ca1e92bc4c3df00d2054abc3c6e50dce332a242c4db09095e163d687c4af071794399578186a628c2bbfc35328495df64309462a41713ac90551fd8dca315a25bc39523f90f3e1e784b6aef718e43b757798e1a4cc2bb2c75b2ec95dde4509328aeeb1f0c3dc5749862e13a438683532e915be6b7c88a2aee74b243cf577181fe4a0abb7c70f05fe1cd2bb6c5ad0c1d5dae1a9834f18fd2006436804f10015da6626828717a95d9e1a98c52ade70d3c60946618dfa19843c55151a3164ab4b7941418e1e13a4413882b2696218497e82d922a20b040a057658f121e1c37a864eaec702341fc57618b025d7e2c98700a9af15e4a6b575d8afe16443804cd18dca1b9c668575b8bb208cabacc57f0b0e1842395c5870b221cac6e857578afe161c3075755845647a411a56b38b0e0e542c683972d655d4eb42815aa70f136c9c3575182520bbaba7cd391a2e0af46b0574d8bca3eb2ba5c043039d5d2639a88a123164ab4a2a92feae8f0234119574580865c5aba1c6171f215d060f181e500c6176ab9fc1e700c60baa8f9c3bd23e55cf6a198d88ae7701f40ee822aae7306d40dc8274ae6f0d546095735846a181411a822b0ba6456ab99c0ef06755cc618882f914795cbe2dc81ceae5b0a7c1c6572b897e130417557298af6162c38050fd822e0c4438693729f7f1d3c7df4f939f263b2c09c8dbca1ef424487b869721f95bfe11696ff04695c9e15b8f0eae4b425c881869721f53efe7df9424ae4712ec29657218da25c02b8fc5b50b6e1282b8ec1bf061e3fdab8dc6e52e055c662fa9364aaa30be4aa857178b720742969c35525a552b605f94acae2b0aa41c5571384860cf2b88c5bd039d55463869550ae1f154c1dc91f2ae1b0d6c8b4531d91664ab498e52578dca1c3492b570b8e063c72b84c29f0709192e3258594883f12fc20f57078af207aab82c35b07095c0e270855f10ce218497e9464a9971c3ca6557018b7a1c02b7fc05903d556762bd959cadfb1b9c24456fb86e64944414850d2df34a1c9b5529586a64a54b7ad18b255a5bd2b7bc35324a2143494c52d38236050496987d70a1a4ab49505295862e4a52b7ac3532de7510c28692fea973462c95681850a1a510a9f5c4e9062e1ce2651c6e50dce328a6e8c39508f6134a56ecadd0bd23742834c4f1020a4faa7efcfdf20d2096c1269072a0d342ec12a90449cef39dc2418e1ea083410412e824f20d14106853825720814d3e09180f29baf12fca5c4067824e019a6e1d5cf039616f43c148f5837606dc17648f1897a375a1fbc08b1b860fda472c4db269d1cee47888f5004901e647388e5004901de03b800100f11cce39984a90e755bc60949496921f242c4878024923f247c4908024a883116ca2056ef8e4e1c8415a4a078bca178c503566f836e) (ReplayFast.packedGroup 6 0x19649158111083214a420283b30b024d4c15780f2875b5fdc4cf808902aa0ba4bd4854f125a264407a814b075a266455e812109392646bd497f705d2151c0aa84e5133e24b404484f10106153c0ab92e90936044c09186d92e223fc41c9839913225fbc6b2849c932311ac9158401080a4d4c4c884471db924b6bfb899f0112055417497a9025218141d6c3c70e5a11ac32c922b022210642008405230a0eb42c4892d132218542f4830f088e43c2915c547266d3596bc485352b290f7622383dd2bfd20f62728733107a0f7a455c8ab159d321629a981d0ab922ae5fd8c9e8fab1134c0a449d8e5a5fbc1e3861709ca2af424e8acf0e1e0be4455844d21e235943ea8459076e2b225f6cacb0dce540492a97b6903f058429a881f0abd267ebfb97a926ba5fccbfb815301ea05544ccc4e5131b14d4a6948e9a9be12220aad82308ca5fdc0aa88e892e3112c64248e989f6022c0a9935b099e048c1f983a7021d141eaab8acc82ab5fdcb0897a905d21cb427881550a0e608c04596d508ca4b941d193b90db20fcc2ff83b9132a26644b8899111d2138438782f9089614d4aa7450782aa5fdc278872d2de25ecc0aa97f709e25bc4bd4953082ab5fdc278846b133e1cb417497a92fee055428396111912323c63084e1305d141e23581110a0e4f4cab5898c8a0f0f2423581110cb213c42a38507133f022c1d1922b26b5141e4c6850728f90556bfb84f12f5204a4b78815526b65e3a0aad7a92fee0ba42a3846b0cb204a47eb929d133e1c34278961102aa1784a8a8c8909c22b1c29a855f10ca219c92d8861267660b20aad7a92fee0ba42a3846b0cb204a47eb84f12c222fb404592e5074641a436c83f3082a1ccc20288a3096e496c4ca815511d12fb6bd497f705d2151c235865902523f5c94e899f0e1a584464484e117da2b1a4cfc4f1133e323c04583a320d20fcc20a8405096d60d61df84d2b06717a41878738893b127455e4bed8a6a2fb2c18c04507e5555e5658ad50dce555ac16c545305960beb3e8ac6b05b5fd49735489897e522224ec49d151d60a63368ac8afef5fdcab89828b05703f42444823822e208ac14d7a92fe6516461148238622208ac13cc9d1742319429a8302b04b003c0108108b0475ea460e57f18eae57243b05459822e548a302c3c72fe117fe2a38465011a4b941d186f507ea17fca2c86048ec31d843d05821aa9a219ac0fc53101fe1b9cb8153d38eae0a9c9e95815888e3252c08c311061e2812c05cf5303de3d823fac70f05fe1fd2c04d29926cf4d9c1b957fd86a63162bfdc04524b15fe6aa6882aaeef0a1c1ba56f58e1a5bd4bbb5403889a13942a29402afd7097c7bc489f8dce227abe9c70f15515efe2268562a7a711ac9e993a28feb45543fa9328aaeb0d4c1b95239a4720dcaa68d4cf105948e692895751055301e3868c070e72140ca684c078e1a301a450c5470cca5f1a329c0430391141e3ab92690c2a194c2d78782879f0c5c08b84e50a9e1c34b7a83530a5622843eb92ff0a0e1ce491c83cf0fe15dee6df8f5303e63d82bafc0bf22d5537627094dcae3304841a78186ac0713ec08397bea6834d0497354dd904e20b495692db2fa54dde3869376a9b70abc0875461837606dc178442b81ba0394059844508554d9e414925b17d14d969b386a8a6af058407d848aa64f1bd4a4a4c8783f259aa50cc287143131a607f8ab0866f06ec0dc8336890b119407243c98eae4e8a174c2e92ff5055629a816101164d040aa42e9af52153c17484750dc6136c643961118d24d94653935718ce048438783c908b211946498c89076e178ca6e43c9ac22136c371853708ea4c9c64485e30e621214450885507923e9a993c4db0dc614dc04584fb264d4d5e64396112f5231a49b28ca72fe60ba42a79356a8931a1c7d9535782064d5c94e8caca6cb321c63482e909b61b8c29b97a9229e11dc43283990bea4a1c9b280f5293a1dbc31c841908ca5ff2634d7a905d231a4643935dac22308a634c46b0dc631a48a75327a89217843988153114603d4b8c4d2189b611d43988485114222ac42a92db07921572643d7a92ff22774b7382e898d311dc4328399250e5dec20c42e9af52153cc05961105d2327456584e102c25e9c431918b255a31a464f8d21264e321c2268fa708b232441db9461194a4a74bf58c64a64f119404580df01660604089935a98d3602c17497a92c22327456584e12f4e219492d8c69190e219c4308ca32f6e52fcc0a8ba098d3219492d84fb2fea6022174d6112f521cb42a7854326ba5d7c993853b2c0660442728c6918ce329c37282f902421c3ca6585e305d2228c31c92870ee2141ca6d83b72f8e324a634c4e52f521cb4bd3886710c21b947da94d91f5a178ca658c68b0233184644980d89c25e9c43386e52e9b2184a6556038e5a5d7c9ae84f12f525bc4bfe55318e5a185c645974d173d4c9e396975f26ba5844bd49803159e1384299953110ce2184b018abd0e1e2b1c17c9326aebf1194baf560389e25bc454786e52f0554c62ae855b088a5d7c563535dac225ea4396854f08d6580cbaf97f30a763074272935d18ce1b9417c931102421c3ca658cad1142228c94387710a0e21541da83b72a62324a9aed60326ba5fcabc4c83b10c2139439884b12f115d7e91d81072ebd580eb0897a92c06))) (q (ReplayFast.packedGroup 6 0xbf4aaa589389e615922b4c1a70ad112de27d84b7004a02041f9589186c23f22c47c16b031d605e09381990182063ab01c08b09f6150c1d1923b08ca580cc0b4f139e260b0c15e90c89e273c7c15b8f12b11b3b4415e8f8ab117381c1eb910cb11316bc39e8700b10f1a5c34e9140b10b1784bce58838cda61caa17c161285e1582c40d81d0ac161fe0da81b7045533be6779740990b1384642587d89c250c26a9c1611aa55b2e0d296cab0f72e141418bd4b0f30d9c0b7946d22d21344a1e8196b0ef585c1ce5255847246bc0eb473189c2178c2ad92550e6157f60ad815700aa00f4afe5875807e57462d981ceab93527404491470455521e23f8479021d1de63c08778a8a7514c85b86952161514e34c8697225d4de62a295c926f21e0a9c4c04d1cdf00a40394e498b32170c1ec869b0bdd22462ce985910d911b69d4810310a61fac0ba43ff9cde392216dcbcb09d20b6c18cd2fd2a150b6e5e58bcd2dd22c5c0b7870f02360c5c415886706e60de416d8885069a0a045ee8bd50ec61e9c07d83ff16f20c644488bcf034211b2456c1a126050ffe5e5870f02362f3409b94eb0f6a22b41ff85e128a64e241168bd317b6574499a47a78f4e521c0978196a5031d3c29d92811139598e0fb9662a9f72f545ec94fb162d22fe3a7835302c21fcc1ba84b5117d61ce42192ad085d61c629b983aaadf0c24ab7586f8dc65d22c36c4e9062e1cd2c35c4f10a86485a9bfc71d0e32165492f937eb0d319eca4d5867a326004c0f358658e0e5ac43805001840e58b27d7c09501553b667ea8ff303f63ee2746ced905823fda737ce6f1f5e09647464e6f84be096c7374e49a00239247d754e38bb6538ac31c36d06164532c30c0fb1161617e79f91050586405ac2ec0ed0211515e23c847d0e0d12c61b680f2885f10bc21684b128ad616e3b1879eb0b3200c41a839cb0af00a42cc985587ae0e72c29c2692e2d61462a286f925e911ce2399436b09f1c6ca58584d895249eac25c35306120dcac23c62d240d611607e848aa9f71384a7d8bdb2f721b949c088670e9e21845ee94cb17e153ee5509847141e61142708fc917ba59f45fd8bcb17a613c4a7d830f16f261260d296f0a9f7611c5078aa1308a3f245ee84e10a6a157c43388610e1a2fec5e9854529f61cd2c23d459154161160cd8b1706ae0d6c5e5954517b9610e0ad838300b208740f358418a6a157ac1fc55b179d60f61af872728d95f9629984e10e1a509458c8fbf118a1a6cbf2573f85ce1614391973e826704cc175583b81fa22c247ac1290e3e23d237bc6ed20050f2637b83c8b073118c30386590d8160de2998560a56b1bec95a5805837606dc173893ea56b13bc95a4cc989ae3322690c1711a4159162389804a92b1c8ca4a414389ce050aa32c4e928c9506608d94188f4714cc3d15627ac8a589a916c4db2459452e26e914ab00f601c20b582f8d92103c361582d880618dac13c6f925c960562779814b0471b4438358158df24c7aa2fc4bd28bd5fce1a9866d2e855fbe2ec9236a7a704849e957c9869e305a5f7d7a709be2fbabd9c6010e8d5eb6141830706f15e3e2fd83bb07e154ee179953aaf1349441b9850d2a4a20a245fc8bf104d5d0e8c592ad0f2a1e5c28696ceaac716f438348b786a6209c41688b7255a4b6cab184aeae5f1d3c1799296adfb09ecb9782749c93097472455958e3a1d22941c53309ae4a0aab5c8630ac1555e4578234aa9f16cc8a355318bf61d22a83c5b50e0d53f625297c903a1537e15782eaa9a70e5c1c9841ca8fb1d3c3b95325a64a0512a0ac47f08fa0ad23ebc7d725fa462c4339414a8530efc21e4971a2ea1a0a3eac9710faa322a4b8c44d12e15056ad3850525fd350e271811706aa1c54a848d430a0a14aa9e9c7150a554ee627792e8a6ff18043a1535d896650520c3c117030d2666270899894670c4417c8a32a2a3350c08b84e10e1a4544bd6535589f653f40ac533b880a029299bc47b2a0d4cc60a68232a6471fecb1652598bae1a12878cfd12026095c7284edd80fe4f0a6b2c5332495284e32c8a129a430abc9a74bed88b22e86200843e8f1719943c5499f8dce532a4ccc5312df9265608b94ea908f211c3b949918c761dca496c63b222922ae1859330907b1e4433486c8903f0c4437293d88c0b154c9bf45e9875e126a283c25d0edd0eb68b5860e85d320d443d41558802114ca63414b8b2a45dc99140f38e5a0ba4bd497f72c2205541e3899f00d202240798997132a2e8c2f4830f075a052c566850701124614202922b2e850eb6b088ba3061e17a456683ad0a0f327424ec6e727524d5439943adac222e8c2f4854709e24ba424d86d9073220f41db8c93080248ac30240f3afee267c04480f3075a0554b0897a90a0e22ac226849d17f6609a283d7f7133e022407983ad010605541e382e90a8e5ea42358659245610642939601238a0ecc2dd878b068e2f3428385e917422fec547450789ca141c40f8f4d04be3ea2283c54f15962af429886e702421c3c69040f3875a5fdc4cf8089010605541e382e92f521cb407980f50a0e185cbf788ab089a3e44a14830f1741141e07a84e5078e58442358659083249641e4898d151e0c3c28340f3875a5fdc4cf808902aa0f1c17497a901e622ac226849d17f6308224ecbed151d03ce094808308d6) (q (ReplayFast.packedGroup 6 0x3d4c03a8db31f4938ee8e3886c9b231a442e38425017219cc41287d280eb039c7a98d9100ea095c71d807504ae18e412598f132ad3d568d682409e8713c496e4e399bae58ea717c5430941364603a825704a238cc71c8f9f00ea3d5412b824b0392637c0e580091b2215e40f388911c5d38e603a825704a238cc71c807504ae3d0c7aac0e71ea53d0e10b8e2e9c73224403a825704a2039c6c88e33044638b2448c3d7005e224201cc03923f101d60738f4300ea3da46d9c0470496502203acf9301ce3d0c7d182251ed6085c7aa85c31c7216640f686391b660f5c7b280751ede1cbc2f8964190f620d47c34fa381ce3d0c125865301ce3d0c12595d91f463dba0edc04f0b8608040ed53218a86570a7d1cebd058e3d927c9c6391ec53e1e01798549c7318e471c8f639ec6655a7afc03f039138e60738f431c6b092c7f14e198b860144b204dbd843e4c820d9c75d0f05039e12a8f7080eb092caec8737094a07b40138047007e38647b18dbd31e2085c71a8f6d1d963e8ccad8fa91f263d7c0d98097071e170c02780750f6e471c3d4965f01ce0b448d98f869c6b095c75e8f691ed63d947aa83d730ae04e402788390f7e01d270cc1ed04963864cab8e3d1c723644c7882170b4638ec7178e3507ae013c09c987700e965962418fa4b2c7170cb204dbd9b7a095c6d9505d807e4172cb0cf7104a63d4a7b3cf6704a63d22cafc58b0e0d65761128742b2b73ea41eb8fa29c63656c718824d1c59656e12c824f1e85656617485f29ec7656412e82571ec565667b6824f1ef1655e7198e3d04a238c2caac08922c1654e0d380f28283046c0a0534981fa4d22ca8c3092a69653e8cc849eb29b068494f574386a65d0aa76c4f90e3e53b2ca5c5ab073e53a6a7481aeab87011cae1557f869e0bf4abf59498e3e13f49f891f10e895156a2a950092771c6c49d544389c2111cca4960f1086211443188c70aba140ca21594989c21c34284850116314f7e371870d27bd1e4e0b087f306ea12d44138829255a496c5f48792b28f0694a4e59218a8e6482ca2c0fd06e1650e2a284790df258148eb8782afef06b4bfb594186a64ed2c9fc71b28d964f60d58440b277045c0b083530a5564e629d971b81f65c6ac9bc16f0a59568e14e95a2b05714e4c155935862e518ca75541d909e1434a0e53ab86f24eac09e59338dea1d74725833ab2631834c8c592f868e1e1ac96c1a317ed64ae38d9470b253151429647a382c21e8ac93d36f111964968c594e4b24705bc09281990321508609281992841648633298bab23f05841a981790fc2462c95694e5096a508abcfd79f2495647644283152725646e09192c6aa07540c91d960330b9540e294851908ca0e9c20b52ff82c2540c97f485b8a8e199442d591989f20fe2c8bc4350d0d64562de974ab22706ec0db82e6b0ab1674c2a591182de1d8c1b3833c847b471c405918d0ae608f2b20c1d92c8217b2c87ce13227a0f5c89347978e1a1e5a6cec02f1b3964362a183a30829642e81e8275179948d691a855eb2131b9c1889386a5774aec98459078c42025c0579905a35208fac81c1bb03720d02c80c22902a52d8e1418b8693675b7c4d94b6196c62dcc3768b6096c71b943738b62a337466c05758ff87ae58dab0ec5552c395fa63768bc699cf339c7a24fc384ae3f0a92cc5792fd1339e7b182531c65328e6518cb50dda32824d9c9b30dda2732668ccd119ce1bb46674bd589a645d492c48e58e1a239216dcbd505b6584450758fd86a605843a792992deb12d492842db97aa2a843fa8bcd05b62f6427a957103422c5cc7e80fb24925bd45e558fd8a5e2fc2b7ac0fb312a4a745ee45658a7e159216dc2db0feb06acab842db8fea2f74550929d05b51fd655087f5179a0c5c38696f517a663ee2339246adeb03f429c86e7270d1fd68b387f5179d2fc623485648feb2f345eb83172ae206845508b172dea1fd45f88bdc8b9f13dc0d396f087c7173cab083e3076613bc30b521f8c26184438f921eb17f13bc2a298beb1f34be462858f7a1d240140f8902ca84f04940ad96e30196509a932c6b524c963d688c872f222563ce1bd837f1f3d4f4678a93d121cd63c61129272b1df0dfc7c658ed86ae392ac75c35b1f9163a61799252a6eb14e49ba58e783324e62c72c4fd29d9638e29a9248b1c31acc93258df84da3f8ac6ec5a504be58b2398c70d0e61636e38f82ea932314ec4c858d9a5864fb4c6bc03d021d635609482eb2a4f13f498f93f10b5e549ac69c5790ba663463838746a4bb0d24b84502f81f649726bdcd7b2e8240bac67c2f306e56336a688374a99f12a4a6758cb8e9e62f2c64d4390b29631e22a8ba0b18b1c541a89808b18701940f35265a4ca1d7ca4c58c1860e5e62a2ad87310c522de41388b7114e4ab42549454b17f1e1c3a187450b9e1d6a040c127010245cac5ec2fd252d62ee3ae83470f11493e179924eb173131c25c8158b16f19542ca43dd89be0edc1ee51e5a3ca08f2c5ac71b0f4962ce2e991ceb1633b147ce82c71f1962be2d883b2acc31884b3058ad87a60e72c55c4f70ad962a62c18612b14f197420c58a58d76489ac51c6931f6533c62e381ef19e162861349698b13f1a4cb46589d8d225a32c4dc0b90fa22042c4cc80910260764002823eb12f3e7c7d0837b1efd62561a988b0aaab) (ReplayFast.packedGroup 6 0x1ac4be5492f8b0e16343b194990d0a66fc00f84270032031cc9f834d0ab223dc4a7892f2dc2044c48388e329ca462c43195ff129924be23592710ab206b40714847834a0e2a213c94f084e64ac94f8943072e11ecb12884711c616342c885870afe262c4978968931726840cd930d11ba044ca8f492f8e2a1d3c4a583590336233c9848863255a1e44806985712c1232e47684e32daa232a423d29f12860e5c23d962533be211cc65896e908f0e5c23d9625253e677c2ac88f733d26614b6a9241069a25bcacd874f252e137c17d892e884f16342c38847084e1c6c34292ec884f211c0cf81990ab223dc1cb847b2c4a253c2c685870d02262c47588d3133a26844cd99eb09c61d3c225866d10c6129c89a8d8730e6109c0689477270625ca4c5c39708f658940cc898b29a6272446d88fd089619b4984913510c611940688843255a269c9c193b71306142495354d3931615640cc88f70022008c00f80190e9e534c76b88cb11f21584271866d094e218c89a8d8730e6109c0689477270601e2a69c98b0e9e0e5c23d96250332156447b99eb10c6219495692872dda1dcc31c94d311b267a4225996b2905534e4c5819907260044011841929a603442a19383021625e460a80fd33c1262e1cb847b2c4a06642ac88f70726670448088dd13a203ec2b084e310ca219c92d928725fa2fa43b995550c72262c20c80d1270526d631c97ca908f64ac23583932da6067c0cc855911ee0e5c23d9625129e5f2cb6b8639108e67ac432925b250e26d4a3e877311ba03ec5f449b58022008c08588db2d7626d407e834b1e4167ae98488d4908f156447b88fd1dae2404c1b874f108d67a646d88d511a2237443192ad2dd9679e1c9839708d2679629f8416b3c706acadb53918a6a4e424d9c5910afe1bfc4d99136aeb313ec1c9839507e20fcc0479758b3c319b479e59df8b1a16442c3857f12d1677693c8772adaf0e4c1cb85432dad676e276854507260044011810909355f9e0d297e691af235c37188dab3b326e437189d087ef13ecb7883f6a6b70664092935ab3af1b8c4aa59d5862e43a2ce9c0fd1e695006a008bf6b3a3404c74d825320e9673e4b280f3120d67360d09570b14f418c850825122295b4e23598a6ac3b150cb6955bf88f60e54278961ca80312fcadf9400b3970684adb59c981fa2552ce0c447089626a4cdf89cab37316342c397150d093b861b098569daf111c22588ed337e23e2746cee11dae0aec15f8e8ca93f527ca72491f87260044011801f0032245cb02891e91ef670447b853b0a7266e24d1c393134658144d359c18a666702bd0c19d2f41671e05599c5a3525a52947c6ed251d66160cc9984b3871b649e248d5abfe158446a844508962ff446c59c18a6a14c4cdb56bb929e111c22296bb17fa269a98cc54109ea4c62cdfc47117f954fea9f8facb37b0e4c4dc960513a166e61c999b8b37719b476659b9938658144d859b787260044011801f00321cecb0288fcaf330c4cbcc59b5872600440118109258966ce96b939ab3631d7499b577189ba5dc26e8c4ef0e3e3742cd7c1ad2f5166b61a8959ab35713c424d53378aae05bc99b4ff7868a1d741c980110b22008c2bf878702124b143824ee19dae3b8415c82bd1fed66a62c38019335161d61139874b3530a8c0f355ef833e57bacd3c71f0aae04c46e845238a46147426952eb89be4baa72fce471cbe095474159a5862251aacd1c4e906223daacd0c26d2bb1195e2a292dc8c97195c3254825904a204accfc2630555364630d8d908073166c1eb8038a9834c2407d94c0b33b16f4c11599b81920e32cccc69f0529665e130905ca7bf18849d74e6d9cda391c1268e5e860b0c149ef599585f243a2cc9d7a70952508acc8c66d1f65663e07d8ec2b31b4614621598b8cba1b1acc4d60b1e31661e101902097cf08ac5f38234b30b0494caa55ef86b257bacc1c11b2a3d5156225866d28a9660615386090d9549562e1925482830bfc0a053ab81f64eaacbfc10d1e3d65f6336910296f72dec7d655b5876e112433695b5289965ee07d8539321165e607d9974b2ef07c484759758e1a0c2cc04596d861265b2cb7c71f32dd52be38f94ae932b03d44ca59738e460ac4175516fa2de05d2cb8c0ff0dce050acb7c4f5295d65b60b09250a32b0d2c8ca596b81664e0a901d2032c6965a618b934888e706842395967861203fc9cd4f9388ba3e4acadd5c10949655e2ac82dab16b06dc0da822ca9c74754a71533385fa4cca922c1610ee9060e0b094bf248a060aac2c47f2b0905760ae8340b1570884b40589b8da2392a7aecf5d04163d02ba9c1292ea5618638e85f70e9153d638e87190d9653d43644f698a8a11e4b0286f917be1d0c91e83930b620114c1284c90e3a1c64c2e85950eb63da28f3c75923cd615e154819f071561561a28357070d4c5e2a284ef0df24c5aae6c1a526a10206045935b0102054c09195cca92f0694a4b584589de1d22c1dd023040e4072a7cc4d9091150260d29714a71b1c6cc5a94f90f4147e60b084dd308946b6271950aa31b14ecc304fa38b0a18524ccc0ff13313e4e0d398aa9edf14e4c1d4f6b82c2045c9c6448b82c2122a7b4c62b0f053d962d686ad0ccd17ae028918d016e1f4440342418b3a0f4434a839d05d217aa073c099084a626c120407581ce))))) (q (q (q (ReplayFast.packedGroup 6 0x4447188cf3346677a085c53529810046b64801131d60f3c27f8304802325844a78079060a0f3c085858d0b0e1a04471896f12b21cb4008802309c261044318843255a56d44e4894d07ee676c213410b879e01e44a7858d0b0e11bc34085630fe2042ccc8890082170c1403c894f0216576c079410b8a821cb40088023336a042c7fb89a111a6264c33680fd1d991fc62a0872d1336576c7fb4563860a0db427fc0f300f111bea0083cf860a01e44948563079e4a744ac84ff11ce25f43968011004611bcca9975712ea66d4468810b0bc6674c4bc44ff80f20c142b188eb12b2243c0af872d0e1e13fc17f87f110c225cc47c932908de23b24b9c079060a5ba447548d9ab7e5e544d843cf92e6158c4df890f02be23ac03c89cb0a820c144c789a5079e15a446c49a9b242655a4c7d167137d25ce2c685870d0223ac2b1830500f2253c4b9866d138e11a44a78079060a24a42b188eb0b1a161c34089730cda271c480872d0022008c2379757135211242f19953336a237408589b901fa3caa4b9c973138e459c396975727fe26a24b9c35312b24484487831f222d23ae2b18929060a01e44a7858d0b0e266c4cb88eb13421a04336899b0e5a459c4c7975727fd23ae475872d0a964a744b9870f0242584423799b511a6263c4c98a4d076e11d497994808ac7158c494830500f225bc94e894b2f26250a2b1c929060a01e4270894f13a2112c2b188632fe6252a4e8c78f133623e4442886320625d0a494c30500f2253c2c6858731d61a044e888e3034a63ac39680110b0e15fc5f8829d054666a406a81cd0c2240c46e6892897e31384c20886323160d1497f88ce93a306ac4ac49c9928655144b746ff8e1a64ea182c6ff120e6534483830503421304981499d89a251c2182c907060a0684995473b862e0bfc4684305920e05bc487873b0aae01e4396872b09aa13ac4e481a1261a454c469899d12e6264c4d0834d0609272603c872d120e155c39584eb0e760db4483816f121e272403c473b920e155c03c872d024a1cec37f84f726721caa37fc6ff12b11ceec7389068dff241c39d819b033e4c3c03c872d13a21bfcaf796df06b2253c2c6858728e2615c345903122891bfe2c8857f2bde1bfa4e8d30d09822c6448f492f890638aa48fc3930022008c084975d093d246e07e942a8e77241c4a5873b12de246c58c873b00f2155c39689d109da247c0928bf0923f0e4c1ca892f253e247c9c149d192361cec2ab80790e5a274409284f117e3066494f872a93a3246c58c89d112992c662a299b093a3253c03c84472bf2218c95688432b6a21bc417886710c22194943870d0e7616342c3868b11c6677c46789610a6a51f418b93eb06f218e42f0979a92371cec03c891b13a225ac3a799d724cd27462c8872d0afe1bfccec89a303323ed24e4c92f134726844dc89d1120265a446e492f8b1a16442c3857f12d2252c46798cb12851cee4d18763266e14bc03c84e10abe4a74497886710c2246c0088023003e006447588fd11ce5f6439d492f925e25544d1c7630a864cda497c763266e14bc03c84e10abe219c97e88650bea246c94e892f29024d8c4c1492f925e639c469492f8ec64cdc297807909c2157c43388611236639c46d97d511a1247e06880c907e5246e1cb847b2c49244e29f993c80f301e429f896500f213d45f8491188d250d2487c551072e11ec2a096bc92071a14c2d48f782c2061246fc537251d01e603c895891ab54bc41544418a7e068422048cdb0e655aa465c71b30b5211e1a1970880f301e44b244278216109a1f0c3512dc901e64718079108e0f84b578511025213f41c98397258657dc0ac43e180f20f8442396af0a220e4c1cb841701ea156447b84453101211e4a7855911ee0f8447199eb10ca496c4d3816112aa4e4446744278cda3b34ce488ce87c31564213892f11ee01e44a780110046237c42383e1119a269c48b810b01fa232ccdf846b1226111c76348cb924a253c2c685870d0266ec48d43e187260e5c27e96d52d5e4fb4b7889130a2201a448184df088e57fc20b886708d620ec48d85e707c1211e4978427124a01e44a78847084e24bc46f891f034a23344d384e31b62245a423c55911ee0e4c0088397004606b427e96d52d5e04a44898511088e57e4afb841d10ca056431c9287021e51f4b02892080f324bc2ac894f0022008c00f801911ee211c46a8ed7120201e41aa8715121e1d3c58c84df1195243e2ac88f71a0a66da46ac8470ab223dc497894f0b1a161c48789a311aa260cb6486811221268ea9699bc9223156447b891111ab05841aa967d267e350c9fa84df10c62354b6a89a292230e4c0088023182a260c336960512f2043c604490f908e0584497896f25f2250a423c55911ee24bc213894f0a960044011801f0032237c492890f0e2a2724488891f0e9e361c48d99bf08d60aa448983b709be111caff8b191b02218c1a68855108e046c4664d878cda519c46492db2612156c46696d51225247e49288df129e0e4c008858d0046161c490891f2c0a5b24340891b021e19b4604c1031e79272638a855911ee0d444e496d512260edc26f84472bfe4abc431892110864ab4b6496e51235272646f88cd134e046c17e8c09122d269e1c98011004604244c5c5432d6124be3b183930b1a161ca4c8685125e) (q (ReplayFast.packedGroup 6 0x1f842559924a7a30024a3753bf8cba106a9a4c7c101554ce67fc82b91fd54516c8a9144a66f077c1775329821a3c9251fc10301f628fa993c00b28890bc62ed82f0a61f0aec7cb53038236547297fc0ff15954bce18880ff0dce3c728ffd1ff263d4bb62d885af25b94ad6431984099ab138426b8cd4a52f0694a9c528f85fa4aea930c30b21d1485e0d68f9ea42b0dbc874520fb1ee2de28ffc5af0e911f76372936b117622e43ee886128c947762759216a3971d1c0ac987512a946e62789216a36f0d3417551af802a07aa8a2d1c50b7a6192879c0432ba143463a4963b09ea06b2818c5b9277d408ea7182eea03f0d4cb679422a03b1a4c723500d86e64a64a67882c9a830434a704cf99a8234dc0f98cf8a0032e341aa8b029fef1df4a1d4ff3a3960a3a7edc52108f2144c8d383e708353f360fd96469f9301440d891c70f5215d4b284fbd83f65e14b234fb9845a23ac5bc4f659eca1fda7dbc2192d093ea60c581ac9ef71fdc40582389ef300d404b99c69ecb202cb4a4f2d8f7a206c1454f2381b209e2766c699051d39de2d686b90c2511ee2e6847d08f616b4a794e718d6239b631386849ccb01340394e4d843a5a024b0c77d12c1390623c847f31ad38c629084790a2652a26c8c4b92e45354e40387d10171339e1258251228e38725fed7df2d6a093c82a4a5bafbe42424b7c96f04b209741278fcc92df25ac726824d1cc925ae128825b1c8125a643c887b238e1f0c9fb8965800202ba4b0c5b528ad25662bc857b0d0525569e88a5b1db60b14791494d8d0648dc90a483183aa46bc41843358c460cd24a5c71f0e360daa19ad66b235e08fa199c3350665250e02880951b21241e39191fe91c739dc73848cf9cda233c7ea824f1f8d233e12c8253207516467188ce68aff05bca7841118022061422b811088df19ec4654111830a16342c885870afe04440088397072a10f40628907030a354c4b7843b0cd202cccf389590e9e11bc4b28bfd129a137c47198412862218c25a95b288df679c4ac81851aa625bc0088397072a10ec33484e1289e232496d984111c504460888968830b00440c2845507260e5ccf2418592b2004476680b3018a241c46780111d9a031448380b312b211bc4a5896b12c20e5c1ca88e302c2250c4b299cf110a61f4068886310ce21a425a843b2eb2462c43088970cd225340c2844d0bc64ca41b786a8928700442a983932c0a5abc4aa950d12853b360088397072a116421e496b802211644b5446f92b200441cb8f2d120e11bc22d94412d7202cc467c8cf09c6045ca1888e288df161c2c68011072e0e54237868308b210ea4d9c357071111be4ac894d12c21134796890700220e5c1ca8459087a238c0598ecd08de044c08b8121069a233c4a18fc92dc256fc4d94f2d80223cae062819f06b256824b5c39712b20e4c4b5841711c6150c4aa8ed989ae36c21cfc3d7073d3b5e0df8bbc916f0d4c45b4ecd8a6a50ba603c74f2fc925d62708c06807700ec4ba4ec7805259ea48dc4d71235391e29d947c9c5b00ecca54dfb89ba65121e4d6c9079137de2d198ac9be7096480049a18b5626826f3c2512cc1378e13491dc9bab189c7b24d9d80d236726e6c4dd305536b63669888937f1d944df4d87ad6600426c0c5432569354ea7f80109a0b5adc0084c09a39e160c9034bf1aaae5cd2526d913236d23a626d88e893a3150ca7e44e589ca60ca4e5c4e928fd267e26d899e9393137cbdf49c789c64e6a4e1c08d2b5126fe391932693630c2cc0849a58a86483a4d1c0430211268601d83a093370884b4249978e3a174cb1d49938af2161438e85fd308a1c1a4c7c535293d25f6090818292f71d94a4a4979abb2653a4bac5ab2b2606ba002c00500065a746e4480d8c46203411d49738b4a37224a7c9292ada6372494c0330155243e7f982011f7123e612d825d1c5917a62a185e88cff19fc86048ed9fea0974723468991da23e43448211041e375247cc8ed1ba64074109902291db23b447c81f903f637da47cc8ed1bc6080484748ed83ee07fc0fe8de691d723b44758ed903ee07fc7ed48ed91da60ec101820b203d23b67dc8fb704223ef2475c1ef03ea65da473cdfd03e63fe20c8c5570a5a131c0c848dd8af6657a46cd0d11e5a0ae487948d79bf636b415c8df291a71694b1a48d19ef6234434986971f5123467bc868f1eed1fc674b913304be402a39dcdc90ade59422b1c28d2372075a27fc57d27b511be29a8d5287ef4cac26892ec879f0224a4540b5812a02d40034305834e5e5a03cc10f004a049c8c240118afe161c2c8858d002225a403c830511c60f3c1fb894b0f4611bc94e896e85070a0cc8e446f92965ba44a143f7802216342c885870afe25a41fb83cf12950fde03c83050022238c1e783f72dd211bc27f929d134663f493a831711ad13fe39d88d1269225e2237c079060a238cb74853b079e0fdc237816107264b1470780f50db205dc93a87e510c24bf4c9a88d1253a2372237c17f335e265a1fbc079060a004447183cf07ee265c4e196e912f623644e3842786a65bea1fbc079060a654c1e7c8e3002201e4cf383cf07ee16342c885870afe25a4237872d2eba2214432925b07262fec9c0874f17d2109c4dc446f8e5a270cb73961d1361109e278926087ef5c341ad83cf034a66e21e7c079060a) (ReplayFast.packedGroup 6 0x55ec785558b83d22de2a3fd47f1ff20afc882557b9e260ae411b475b9b021d6aab5d717094a1e129bfd1db2c8d483602785c32b152fce5f9900f1b9e084c7f0507d8eba0cfa6cfc3971b3d415e8508d359a6a418a0f4d05717e607a483e909703de409a83ec1f1330d415e7fc8fe1041e07dc6e781e91f8137a65f98ff91fc2083c6e74bf397e637f41018de897e708245f94f9181721f4440d46738ae219ca21dc395072e10ec0084e73aa96073247cc8f92419395e1a296be9ca71b1c2e686ca8deb15143ac86f50f0d039e31180e69b3f0e5482b80109b27364c0fd81f91b3d364e6c982131cad36566ca8e53040239ca77ed08b1dfa0ae483e4d35849e3a4211bcf91046e34d476a4fd5821a60947ea4f51858e3d4299cc479325148365bc8f7f1ec244b40fd92731f5944b6c058f7e9f9f3f447e78fe0a0af117c21e4f45801e00840874f139e263d127eac75b26f13f2e27e986124be4dfc9e24f9d82a2521c8964f65802a00240874f459f3a3f52721c4f10cad38f67e58f649c670724329880491f338cc47c8f4f04b238f2719cf452fd638ca4b7c96f1c854146086957aa08b00fcb4c84a50e8540fe07d8f1e8caf1514a05995b0cad40e62a284a094bf040c07d8a5e9deb097481c4e679cce3bac82b82c12091399e7338ef505724142733c2c705763ba270ecee704ba3872714d0451cce09748394e1f858e3a125fecbfd049e095c7814bfd9c3e09447144a5b97fa296a7ecd95b25b93f3e126825120253f1e12682591cd13f0eab58fe09cb7189c356920c9c8701ac721825f1f85390e72182551cb53d9681f8fd89e275b1c7894e4f9c9e093c7e74f139f8e09447fa4d359f22094476f4d2b812e3d94c6e4cfd9a5634d467e4d69ae4e66226a5cf1326723b8a69acd3504b6357415b8d689a6b353c15b8d4a9a575aacad48d3504ba34aaad4c2b704be3572acdc1bf1fc14c7e27e86d9263d41ee2ed956111d53f967f2959b1df60af483d559b85860adc77c4fe59faa3f9476a5593822e584aab5d04704a639e2aadd0bd2147097c73c503fa146095481f4f1180163c42a9cce511fc2093c7e8552f829a407e01e8108846f08dc126901eaa3f17dc92f551d849e3b4aa7fc2c91df609347755065b0be401e80382c5058e3b8a803cf1f05923fe27e5cfcb200e09348324fcb84a23f2aa7ed01120b2093c742503b843649ca80fcf9d05863b9c12a8f029f3b5b1481d4f919de63b9c12d8ed29f1b0a04aea825b04b23a6a7c1cfb1070242f27aec5d32d0a3e0a7acd8f3070d3d367a68f5d1eb13d367c68f9103e23d327c6c1f503fe3d1a7c1c12927da45cc30b413385ce17640994ec59d8a3e0c80f98b1001a3fc27c1cec531da626c2be974b26093b167c68f83056e0aec15c8f9d1e926454762501fb1625c4480f5255b22a61d43a151e38b0a478a002c00524a9407e7c68f4905863b123c5c75d0a8e1e2a7c7c8bb0fd205d27c2c52902e247bc20e413383ca079c39381329e973d2c7c782b71f0940062a29164908340045be4805834a020c0a947118ec649a230fc54309de4b72256c35328461c4438984ad0e9e153429d816124ea22fc80f991f0fde4a1c4208e470c3e168412e8804a03f058480f54f385f24c42a6ac54329a91d863b18760a9e3069404482a32b9208ac2d98232a9d70aa4beb54e186b2615aa52cbe90ee54d1e28193468ea31d44a528772a7171c7c9e2504386a2556a7eec53b25ae53aa73ac76306812d8e1438b6280d725bc7ee904304a639d2003c17502ee04f4014816502c601ac0034c038a6e1d3c18b870d0dc64e2c60154d386ea209c41694cfa55a4b6ccc9549fa9c60bb2a4ace811fd6094c829547f856e0aec80b5477849218d40b9852c929f097c4a74315951a0c54560542b9cbe095c12f8fc6a7c313e438d93e0a83f13148ba92fa9f4f22bc3a14bd98a76507a2bfc3670afd2f5e347968c9703168c01a839c900330d41a98b228f37167c1068dc88daf1eec737456d840210da19ac09703e6094c19a443780522002040c0d301010cbe27783b2810363cc35a80cf065e0aac040826d1f3d020621b85b10d6a173419780cb2422033c040856d0f361b5cbbd8b868daf5dec7d3844b1701020621b85b10d6a1734197861331e6032c90880cf017e1b5c0404bcf98461e765948c4318265434559408182220204bbd8f9716fe0c24500479baef62e1236bd77b124d0cbec7984370b621ad42e680cf044a0a64a1e942b0c4e39c46ea8683018a104cab8879b0f3a348c3028111179e255c6118b290b2a12c4627925f065e1b5a5e7cfa71ea638fc7b8825317ae2f64226860d179d50aea3b947f05b62f5ca158bd0a8ff50f47b65477a87a0314a3b8f6d17b32f3458b84b117b151de062943d0b620d34306943107660114a4e8f6d05b62c5c50793b515413db603a8e3d1eda094c7a7546f8a861812a27c4ef09a550c62a193e4886f50c421b85cd289e1064a1b98a505323752a27d4310872032ca17944f0b9a1ad4a3782990c2616b420c546f9baa1062a27d431086e50daa22c309331d51062d982250c2550ee6df8fa51ea60f4c01d54378a8e105aa18c5cd1ce21062a17c4f907e550ae2258fa68adb50dc2b684f30c1d500610d963c890f16e413991468797121c1e584d709ba298a9ffc311189d4fde27595aaa7b7))) (q (ReplayFast.packedGroup 6 0x1a125f6c0c517d94e66c959398a7f303149fc53b181fa137429c955527561f6431c85f508320e646fd53ab81fa137429c95550fb2496c94394a4a73349341b681ad266b12040869580a64b63a451b52ab93de54b4514524d89ea48ce2348564a39736c45b44fe782c203f426e853902ee1f9497e996698931bb46284c43b1d2287a3edc2fd0fb6555259bc34d327d289e6238a271ee6312459b8c43253a3042624cc47144e1bfc6228c490ec60d9c3d084bf263531269198c4b28a231227bec309275531e632e86c48fbb14ec07d87dc8dff1bfcb088c4496cb06749cc46ff944e311c5b28f73188a1bfc6218c7918960d44cbc4c7982de15042a88367266a45a425f84c50e4a577ca074c43b1d22c9a5b2ca2716ca311a5f8c275048a2fc25b2cc4516ca65346084b6598223dcc94e8b3798964a5459346ff988e289c6248f730dfe311418b8c43339a2cdc92998cb16c92cde63c98fd166d310e18b8c1124a62c9c0d086ea8dff141c6238c49198a53a46108a270e9e1bfc593994d18853dce6628c209e430694bcb4f178d0e4502762c08f17cd395e093815a99af0eec3454cd59ca61a2a4d9c343053a26ca669c3431f3d334629385290675333e3a187190e0d331662295710356311265dd3cb182931162838c42986f13f43a3815931560bba585c5170a4e105a4dcc08b2db5141e2838ab092a30d7cc9f450792a2141c4dc8b0a96c71924c5b4b0b96c62c2a5e9c30b06f12e5636c878a96c720845934b0b96162d8a3c5c3470f152d8e6108b6331ce2c9a5b1cc4b188e30dc9d34b0b961630845b18c4b18225cbc6244899a6964b6c44c855e96c764ac5934a118cba284415096d3063a5ec2585cc2132422c2c5e982ab05ae2d8c7bf8199164d2c2e61099210cb211accc082d70a8e1d7423586593302370c5ca8f971ff206640df8b0a972b0c1c1798b94986f0d446084bd3b30a2c9a4dcc507137225425ddc5b30b7a1d1a4a9c4fd24b64a1c4a94b8388d6537a4dccb831372308494e8c472762312a5c1c9b9184230448aa918b10c6221462349b993724a745c18c3718422f4c1a38bba97a714d46228c4b17a622dc1a99776986f26e46108bbb17eb23d4b648fcb080648aa5c1c9b9253a26e46108bbb17ea308427e8535188a312c45b835331825ddc5c18bd3011222849e18c3701ea5fcc3f094be97eb4a749558c211777312c3d18c4894235b4c8e2981893733084c748c10922b110c008450792a2066c59389b9122a2eec65d8507034a0d5c508834318922fd462388850dca219494397c117a52fd66678cd319a22fd4442924d10ca0c8c94380750edd2fe602194da8a0f0694381816106ae14d4bf382a919ae33641c388850dca0d0c4328f7d17f2496c943850702f132ee5dd91c918952eee5dd8c490e9e4e046234bbb868a28461ab81a5070d26e648a83570252636c15781a531b1254e0bb924b01ea1b648e54915922a254c48a8c11189663ac624980d188d26de1ad940892a7066c593853502c2254c608950925f233524a9cc05182214d438a95092a8a0ce426f8ccf0cd219b465d81551989245648a9324922f53d43a1491583362c9c48a853502c2554c508874f18912456938819b0a8e1d741a292f51cae3dcc378864d122a254c63c89b9136e455c97d963b21d217f417a8bba922b193459b8915122e455c97d963b21d217f417a8b0a92a70d14aa981a51f420e341518ec492a32ac451389512a3a2544a718a271fce56cc94f9383019e0314068810d12a64c24437882f1842311461b80fb06125f0c2258f21068e2f4a4a9c65927aa3084984886310ca219c956925b188e312c07d83090e1a55345f485e12d361e424a8d4e3144e3f9c78b95b3270602cc06289512612218c432884324b630846248c45186e03ec184889d08964d7446049518d1a64ac6108c4b261221bc417886725fa2194943925b09c614d4624895112a603ec184889d1c8e0de40ba923502ca09740149444ab673f9c51394e32b6653a2a22c0072c453c5e38f85470eba511409899b1253e4e0c1b19461019e0314068810d29be30846228c3701f60c242258f16a88b15640d6929d021a56cca228ca4ab673084ca08b26ab53112cc39557b90ca6102a71cfe729c6547e0cf929eaa3b312429a971b188d53a694e8c4aa9c7289ca718b272612219492d8161113a3122a71ca271fce538c1ae875d068a05bc9c1833d068a151c72b96310709538e984886524b614d459381612629537e32c922b0d964e8c201951ea9a3133ca235325a4e2312a389c2fd0e253f9e7f38ab08e270d4427183730e2662f27f3ca27330630426e9c66d2c1926761548fe68e27140ca6846eb933a4caa0c3d4df31b105a608b83530e9e612c36f86eb0612209c414882b253249448c59743250e4bf4254871302ce05a40c3947d264a4e6c30d804d00565012172c1f51ba50b8e17182e529c520160838804a5431d3ccee92a0a82b14fc30249a1a9d2268236ac557056a505436a9936a5ff079c1774a3f947e4bfc4ee547f9c0e40141069112a8573a4488a825720c537e612b8df8a19307a44754ff593620c241838a0a9fd7138c91a4e5fa856415472f82531fe93f9e6f48ff91fc208440fb900f31563f027e9d47f21923fac16290de9dab386ca8e8ed49c8b39147e9825d1fcd3e8e2be8fa29e17) (q (ReplayFast.packedGroup 6 0x237e38888de92b725b446ac111004919be0b195170cdd1dae2a3865928e64e8a337c1630cde1dac51481030eba23523b5c1630cde1d7407e876b11ab285c93f476b8cde058c3ae876b0cde058c3ae93a30db24ccc609476b8e3e04c41b19383253e518406780c501a20044a6f46e187fa10fa337c1630e221dac46a895b145e03f429c8c51229e246c4318865255a496c2fa8dfb071e169c60c9383018a0c24a9a86e126ea2fa40ba84b5023204540b2803512ce30fc337879092b7256c76c8a2892b7235429c84dd0eea3124bd388650bea4a1c6fd8e47073226d246acc5f0e2e3b6453348599bf64a143b9476b8e221b743b58a7119ca1ebe18495868ed73b64533876b2ee1058e92681628ddf091413d44a7818a50820c2c30901fa60241b984b511a9058e25387110a72120462c8c4d12ba061426b914f10c62194421925b0bea040c36e88a506e254b40bb8175182a1bbc3708b2b0a1605940b18035270605ac0598c4d12b6257c5158309018a54d461d84b3023210c4337c7af0cde21622bbc0d5010602249a982432df9129e5e8871124f615dc955914f10ca17d492d84d70a72040c1b8952d26ea2fa41cc850b094e4b8c59252ab965205849fa93752ed21f84bf988a1187149ee629952d166105ae092855709fa0664b71927b02d655625e8cbd110422f4438892ab26ba453c437882f0dba6304cc28b7ca7230d34c91535d8dba45b4c9152ab98a6453c437882f318266145c64f1b86da0d44b458b1e986f1c7c0948c3686731c5419c4bd197a24aac1b68bd1035a1c4478d935d229e21bc41780fd0902043418492d927f60de29aecfe716513c6e629951116612f46388935d17a228a48a7886524b6218c42186dd143e4e0c9ba80b30a16374c0628a2497a31c449ae8481021a15dc07e86dd1e36120408695c9270603148a7886f105e219492d80fd0a722fa49c8850b094e0c24be18f15068e2f42ae4d14f10ca496c07e853906124dd45f4953525b2142c089834d094e511c0628c0e9e37304c9c18309018a1a1c61c866d1e354d7651895c918a6306c9c180b3018a453c432925b10c6210c620830926ea112c9ae9534a987151ca6155f7810a2f9aae4c0fd05fa046c4608c52aaff2daca868c7ea93f049c03d815aa5c7151c971541d86a61e4a9fdc36f1d8536c63a787e10fd636c21d2d6230832106c1d2945ca7eb0d4c081879288ab115438453c9b1822e329d8c4d30bb6630a3bac5390ee9373695694668eeb1dd4a0e8dcca757040cb2445c586a217140b0957f27ea29929ccd8cb27964e64afb527b824a13f438f92c331b24d6c23f80ef293d47c698f9290a03b11a420c4db1a55a22f480e879493131d148f88748930b1f4405b48adadda2c7a42ac5390dda6134a8d47e78c2623aa3a8c351143d15de93d96110ea21c4462f857706a63dbc51747e582c24dd22bbd27b0aee65345978751a4f658443a8418782521c7c0c347518aee49ec3f2875089134f2424447e5ad361d3cca6977113dd1d463888a310e2f13746d846e98b5a36f22bbc57718321c442bb8c5f0dbb040cb5545c586a24eac4fe4577a4f615dcb4d84f50dba58442e246dd915a2c7a2e2d8cb115a27ba2bbc7110b8a584438886dd182a15dc51e46ddaafe28c22e2cc1b09ea1714598932d069a040c37694e3319d171645693b08aef05842a787110a7211d407e84dd248a3dbcabf811702ee1b6436e86e9131226143f087e50fce1fac97e884f112e22f49cd813f1bf61d441b7831300d20e645ce93fb18e60f341e983d710aa1aa42e287170aed4ec659f89ff08d24ec293dc71124f555564fe8313162549ee1b688df02061204b4e927b1db2229436c938b021a3b440d69383018a034406786872b92315a93dcc510a721204376874f1b625dc4254927b069a583451448df82065a74b55955502065aac46f8c7cad570bccc6248df91be304ab4ecc531db2317ab4dc6ed24e959ee6288a29263e49d2b06c71f31a957de4fb89ff13fa66b44f855c99e5e3cf434c8f08a75703f426e87da8ed71d3c53393ab0ed64cca388c711253a5724a868c16ab931c44ae4960d2bed55ce1a39572abef57dc388967b2d1b54b4596567bb1ce5722b30c60b2f3959263768bd8ac8f591c62a48f7816623dab23c2891711588e3319648ac1b2d9459655ff982e455459655f78e22313a90ad215220d4b5696a9374ab934a74388810330c61204cbf55bf81aa032cad055b9868e18d28aed15d05693dde0678f5686d31c9c1b495b89eaf51c41b384d1288d2f3e1b3816f06811c463889517179d36d67ab8f77040236d2adac30705e62c12246c53902061232ac5ca110696072c1ff958aab6724142ca42418b8209028bdc6d922f551d61798a36a88b1204086836d035a4f6c4f8810305e63b0a9edc0fd06123b0a944d2892f4d4e6626b84dd13ed1c469cc8711179d49b60b0937527b645ea388c4810e213e4e2c294448e231c6c3b1879f2b6649b438d87630f3e13f4a3a87490e0e1c442c58f92ab6715e42bd8f939f261a12ac0c2891605555676c8c18aaa7176c8e74bcfa7322f3c38d84fd0e8a551636c92a2aa3b3b64597539da73a2c5a292c525031d542628c818e979f4e641b698e709024a745e754f586da12045e754e981b21062a71cbd91051536ec388c7ca94b111c52754458b16) (ReplayFast.packedGroup 6 0x28a2189c313330a06649208967069a0dcc41392ad22da5bb4628431394ca51d497b8a3682cb14640af9340827b0bf460941198e3e48f208ac0070662257c0b78137188a155c08a8971069a0c2496c4115a612219492d8863255a31142ab811502620d8c9c180c50232654407d84b517d21e44b4983c918ad046638f84ef08f24c2443292871aca1b64189871f09de11e49049022822b1c4c60c87132612219c97e8865250e496c43192ad0e9e391c6b285a132a203ec184889d0dbe044c25a8119022a12bc0ba813d02ca1e441a680290c36511c4a0893d280a03143388c0e92bf001c1988c4512be256a4b8c4ef08f21d742a286f90a5a56b4668834102ba0d1c917496d89de11e438f84d329da4f041e2495fa70603141e4830912bd0f269c180c50791257e3c78687189a65f461c495b81f60c244af890da6ce4a641b984b509524eb2484c0fb2d5523e647a96af230917de082934e88e710f4008433188820cc21e4c4ef08f211ac2ab871f02624a7c9c185f709a50dc62ab816f0eba650a198c007066211cc1e483710df24e8c293922a87930f244608507135911cec95837106da11cccc2819932462844bff447389de11e4235855711f21c7c098929f06c64e0c26984730bef032406080cf121247041e285f70d91242630397b491f3314c47c80fb146123e660d8a310baf0bf4ac14331800e175c0928199257e661427e855731ce0dc46918d810a863f5c0e7816f10425084c9198172e82256c0829069269e126c065831b06620cb48eb827b11f1230627786f9277521662a18d81134e13bc23c923b07461b74c1285952a0650e242ac4df14451b76232978e8c57134c032822a8baf001cc958371146205bc23c85430bae18ac94f938301a2314c62c8c4108960c2487a462b98a64c2443392fd235a306a2ebc557018a11649fc8ba10bae25c22e7c62b0ccd11ce06294d127f10dc62838ccc830b0a1c1b788c119bd058e18489fa800f06141b881a709ee2fdc0b1847306a605840b18371000e1b7442a93751902496c2e7882927662f1a239c371034e13dc5fb8163000e11cc5b9871110a911ce1b881a702c6001c4109241069a1b7442a8c80830b001c08181630a720614c4a8a2c830b001c0818481021a0dc41b6847302c6001c388818488e765348a68472830b06144fd464789560602239c1a11d850dc600384732d1a0dc44108163000e1b7460b437188e6058c8a78865250e17d492d8863255a210c26b80070a724dd4285850d254e305c94f93830166034408180c5091a191c1b88c3d0732583c5098c308f670d441a98b3a8ed71e8c62d471186a62cb2323c539145a216462d448d98aa374c61e4473800e313a0b1c0070e223172003c1632a2e191c0b18473000e1234a96876b17ea53d23b5c48d2a5a0d4c0b084fd0ed61c7c936937510aa1b6492d8747105218241b9830717811dae1a9950d10aa31f2246c7b30ed62fd42468b69060e2f4495e476b8f6612343b594f503da0db48a7886f105e5eb44b6448d8ed21bb444688bb25b621448a7848d23960e6426c8b510c0e022cab447b38f661c7c9c594b10db24a8c58647b38f661b7458247b3a962134427e98610c1212041538089046a08cc0ac8043235e043a3b5c6dd1679191e003847302c61c44a8b86468cdf0c7419182ea8c8f19bc38f938b25661b6432381610ed6135c8bd938a8ed75b0465f46478c8e2daa337d57f0c8e543460d46478ed6248c4928fcb0206191c2a3866f0806111420d476b89fa12043b5871f02521ecc2a8996f27e24e2ca93860105da515c9d847b396621ecca968ce48f672cc476c86ed0f651f9604493c28f675d9c936476b9662545c3b58ed92afd1daea868c828b8b2da4c658b3886274ec4177400782c611cc38880070eba0c4c2e28a1706a649b22e2d3190eba285c240810d06da06b49ed92a313ed0c4e3ae876b0e3e4acc18981611fce294cb6193a286271714240836d13fe2c5407e83132a2e04340d68ec28ed71dac61d8559288917161b6860929561b642e2871f21a24cd22e2c5c50ed73f9ca868a3c8b8b27fc9998b3e800f058c23987110ed631243d980070fca27bc38f914f10ce4bf407e891b0db24f8c76c955516ae2c4c036813c800f453c437882f10ce4bf4432928724b6156429c85c511be2cf44f88909121a2c14a3e80fd06260de40ba825d000d1ece388816308e61dac62487b32a2e1c7c6db8353145261c48fc8313178136de1b681ad09022da44fb8b0d01fa1dd41898ec30db2578c9f18b512bd201b46db47b38e22058c239876b0f6631227a2d3cb143d3126a8b8c491bf654445184dfb9db22dda624c53917862dac533831302c203f426e99b29877545c5b547e58f466504517476b8ed6453c432925b0fca11cca8e4bd186a6547246fc7a3328228ea3b5c71102c611cc3b588df32de2c945948f6f14512c961a98b2891bf058c23987b3aa2e1ecc2e28b3929b628da2e2c711273217123d9c35106a62ce23b5d51718a519be80187b30db20e643b5447382c619bc46f8472936b0c1c5ce496d85ae5514ab9496785e60c1c5cb495f86a2304a46fc16f090266144109421094e605c0f1801111bd257612f8e3691bf66140cc812509fa055ca428f4524aa032c0668fcb0c8e1b1c47c863304f111ce0b184730cde237c24083632c19)))) (q (q (ReplayFast.packedGroup 6 0x12b200bc135002e210408c85350252058427784790c8e229c1b983071719191e38f834d05de2e349d883071ad5046629a871f0bae04a444c88f502c2022408c82a70c1208d41e782330de603d408281070e6e077c0ee859502ee00948f582450fc2496c204918b10ca02942af80b30c8d210600b8c528857074c08a8941027a04d400b88df108226f426883cf01ea10aa420c84109a224344c783ce91bf250409e81d31376237c4dec9bd0f462cda4dec96731fa314246fc4ef0c121d1c36c9275166d210662988df136a0c1c42049bb822a250409e801716be074a4dad2531835263e63f8ce501ea14ec924442b86a625b4385835302c210ac29d92432845243626885352c8a0f3c07a9249297e31cc92d84df2af5237e29a8161114e0dcc17989b48f5f63a463f41d3822a250409e81d3026a2ca43d7871f0bae04a427788ad11be47c459748df88f20db41a682ef16064ec418385111ac60d2c15096872b82073a456c1290e3e175c0448119054e18241e78235092e041cb6981d0913300442a98dd08f5f005c59845d789de1becbd941d3822a250409e8135002e175c08a81d28c0311ac9df41d383a62cc41a88b2f0a6a1d3cada900c83a714d42778089054e182411981d316623c6c30087af05e62cf23d7c60925221b643a3870b2c8a4abc26f8b348c0340341b9874f104e20b444c8b3c8baf2ce45b4972f16d504d600b81350c02046436c89bd02c2175c93a835314ca1b7e08b830924a1175ebb385d68c03005c09a81190db2180436f8b2f1aca171645d92db0b891b7e29a89ff29822dda300c9f7078b2dac07d8309164a243209ac135078a1804c7488de8c03257cc748a3c8baf299c8c68ce4878b5dac215918d264904d609a85d7078a5cbc58f45d793fe1ebc59f45c5a61227ba1e2cb3d0e2627f21a8cb1f06a22cc209ac9f70b8a2daa00bd29d002e04d41e2984f0a6a0584c9f834d119613bc1b688a706ea0a04a5186010d5a562a1e2cc1302c2613cc9f834d249e2844c3d4135802e613cc9f834d119619dc33a8d05165214d4ada8373105a4b6c2af84df16464f8437986fb2b65005e46586770cf6341438d855509de11e49dd86f30df64b2400b8021026a134c95983c4827b250408a813d0bae1b7c456898f18ae1e8c62c498f978e26ec29a8c5f06a622dc1ba97cf29da263c61949bba7161bec36c93f111ea04a427787a3137626e4b018159186a03d44e48bd910c92f1e59b87a316bf63a460d498f89be11344e4898f10ca044c92d97f5079d22b608a8941027a175c94e86df115a27d6c748c14915b2cdc45698e9127e2df4b0198c113ea303259bd8e9183122b608884ef31d224fcb018c0d1392218c432918b24b64a1ca5f80f5079e52f497485e90226048c36c94e51fe25f041a68bd127391b7e59b8b2b0dbe26ec47a871f09de22b4b01898893774fc4094871f09de11e44cb956105de0bb418d8d78915b4e2c36c8089278653b407a8b2f17b226ea36fc6df16be5604ada8379104e20b495692db13922cbc4568b351246580a5afc08916bd1b7e5b886df16dd2d7e597853516be15844e48445279e2cd25afc863255a22b45984b3596b25cbc59a4b3796564a745978b5f2b022f1c36c8b37327e0d341ba88292b8e2f625fac1070bd12f468f58025048639d25e3d2e5166d2d7e59b860d2a292cde59b993e8c3f11e42a184590802187c302959f072647aa59bc34d163e2c8cc6789f5a57227224ddc86513922c8a45fc543305a588ccad45d7822a175c59488bf1376337245fc115027a175c5948137117e27d4b3d8ce493eb175c09e8115165222fc9c586d924ea314a45fc1612ed610ac29d98e918fe63f493a88bf058e36c40bb45d7822a2ca494e98e9182510aec748c7c827b04541b681ad027a175c21589bd937a257c51749bd8f46257c518442b885627f41848f96885727bc595930910de20bc432928724b6218c956884309c614d407d830932a2227491a8be906f212cc25a850b00d21dcc140869301ca03742158fb328ce10d45af45d7965227d408b85d719ca0d4ccb649bb937626f42568cde93eb4c94b3d8a668baf5d9c8c6413d822a250409e85d713ea4a7462149f5966e4ed22ebc13d165e4a742eb86d9021627ba2ebc5d713dd216626f89f48baf4ee407a85d7163d04f66288b29027a2f1c37987630aaa21645148c2d0612139c7b54bc786ca285e2778a138a8626b69dc95ab2b5a03acc6d413d94525bcc0b08117027a49424b8d3c301ea25b6a5f818324b612acabd42e385c60bb2256c53b02c263f493a84ad058e490a4afc11732a125060038c44927b0c2448646dfae5e3052338c6d9023112beab083308793176c198c4791b02150c189d17731910b5e302876722ee4becc1a411588820cc40038c45022a0db418983c917be5814022855708f205bc3ae8b19024a66140cc9817020a471495f802523ae06e46998f6d068e0b5a1e4c31317be03d40b7855712e20d8cb558a1e86270c4c29a83c9024a66140cc8821094e490495f8011069a12bc338900d0e9e3062338d185060e24aa257d72f05e61c5429a8373301220b407a92db22fe157c26f8c3287930c4c2578671143e4a7c9c180d1019e03145008a25079228ac144844b216119c62ab8a1f0e3e04c41b19383236a03144b644afae5e28ba189c3131042) (q (ReplayFast.packedGroup 6 0x1be4c5f4897b0fe555a3eec095125117ae04c85ea8f6703fcc8447a3aa56001a3cec2ff143d1e4e30f8a1e8ed714f4275855108f256b49fb897b2f5e05c409682f1830a1ca4178472b82e610140a547118e42240a354c3170bca5fe4bcc461f800e0c5c37287dd01f614345ec8fdd1146518a273ca27096f13dc98d86fe82c704146904007802e001c623813502c5123623184b73219058e0b1861f091a139c3d1879c89cf139c00b87b30ed61caa1eec5530e5260d20b1c4e70f6614d400b879302c61aa4094861f0e561c4445b853509e2005c2a1896d06e603d4183849b247605641cc806901120f745d747b3802e1e4c59647a38a8a117c32c93e48f3b005c61e47938d5220840b1475bab8209e2395c6a9002e4a7462e46a9802e1e7439587b302c6187c278848d0f2614d43ad8b3b116e25b41b980f5060e2e6404481592926044c4e194e50d5231c23adc75b0e571e743c781630c3e13c400b8557024a05bc0cc92bf0f461cacc0b8fd701ea041401296ab12fd12de202923b0746118c08284b6908305bc3b1836732062c64bf8479d82c6187c00b879d09e2155c092816f0332639c95f87a30e56605c7eb89cf26f51aa68c584df2569187e00b8007188d058e00b8a2d1082005c30f86a93282058c38892ba8d53187c420801716ce0c240b0811706a6494230fc61f0d51210600b8a2d108204c42ab8007002e289c23c929f06c605bc9c180b3018a034406784e7112e15143ae89bf0a5a640c1fe930910c6210c0088479002e30f4b078c3109da4fa41d4945c912f187c24686a9261221949438863255a005c62d874f1c8e654431c84b528f21b1a420c61f002e31744848c168c3f4a7430f84e7002e305c516930905fa4e4a30fc61f108121a653693b516e521062738017145a4a3c60b461f86de139c00b8a2d2b0e305a246c48d0c3e210443484e70d52005c3888535112e1c441ba88b71659225e00380170dfe13c4b23808912e22cb2434c79d10831234410861f091a001c00b86ff02de13c409285570e5650840cc87a3302e02f47eb810512c600923f9cce318f62d9c9e58ce08f5f0e541cb891486ef1d8c1bb47a3824a06640ab479d802e305c3adc01731d22cb230fc75b002e4a743c985350c3e0584be488a7319e305a3c9c01716ce63a463d475bb1ce1232323c763179e56e42bf45d79fc2425c15b9088891b12342eb84e7002e191c596994118b9187e00b8b2c8baf005c51684e7091a4a7498488632316005caff448d8c8e05bc273875b002e155c00386ff08f24c242eb886305a24e0c421861f016603142a2875d0a5a0ff42468c5c8eb7005c3b18377145a175e27399830bad1aa600b8c5c8c8f005c516461f802e4c244318c17270602cc0628c5518ba316c61e844b2905175e00b8c1689cf005c62744b3a9121d1a215c71b0bae1bcc21544ad85320372215c71b0ec65dca1edc4f50aa20f6a1f1d2cf2b822fc21edc33117ea47aa0c2d17702ba16520c1c53d0ad104d62349246822b02349cb4017a49a045400b8135128213bc2a286f917be5814989939f0726060c38f938b0bae19647ea418397be03d40c183db11821e74c71898703090f6e5ef80f50df252ac46095b5030a248cc62890a830b58141c9931683072f7c07a86f9295623044b381832ed612b4b02839309de1be49cf85452626271432c875b26f1060eb02839312324c5a09ec2b91f1504d600b8115000e04f46228bdf01ea230409a8183030a5ff44b6418597be03d437c84ef0e3e1d1ca5f896d24b60d4c4148865318227240c29827176506163068c3483072cac5ef818306da13bc2a286f90e3e1d1c97681290a6a5814022847903a6195c0c283db0c260f8c58182ab2d0d0f6e47a9602830b074c4df875d09de151437c871f0e8e178447a81292c0a0e4c30685fd115e455c58b8b2322ca0a1c26f844d13926334434834d112e0bac35483230cd260b20c1c18517be6094b028393008a4c9c8df86f90a8a13bcad68535118203d438f83db297e496c432855f09565e040c143dba36e4ed20c2cb2b17be6094b028393008a4c9c8df985d0df2151427795ad11822f7c07a871f030a0bac1a6893d13dd06163ae89ff061210ac95d8b1d069a0d1c19d4135988a23045ef80f5165204d466f941d03a65da209acc45030a2ca44608bdf01ea074c09a81d30eba13bc37c871f0e8e178447a816117be5814022839917fe0a1cbb397770fe620ac25584b31076609c65f861f07b61124663418596520584460818514c2337c1a986de830b2ca4460818503a71be43c5418582c22f7c07a818506a6507436f8a18830b05845ef80f514ce2ffc08b86df030a0b742739827197d04f608a8017000e04f40e9864717be03d43c9879d86a625b23c9c53511822f7c07a8793182a52fc92d882910ca63042b089c9173a112c63993e718ed1e4e29a8bdf01ea4922323c647163e2f7c07a96aa8c8f2304598442baf8620b496d89c9304e2d620e9c8c117be03d40e9842b13e912b60b096f5301110ae46087af2ed62f7c07a86f902c21e4c143842b0a064f4c3c58be28857492460941d396725aac5b5413d8a0e1e7209ad7692839046692d92870ee252fc36c92f0802f04544a0813d026a074c2158017095a046429a88b70f460d4c1b98307171512b6456868d18a263f418389311266) (ReplayFast.packedGroup 6 0x3d448c83531246047c1b4929d0506312c236c4f10fc90a0e236811f253a047448584270f4603d4003886f105e2f4c140891906a6248c1b48c4b171a13c42a2828309362f748e283472acd11b6213811d0f4603d4491811f06d2005c23686ff09e21f94213846d023e4a7408e891906a612c608e890b10de20bc9e48c5888db047c94e8427023a1e8c07a8007121621bc4178bd30502248c48c811f10ce2184432928708da12c41b445e5ab62352a258c3530616317c62586e509e21dbc39987e50c7217845c6979d2f6e2002213c11f253a0474003890b10de20bc5e988650bea4ea4185842710ce2184270846d002e12c437f85450eba2cc459594f7050e1b64c978b168963109c003811d121621bc4178bd3050221942fa93a90616219c430925b10c64ab4270846d06d22cc4593870d29ee13c42a287390db24b9c2f080f517d21e4433484b0884f047c94e811d000e0c2c270846d084e4c44597442788da2cc208fc11d023e109c1a98918884f0474485811f0f4603d4431918b22aa109c2f28c15023a242c431918b22aa219c0038369127e0c2c4918c112806580c60645e5884e047c08e87a301ea242c431918b22aa001c1b4830b1232248c4da834d18225034682893f27ae4cf2213c11d1216047c4338861000e13841858919136a0d34bd1876311561c2c3d0411f823a242c437882f000e11b418583731e36047c08e890b10de20bc003846d06160dcc43285f52752109c58f846d023a242c437882f000e0de4433886109c25dbc36c8b2b050e1e2c58b442796620d346828905164d047e003846d023a2cbcc068b1e823b001c18583690bca213c213835302c2001c386815725320dccb7b98092efa140c3aa8753104e20a4255811d023e03d436c97432972496c91c85c102f2166c0188095267a248c4d589af2809109e1a9842702c2001c0ab892332ea5df466580f50db24d7a2f2c5e5109e63a43a8484f82ae11b459446ebaf52001a236c369109e11b4375836892af00440628d9f1b0d1bae003870d024a055c08889570616516c0cc92bf331911b61b486eb121621bc417800702fe2084c73846d1835267e7eb980e92eb42342419094909f648c1a689188f3b4bb430842cf80160b3a2f2d29d0bc91d460ab8c128dd70da40ab98e718a517960ab8c52896311ac32c86c486d30db40ab8369035a273c00344998e9e26421b4c0070932155c1b48157002e05bc2588363270602cc0628a2909c2242c431886510ce289442185f510c20c2c98893a929ee28bc51386d90eba11e42a2852d07fa18d4b078341144613b4ad644b1800e12643a889bb29ba179224cc369093227c41b1813106da28c439394612329126624c84b1000e26ec485886f105e1e74be144e79eee1baa258c157145228c4515890b10ce218450f8007002e139c420899f144d1266507836982ae001c1b68369035a12c21b4c369109e26ec485886309324e0c05980c5144a1e5e33695a88933001c1b4884f1376242c43192ad0ea2287c3cb82ff09321a5c4ba49cf81e627ba427c00713761384485886710c228ac00383690e1a005c185931111ca1cd45178a270db20d1c32d90008bcb1d4442744b1896227ba1b4c5e51462273c00389f502ae0db41b481ad096127d64f78369868e1a34c8889f527065e2c06293ef06d127d61b3816f0ec61e9c003830b1376242c433886f10c220bc5e984e105020a2450f8a010e1e501c39c8a230bc25d1a4e7ca31253a139a2f2c5e5000e055c1b6817f335d17964e785e493e34f5451849cf868e498400349c985425f5a4ddc1571451213e3ce83728bcb055c00384e7253a27fc5358a7114ce0c2c9c182a10dca22149c080b3018a218c43288670a12295c421928710c2583c3b7873314a618e4c424569b01a27c2273c157000e287c514980d145d069e29c81a7000d12de26d86e3091112765038a0888db0bfc1b9939116610b3e20294a8834f03f418b9277096a4e1a0cecbe50e69055e09a801702ae248c2734157800e0c2c09a8017033a055c34686ff09b614e408186e7059e543c24e945b037a0ab42f185e508da12dc0d384f70a821c3c6b78a1517665bc463944b7821a352a236d611026a005c3818007033a055c34686ff06161b9c081810d1e390676003830b026a005c386945b09cd055e0ab85410ad211b20abc46d02ae11b409a8007002e12dc29c93a926e2213c28688b926d60c145b7415789ee04d40038125033a2d94996834d02ae4ea4429882f1375055e0038cd902ae1b9407a94e3137511b64e48007026a005c51384db0a72040c373830b2a1e0ab416781bd021a11b478a8f1d068e1df4cab825f331127260038135002e289c08186e706160434b85490596622414bf849c5aa860cf2166c2cd29ed270e1a390e891530dcc454986c937b0974ccc49bba2b2001a4c7c2a72cc1261e1b68ff492f316645eb497184aa34aa4b5c25d12d5259e38f91fe873f16741cf494f812a253a4b1c65312f11f7612f87dc92831a548af493d8402392224cc499000d24ce3b18bce8f3700b43cd4931805e37da494c59f1be5248ebca800692334e9c0034915998a2b2a486c4f117e9242e4428006802f1cb400b467b8cee19d433d80110b292426a4d86750cee61a4008925e884f109c00349038052616246fc58531a522b66be8d7a9133))) (q (ReplayFast.packedGroup 6 0x6a600380fb109e0b5c63584e92d16122a0b2c2db03520594220830485c70a740eec1a5071905960d481dd02ca055c62983e330a20b8a1f1c16131f2304a171ccc502060b5c60941dd85b6059462781a902ae0774bca8cc4852f109c875830f178107760d4815702ca0c1462784b106ae0b8c92e89bf0eba15141a1833702c604a427886a9052e005c088864f22ca1bf41f183890b2a14a48f582451dba46d40ee807f0c6e47bc26691830d0e114c1f946a9970a0c3c87442e38962314c627816118a2150c17144b1868643a462782f9182511060d289b287b747ac01291772e250c160b28a2885af05840d1933f0fc22fa20d4c165085d069e20d80df080a4d4a0b2c9a902c9068e1aa93d28307001c60f416582ae05940c181650eaa655a0c1d9570352334a0b2c1a305ba060c08e87932a2e05940b08007034e30820b2c5512d5e23d41ed834d05ae14ec094871f02c2001c0b289530cd224643f788f7318d060e16e811d0f2614ec003830503061bfc081951b096e13648b38c8c86930c7c19282ea85c714ec21386e5069a223425888bb01ea4b0216bc53f0e3e04a427b855108f20f6c6c0831f0636459c16b82e283470b7400381a31851069e376992726e9068e0b0800725f2302a0abc1a70346055c2208b29034e068c0ab844105b604dc1a483c50d5260541ae834921d20e141868311052e2efa354c349026e1aa41a480fb026e24fc4ad810d1e29256e2a2834901f60d640b78f2532664bd249fc3112be11e4609b87908883655c1a4813701f6110409b995706920f1449f84eb325a2cb249fc34912470c448744157834e068c0ab842e90df1a1c48c8f3c82af001c5e6886f329a055a48ccc250cda307a485c4013219241617b90e891471be4086486f81f604dc1a3844121d2213e09b8311229911067b49328871345dc4e241a3834e11040d18b2907120b6a420c3811f2d20f600481c32bed0e261ac8343033e0a741c4482f87920bba415c30d05ee2e5a1e4c47907911e463c88cc48347244c0d1481db3c63312400c34324391d56cf183430789068e07d81a3026e678c086870316c23cfa0d1c1a3026e1d548288cc48fcb1c34cbd4755834656da220c755085e11040ab47d9800e30823c9c00718511d560d38723000e32e465b87518dca03ec5ec88a30fb25192391c007184e514461446eb86921aa6c2883c48c8f0da4609461f800e30920d3c1a705b512c6278812923724b9c39186d105d512be0038c2682cb1c7c3a7853b025213dc2a8847907b60d343ca88c324b64a1c92586d912f60594257874687b71c7c094917d08f213dc2a882eb05de0ac42ed806507b5069e25881a71452066c59444b1834e10be0038c22884f1b941bc43c59a8233121bcc53b26990da617c945a85bb001c61542cda9224eac46141a7834e0d0c16689ef03523e7a166c1a31f3d069e08e97a102af001c590411d9442001e0ab8007023a04dc1b6817f035a1baa00bc729266d001e003811d026e069c00b82cd02ae0db4cd742cd8ec6242c437882f10ce4bf40038535023a0c5c48c80fb235a1e4c5e9834d1fd655340af80690bc2084c94e82810f4e08cc5be4017834e005c0ab811d026e0db40d6890b10de20bc0038535084e0c5c07d8bd31fd60a040348b172f865f5c59542cb8a8a4e820dec9a313a1005e0b78557121621bc4178865103a496c43380070a6a109c08e8317026e005ca9a981f1232187c07d8bd30226289c1a68feb2a9a05d4140819700d2178416682dd0eba4ce431a8341055a0b2c0de82352d4d0b763aa842e859b0a0408e80fb02de155c2138007062e0da43ae93390c6a0d0415682cb037a5d54b5341a7859a4a741668157034e0b7459441a7802e047409b81a7000d0b763b1836702de1e9c3a88555084e047400384e9062e055c42093392ed2191c1bc82ad10564bf4a85811d000e0c5c1bc8829103a20ac0ab8c1501f63df4354954d059601a45cb85e1037a08c2166c11d02ae0f1408e8137000e005c0d384b127064a7c0ab811d019e030405e89570ea21d741b1816f3206155c213800709d20c5c2a293390c6a0d041578025059a5da416e819d0db20b6cae18fc2859b12c40ab811d0ea21d741b1816f084e155c99c863506820ab42a2800709d20c5c62980fb059a1b649d042dd800e047427484b505b91e4e485886524b614d498a811c884f64842134791821a03f479241a7944e1b9c0d34753a2ea3352213c4270ea21d4c3c88007023a1e4cbe64791884e1d443c88753085f4a749c180b3018a242c437882f10ce218443192ad1086001c08e84e9062e0de462f870d29ee4fac8fe8c3f0d421a5c21747a3835a3e5a3c8c791084e1c9c0038751023a0c5cbd292ba8f275eec5974791884e1d443a98755823a257c597890b10de20bc433886110ca496c43192ad000e047418b837905024e0c94f80d118be1c349f580fb0bc22fa441e47538ea20474c9c800682830c5c0a08372884f04742138007062e270a258c11d02ae256c62944278ea2109c2584751823a055c30f8c508963306430f811c86d3047409b8369084e1e4c60c44279216219c97e811d000e13a4a85436982ae047430f80fb19ca5aac63e4283a3325f2a08fc1c504fd04762138369023e047400b891912461e8c1a980f505061bfc236929d09610a0e213811d0f46) (q (ReplayFast.packedGroup 6 0x52bc4828c66891b2e8c18690e885af106420b85290b9d093616b834504990c1615f81bf0ee5093616b81a7091a0934662871718a1093623c8157034e0b5c182848d04960d5c07d81370dd60c343aa871f09de1d143a489670db21dac3b994af049a0e04112821f1da234941738495064a0c8c2e78f6c849b13bc38f874508f2092c1268723092a191c7fb87670c5a100cb4f8fc32a7214b415b8259064a3a023b9cbc1161a2f0c0b09280849b092c784824d2816262a126cd4b049a3b8a3b5c4ef0e3e1d1437983573226155c09899a702de20ba3aac157034e04dc07d82d7060a1bac24687548dd721043754755a7fe069a375c24b1e3e425c99386eb1ff2268c8a482af049253f2323c24b12de3e3426ec3232021093612683231ded12cea4685ce860b0b5c1a281a705ae0c1466284dd091a12cc17b8c7f2a3631f2259c1a7026e0c14086903e860b0b5c1a28157034e0b5c2468137049612cc2778647060a0bdc63f8c7d1672058494086d90a8636049dc95ad228e3f4a182c4b302ae069c16b80fb04963c7c3918ff90dd60c12391d54f0e6e1d0a375c2591d09193e29d825b04b23e3c3b94647834e0b5c24683590c8e20ac0cf82a30715191e16b819f1f2d12de3368c388967069c16b848d01f624fc25984b70fe61d442748c7d25a62da225bcce316d6668c67244b3834e055c16b848d127e03ec09b819f261a133c26083592b42564478f838b1346042415195bf01a63fe40228dfd07e643d40df90ef07a62eb2246c0fb026e678c08681ab1da110be17b8b3a85af069c0ab82d7085e092c1a580fb026e123427a928d286a1c7c7b48745021a1df479d80db1c560974784448d800e12342598311184d12ceca680fb026e001c09a8a2709ba1f945a4816125aa4e6a246c007196e65345a68823026a329216bc1a7085e493407d8137109e3c7c166c1350219091e7af81c90086054a0d3c64f02ae092c0d386eb034a13f412395cd059a1c7c1ab812927da61240c382ef1ebe11e4c289843276248c42bc86671a790b3627e81a504960b5cca380890546525ca448127059a2f9a16bc4fd04960b5caec8f5f24e612ca16bd2cb21d2401416282c32232626c7924247834e193c37584fd034a123416b8157048e1c7c1ab8129252e6124b8a828505dd109eb4393b0850b265cca4424789fa06941258247328e0224a448285059b2eec8a34285848e13f42134247868a13f40cd81a5049638cc12384b70c8e0b3460a8b97050a566a166c34506aa0b343918bc1177a14ec31d92a08e4706fc17a8fee859b0d14125831d06363f4ca7e86d90599191e1bd9737115a402487581f1058a0b345cb44b7868a092c1549715063a0c6c7e994fd0db20b345cb81bf13390b3617a8bc1263a2232123cb39161a06fc17a8ff8834f193c24682d702ae069c6028345048e0d5c37581a5252e0e0c15182cd198a313c08185390e1a1b9c474945b1f560c3c5de42cd868a0d5c0d28383054604a419b875d180a092c2788e431fae532403d80cb1b0e47ac19e8635267234c414bc1bf1709091e1258247052e390c6628c4f0e1a191a14bc297198a313c08185390e1a1b9c474945b0bc25fb404482a304690a5e62784f1068a109cbf690e8848f0d145319995146d069e327829706ae055c12586eb034e38ccc24994709e22fe4b9541a785ae123432782970dd6055c0d38cc5020614e43819297034a41947e982af021e020c02294c909aa546c6708cbd0e1a5e1c5aa88e8834f0d5cc898129034a092c27881632c3a46142a194c9071605cc20281a50552032c06c80a5034e091cc034297896e0b5c246864f1452066c3aa82cd198a0a5c74844b785ae12343278a2903361d541668cc5052e055c12585430e4612dcb9b8e92896f5874486854308f2069418d831f0642352c7e981052ec201e42028d090a590b3629c8103096e1c541b48355059a338225bcc7d096e31ea14bc48d0c9e28a40ab824b08f2150c14b8723034a0e1c1a6876b0502625a3b5c24b2d4640f431a8332852f0b5c246864f1452066c3aa81570496150c39184f1034a1dac1c582a32e6e22b480490eb052e07c45df4791824646123b5c24b063a0c6c1bd901104b254e23aac48d16511c8e278940b32b63d0a37ec1091a951bae2468a288d531164200981b0c09193e217848d8fea123231bc6ed14ba29b2295d51b13f912c6b088a20891b584408e42d785ae314a22ecd811131109ea4b808905465f421f1c90d09190b5eb0882dd12260b7416b99e3078b0d141e242d794de0b7453886e533c61c0c52f810d1e7d06a6afe819482cb1cdc802415785b6109c0b281a907c604dc0ab86eb18a1055e213815702ca06a416b83e318a2313c07d8b9521f9109e0ab816503520b5c1f1813702c21c5c8c6889d334633143f588bd111a1b6462784ef069a284cb9b43e3b3c60d0c3c842d782ca06a416b8c52860b210484b42d785ae648462f42d78e2e20720d4c15702ca0b740d4842f05ae04dc09a810d060a03ec0038793286a4c6422e886e860b001c38b8c2085af04dc00382d7144e208c61342d781f6045c09b80070e460b5c1a68c2706221c349b986d9336a0d1c19b876a85af045c0b080071162140c295870d184d06a60ab8165000e0b740d48c6701f60b5a0d4c1a9060a03ec00382d7122231b2182d68b2319) (ReplayFast.packedGroup 6 0xfbc48841f783ee43a23f5c033265e24a201bd0a1006e1fac365911522221a7c55a49678c4224fea999898910f176431981eb253a1a0a01bd11521421fac888869f200a096c2d285f3205a07bc01b90630c4218fc441888710161fecb4a800312e500de850816721d207bc12d893f12e606bc01b910d058a3c941f697fb223124fe12d87f70ffe471c3d8961b2cc6441c43fc32d0c8d1fae88a90a1200a096c748827f00661fac81685f322261a7410389292c5e1ff430d86210f8e445c83180af0126464a3f5c0332142096c0b381ef12e61ff43e3817c8be762ac0b3417da3ea172a0b3d0a11c0e05f43f58167049617cc8888e911a6a18b443f911304260f6445692071d6522b6014809527125dd4054487f9c0e42840be87eb02ce092c2f98d3510fe40b44568967222d22b67488029190e200c3e180a90126051a43fc62d0b72086c73945f38496103c8868e911a6a00bc31685f3222e1abca1e8eb3009a025405487c50f8220dc3e58f872226173405c878788421a122f9c62d1d22103c886802f082221fc88986b925be40ec816804f03f2321c40387bd00de1d743c387371159059e3f5817d1c0e42840b391111d2200a405887c50f8e21f43dd881b127e444c10983d90d4217cc14a99d500ed24fe0be87eb2142381c0b38e91005202c43e287ad0f82202c49f89bd20c658542b98a15205a013c0fc81d8942b1ab42e686272802086c3a58a13a2d61a124dec7eb02fa428470381671d2200a405887c1101624fc1348967a87a038249fce91222e24fc134984701c1059e207910d1d2200bc05887c50f821f1c3d688370f76202c40d8f872226259c816804f03f2321c88b816720c658542b981d892cf3a44207910d0ba6086c73b83c7073a15c4b0a95f520c51fae0be8e0721424454748802904ba02c43e287c10f921f1c43e87ad0f76202c3d8881b27be418c4b3911108321a7cb0d87eb22261664109965c8fd73a4412e802901621f243d887c10f8a1eb43dd87c71036202c9ef906312ce444434f961b142640b402781f92cbe26f43f5806e9427086c8e2496784ba168488b816722261a74109828e85fb17643198435294e4a7434541678f9600a435985cd10463acc026809512ce40b40fc81d51f9201bc14580b70236059c17e834f24a1259e2e685b327de086c8b586128b43627c64389790b4616848169113221a446410d80472e21193e8e3881505260ccc90a42e9b1163e1c17489908b53428490a8385179905f670390a1200a00b41028a131d22431c0be910d0162103c2db87c50f821f1c88887fb0f5a202c40d89292c6a444c2b785710b5244643278ecd222e37544b38d75287a589c75996512059193e2079111072642848639005040a5ce476691170b9a588c368864e9427381c8509005040a00b488a825b12e61ff43e380b11d21248e3e287fb124528260648f9e940f00b4b39879a93ef611c69a487f8d2e21fa4fac0cf1f3d27c681689d183fe43a24e7c21521d127160fe90e892231acc48849c381a23e7a4ddc20f21d126d6350937e936759640018dc8935f381c886988b135700bc2ce8e652b12595a4d4c21121d126762bc81e693231a3cb2a495b806a256c05885710b3a1f04889880b3142259eb0a906292bf16e4137905c92bb0984a1e495b806a53bc0584953812a3f340288d52927f418c04b9658924740140d78203840643a2489c2192ccd24462e68227278d05f674880292142401486382050b5605f4058487f842633dc831862d07ae1674b2b887b10fe1fe43de8929271240147598269240d24161e888e891ef02c48ce989c91d31674b1b48bd8b3263fa417c097012a20bc83148b1a0c24442456cf25027243a244cd29d15510676386819c90df082c874484f841243a219ac33520592106703900528fe07cc2d68dbd2059172e0668eb280a7172c02981d882d305a4925938f309520beb188eb290571c54b7b4823886a45e240ec71d2dfd1fceb0f902c8fdf60a456a47eb85fa43a23f2d88b22251f86b478aba896f12dc6294141869e05023c2ca83150a178c53d4773acd240b23b5c21f20591d56874900531ee0824b348e068dd746a4b2c41a78afa162c33341658a765e7a0abc157049a069c09b80fb1e4a05ec993824b1d220594ba2864d200a094c124906282cb092c88a878504be0592327d0e90c8f0adc865448d82126174b99430584b23d22166cf9b12ba3d220bdc24d034e04dc0ab80fb1e4a0b340bd8755060a1bac993810d1aea35e412582a3091a0424c2e81c901de4014aae81bf1dae1bec24a8bc10c76173c88a43058eaa055c0d38137049a03ec79282cd060a4284323864f12463382327c0fb1e4a092c3a8874f19b6193c31d90052e8a4452182c17b02ae069c09b824d01f63c94166932704960a8c2468109039203bc3b59005060a432a3b5c1370212067cac8448d8496010c2468e908eab05ec391c157034e04dc12680fb1e4a0aa4375d0c7264e092cba291490492629a323c157034e04dc12680fb1e4a0b341258ce319ca1b9488c8737218d1236802825f04a644540a3906282f7055c0d38137049a03ec79282cd021a35d46bc824b000e32ac656853b28a21d3c654848d194e18ec4c8911511765d143f490050a86360433385cf0c5a057c831825302f5123600380fb1e4a123409b810d09de)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x24f443d88351f0e502c886464f80d2176410b81e72332012c886988b1f0e00bcb0c4155a22a00dc00086b50b9a3a440aa864f28821b6c000803703da16cc31e906304ae059e04b802902cd193e0aa80010eaa00da0aac001006e05548168e910b9a1ad488a817d200a16cc11294410c7a418c32786db9c0e0fbc1f684188c9f013c01485a90f8a02ba31ec2610c6639ca057c09704ae02ba2d4c3c70dad05f6748911504be00cc99798dc82ab00dc2e680010d6a35d46bc821f2d22079c0328063243e15ec342840108b258ca01bc001222e00dc0aa895f1c0e05f488985a9205a0804748882f00522444b3545a982fa444c000803702aa257c137821723323a44886988b105e23a2221cf5510062714b35417d82aa00dc000826f31e1055601b8001200a05f40aa8eb32c6257720aad00502aa444c221902d03ea00dc88b80012ca6200c3e18e91105e00cc0544443a00a05f4aee8155222640142d48037222e0004b188eb30c6a3a442f7821d2d0a177422180d9222210944378a928bdf444c703947f115a0f64c45840f222105560be90052bba000401b90050b5205f40aa902d222e58c47598e91105e00cc05487c50f5a63dcb2941558b5a1aec6de8155002207ccaee438f809a02e20f9d2190ba6087c0db85ad0d7618b496f966f2d52497c4bd417da00a07cc8318037222e188c0be800083e740140f985a9006e4014889859f028e3a440498033015e1f143fd886f1b9107ce8028037222e00040f9838e82fb3a44417817c83e7000480285a903e63934114920e83e700dc80285a900021aec31692df0a8e58c475981b90b5a445c6bc8e07005a3a448fa87c50f5a17bc0f98841205a05542e980110e56051a2f7cb792ca61daa2d4c037222e00041258265071f3a44831882f0c4605f6c82828e806f445c0009115006e092c0be838f20c609547f19004871f092c88a82e904465a6482e91a52332444c2bd85970b7a40b4886920722320e3c759805113a206c434785c10c36593ccb1880310e2215c36d863c82fb00dc1259117222a16a40be906304ae3a420bece07222a00048d2902d0bde444c2cc8201281605f22f7c001234a40b41128e91233200a420c80d31d66025405487c50f5a2714b2945a9806e0ba688a900504be3a420bece0705d2443201bd117222a000401b911312f2220c405817d0b52381c2f7902d0c9e418cb2c80971d21193e111826113a22de22f7d1a520c6484c2e5c0cb1d6516a60be911712f222243e38883238e16a4436902c8b5300048d290631d22025c01480ae82fb05f488b428f806647ea0bec68f0c364014748886f2c5d00de88a803702fa61d4703417d80023a44014817d044a4694130902d138a2de20bed90720c5059ece280ae806f40140009115006e381c74880331c9a032c7598095015e1f143fd98f731b900de80285a5222e3a4401b902d200a00b400092111d6647d43e287fb109e637201bc04f03e6171c90181d8800335d46bc90a102ce00dc0be91110b52172c01f85b90e76444c350828f049607340f68219205a00048868413081a34d4a1e8eb30c9e3f32000c5c30d4216741e88000851f42840be91110e76444c35085cb0b5200dc0b38e910bde418c04b80ad0f8e206c4d4828e8bdf16e401f8269287a073475982190fe500062f7887910f6471c41a81d900020e7239dc5cb0b5200dc0b39699044e092c3a58e91078e0fb44ad910c8b97431c80290a10b96401486390a102ce16a447b902d03de1cec8318e91006602c43e287c10ff6202c6e48571275d1cee2d4803702ce4284748803301621f143fd87ad0fd63acc47b902d03de1cea47bc5cd13351fae0dc8d751af2015447b8e5b205a1d8c0f781af221a0e4c02091eb23ad16a60be9111006e059c85091170b52092c86390570b7200fc0e68219205a5a648898e91308e3acc21289528b53445c3f5817d222e16a448986c9006e4444850869904d22a8a489c03702ce62843f5d0630c463a442f9d615012e285440845a9a14240142d485cba2261fac74845a9a00a05f488890a1222e1a642d48eb30be633c481645a982fa444485091170d3216a481681ef1d2200cc7f980b08b5323dc0b3417d806e059c850840f221a3a4401a817d007e16e42d4824b1a6a5a640e69113043240b42e59117287a3acc04a89111f99172e0b3817d006e16e401f85a90496073410c902d03da3a44207910d006a172c75980952ca62446bc280a88b9700dc2d4824b13ee42822d4c03702fa059c748840f221a00d485085a9222e0fbc889891120c6025c05787c50f5a244c8168fcd0b9524460b3817d0b52445c1f79113006e16e401f8e91081e443401a90a104d203340e68eb3043247d47de902c8b5300dc0be8e91081e443401a8411081635d46bc86eb20c609a419985a88dd7025c37580ae82fb00dc207910d2142431c4918037218e3a44207910d006a05f40b348f7844262ca01bc1672142445401b891122261a744de91111d22097447b9117122640b4504d61f14123aca47bc59912f223dc4448003142b1f1c05649bda22a244488990a10d3a00dc0b38e9104ba26f488b8913205a0334b0f8eb2937b44540b389111d22428412e911312f222243e380cd1d660254056491182ce00dc11390a12d0240b40fb891092e720dc8ec491182ce00dc1138a8a87df) (ReplayFast.packedGroup 6 0x17b62d482a300b516a60008007205a445402d81ed0b52444c2e185990c3a428434e8e9104ba587c75986db0c8a43a414a8819011221f452183110bd91b6e00080071352381a322c0cd0d95187688a85a9222640b42e18001000e016c0f68e910db6088c80290e904be63745e687f70536471c30e869b22220334b288eb28c3b63743ff87b104be166442089230e5e58bc322861d24cd1b6e748902d0b52444c88a805b1c0e208c36d9113222a22c634d88b08db7381c49e906304c21b6c458493d8002001c12b8bcd053607da411ce910b52444c816911500b607b480298dd0ffe217c504893d1d66034c88845a98002001c88a805b03da16a430485fd1452428452b86930d3e445c8888e9104ba2f3413f827b044e208c7038eb30052297e14588170f863eba52ed0a10002001c88a9063314e1884b1f4a5780b616a430481f68b530004003911500b607b451490a11d2209742d48819051516a600080071452428481691151d22097402d81ed179a09fc1138e07051e445c2e68029009e43a4b9c81c3038a1eec2d4806f230604dc09c86b31f3e3c940d6985d021203840c5802301de523a514c001000e445402d8225200a3a4412f8a2385322f32504d8dd0ffa1f1c12f802d1f5d190632085710c8924de8ed8c86926b08f48ef487987ae65647c347578eae5632141c02d2d2e234a0fbc61f1569016e141902d00b607dc8898879126a428488a869d141124d6141888890f342840fd91150d3a24dc0008007174a24d42cc8e0710f222245bc828f222e3a4413d80290c66587c9068eb307b2622c88885bf322e28669a1926e911342844f8911490f3381c88a859921421a740008007200a096c1f7c02d282d07de141902d00b6428488a81f710f2381c4448b870d3e1a4c88883ef222d222688a90a113e207dc50a487980b6000485081f7222a27c4003887914324444147911711120f1c1f3910d1d2226f4b0b8b809433013c0fb89f1000e1a7c5de8155052a445c40c88890f7616a41e3807300ee00ac8b7930890f3445485089f1000207dc00390052446234a147c69302a9016e85091150d1a0a3c396805b22261b2c2e1859903f638642f68eb310f2471c066886d1c0d016e85091150002001c4f881f716f2016c703987504fd016e0fb89f10d1a055488b86b322220a5440c87fb106e234c498876b2009015e02b805a93a346ec7e6428fa976428488a8001000e27441478e07222a42844f89875142b09fc5bc428f93e21a340278155222e0a5440c87fb11a6401414785a91d2127c612e8e9093a307dc85049ab807e5c424d4d1bb10d90a0e88a902d1d2226a414189f1200a27444d549f18002001c12f803331ba2de43fe829d0f7a2e945d189f11c0e032c4a78eb293e3013c039844d11610a0e00080071d22445415082a9179a097c141900493a30a748cc8f9f01b610624dec04f1cdd26ae000800716fd26a681698f7138a381c87481ff133b61d4889499ba0ba5a642de874292f3256c3c4495d89de13e48d3478d8a2e1e324adc51728e5256628c94b692a72e940038a989247329c0038af0922713e4c8c928b19ad244661188f7800e2aca45ec063243d223e94e9690911316cc8e947278bb258f4b4881e706be1c9c03287a10a4e18bcaf348838b7e011c0e7829b03a121eea2f993090eb00244ce486f90de442c1ec8dfe90df0f441e98e0290af26c44c3830d1489213e3dd888e9083170c2cf85ed2b4a58b2401ceb11c2e097c75047f388f2513a3b9c5c30bd91d56a1891a68e771bcc91e464f8a864bb22f7c55504562f9c86191d48b97264c3a14455822e55ba1f6d29d10e90a3e2e685b30c2902c68df82ec815b115425e95de800702b400180b082ab46ec64340938126380c10790e28127084c1088df4806f16948cb88d2803f0f5c4d54001800200dc0aa801f12be09bc2dc8e0731e2444c04981ed0402073481680092cc9024e000803702aa007c13798f12226257c7038e91105e00a4327902d009e024c207911107b202a4bba80728127000401b8155003e09bc4af8e0731e2444c327872b2059007e01b80010eaa40140aa80370002007c70385cb2222024c8318e910066094c14787c50ff637240d7859f221a444c11483ed0e95024e0aa8037000235d46bc8265028e05f474880930a8e104c6ea910d120a444a2e5c155006e00046ba8d79081e10448868e9102fa418c129828f2ada06ba0bec6270d620994a3b875d0ec62564333401fa00a0004034817d205a007c8318e9104a60a3c3e0823d13ea3aca00fc155006e00046ba8d7903720994b1881470c6a3acc748801f014217bc2d685cd28d237520bec069006e055431380010d6217647388683080205f4b19929d03d505f60008155006e176473886b125de114c7488eb30dd217ba0aac03700020554889817d0ee61cea057c63f233a02ba0bec17d000200dc88a815522261dcc7039669044640b42e180d9083216fc8cc99970496418c31091e50b951fae310825723c91dce0aa91130ee640b474880290fe63acc04a87eb01511fce0008037222a05548898e91005205f44ae9063015e1fae3e287ad10d91dce0008037222a05548898e9102fa085cb1e91a51d66418c04c88bd0ed74714886417d82aa444c01b8001200a05f4a3f81f50ee51cee703966913e11cae448910c8db7)) (q (ReplayFast.packedGroup 6 0x1ef4322ce6f1d210a5632281ed1c0e40b40278001000e00dc85090310f5644443d49117108221bc88986a107b20a5474886d7103121be01b86271cb6210485081ed009e00040038111051620643fd87ad03b215bcb1a9005036a2862420d0a1104b092ca1e8d348f5719148168e07046642840f68001000e00dc3d59117190e471c40a828b049627da3d5c627086a51ea322c2a30c890eb62d685cd075a39c2395c40f0e55191675981ed205a381c0008007006e4284818864522221ea488b8627136a444c2e68e5b0d0a49c41d647a98d3224da322ceb3205a42847038037206207b400080071af235d43d486450f56445c6438807238e1ef440a828b0496208cbb692590a8e08743bd4823878e0f9c732802f22191eae31385cd1426183a322d02d214204443d481ed006e17f4115987f0ef618b432247a9a05a381c0f6803722263a4421bc437081e622a322c6451bc51dee000800720c634d449a476b842e09bcae74755a43a5d521afc6270bb21a0c1af94a688e721bc239472f84d2611a393c62724411b6e2ec86270d0639c422c87268d673a941298ea087df0fbc6cd439f805e0e7a322c20324be3e9a30fccaf000e2be230dd6191f0d17b628a877b087a12f49dd44398c4e17343a58685087250ba2d4c10301fe27622d0c555066511ce8878e0107ae44221f7cddf04a6371a1cbc59f07dd04ae095988e872b0e541cb847288af18b40dc934330b50876316821c85fb09a43168e7285071824afa42779a5e354412c8d00843b1d74a3b42038de2479a09dc5b52a4101467b38e368097497ca1f403780a2000488a8007006e012c8d290a1027607b410d82192226381c34e82031d22097414a88170f8609dc10e8eb284ef15d417e86cb2fdd087601490a1222a09747d74203a22a012c028813b0436444c01b91a521421a7400086c304060e341c2834d189a0d640d2821d1655080e02580510276086c8899115006e469436190a10d3a187c000413b80a200dc02591a50276080c90e96908407012c01b8051222a445c74891a52142000400382030ed508769da8a2a8407168c349825d313e4744148413ba34a080c2ec813b1f6e16a2101d1a5214200040039115222e1a4c6129115234a428488b86930002001c36189f10522206440b87ad10e261d42d08e06809700dc028821d0406012c13b85d905065c1491b428388ae401213bc20303da401488a821d2142000488b869304b61694003828d102e21c4c4f404b840607b48029115043a428412d803700a209dc2ec8457246e221c2ba8f57009601647038283026e485a22bc1ed222a428412d85a50002001c34687a90d961d542ec805903d64a7422b4277843a000400391152142445c3498c25222a087485091170d26080c0f6900504b6000400380510d86088470391f711a5080e8029115043a428412d8a15200a080c850421da00a09dc88a80370bda3a4402885d9043a381c0f682a7246e15d45048eb28bdb014410f9113222a445c347861b03da58bc748427780a200dc13b80e9054204ea13bd005222a445c13b86450bda444c34782a9170d17b60289115242239347598e0714123a4213bc001000e19145bf4037a22a35e46ba8051006e1a3413b85ed21421a74889821b0e5d17b613b80370d1a44546bc8d7500a2085c39788b1222509de01b868d20c60004003911500a2401412a85ed214209dc34f869d0d262f348889113222e1acc0f6838514ba3acc8f4835f322d1ace1018b788bdb1acc15185ec8d67418c88a900504aa191413e8b788c8b40143228050806f418c000800700a21acc0f68037042e086485098a71c0e3a4430ec0970052588414a40378d6607b430e911520c61884000800700a2401412a85a50db642843d59117006e08d402c83850fff0d5ca084037a0c607b488a82550c42088401b47ab851a206440a87fb101626ca3d4c1ed0002001c110875587de381a36dc1ed043a00de01b8e068d671b6c359906304f64664886911511263a4236dc0510c3a1acc154942b170e0a7436d472f8b6606c60d896a88db743a469f9113042a381c82e899b0b7a63d460046b3a22a418c028900504aa1acc850827716f208141038e073156444a359c61d20c6401488a825500a21acc3228b868d670a7c5bc8645a1d2082410586448c3b18740008007314e09ec5e64645a2265a04703461da0c600040038c250002001c88a8e9104ae0a845e645ed8002001c8319115200a095413e8bcc8b931b34b8040938126427484582151bc916a6b1e888f01c2115e22b96428aeb4a74a53428f9eca52f20d8c5d32cfe019445e413b8bb2223c91b40e98bb2619a02dc5790af65a940f34053904a2502028c05b03da000488a902d000e16a42f690a10c3a3a4412e805122261a744e88eb333361b6a028d11521423a4412e8001000e07b40288eb300a6089c7038385051e445c2e6863306b648dc345868d0c161acc14a91110eaa2064886883707a62e02029d11521423a4412e8001000e401413f98dd287a1fe488b88170d260a32028c25d036200040038d731aee07b402880950516206440a87fb0f5a1eec3e598dd2ca2014c0ea80b7200a15d42e481610242089c70390e900523b1c16987a9027604e407487aa8493092c124461d8bda42840008007222a016c0f69063314e188474880972c51) (q (ReplayFast.packedGroup 6 0x1a12025c02f044a4014040800100963a420ecd061005d012e0038253144500be01790a10102381c00080070096444c1098b7e809700bc01b85ad009635d46bc81b08097381c850902d03f20204000800716fe00be01781ed2142381c0008007006e07cc888804b22261a841cb804b03e6444485091130d42020400080071c0e0f6464583f50732329c01b887b0c3e0e8c69a86ff179a11dc3328cb0809707cc01780370b5a07640db85d304364014874804b0c5a47a494e87270876165415886468097020402541d983e6444401781ed214202047038001000e40b402787a9222e21045e681d9040a418a0ecc04f0002001c14581d9102a15cc40593af1d2107ce4e1802f81c200bc88990a11d6607b401b81f30b36445a0f9c1f32142381c759804d03da000400382932fde4fbc1f6842108710a4e2ec80370c4e01340f6878705f907ce01791132142381c75981ed0002001c01b902d136a1cac888402f9d6607b4703802f03e6086c802802d214200040038e91218e297a0f9d0a11d66445c01b8e07009a00040038d791aea40b42e381d904961dec316829525bd00be7038eb3009a07b4040802f205a086c8508001000e012c9f784211d22431c21a404b8002001cc85402f8b9a00dc31385ad2142381c759804d03da35e46ba802f072a012c0dc82050b2a37543ac854728ed012e3bd90a0805f42842e680370c4e16b4703804d03da00bc30781f3037208146ea8547081e012c9718010840b00040038037049609a40ec828b1d2240142b79323103107ce85081ed0ef5020610282a9040a02046bc8d75006e0a4c1af906303e648443b5900528fe0a74748825316f107ce01b8d751af20204102829306be418c0f98e070726273c8894393852602046bc8d75006e16b40d8435f8c5a099402d8667052b151c10e41f39c0e02041028eb3052a445c3d781f3222601341af911107b22504427864486bf081470380811d660a5488b87af03e6444c7488029052107ce01b85ad1b7a07cc8318099078e3a449c4835f0f7107ce13281f286bf188c7aa42958526081404086db006d0a4e15182048523381c759804d006e103c886988b0c350a0e0168e9104a658b43fe87c71f5d08160408e070002001c01b90a1052a1a341af8293040a084c80291130ba61ab435c8e91222e44441418eb30e5e418c69a86232a7a5852141c5b90d1a001c0268095084a02e43e987cb109220541488d35050611441e3861485270d7c14a808105263acc1c6963d316603443644293852a1a348508e070002001c1c99117052620543e58437222660bc4d74437809a00dc35c9111084a02e404a8e90872701343468001000e00dc35786ad2222444c1ec83930c890d7e221911706be07b414a868d2142381c0008007006e10dc88985c119ee3a42221c35f03da0a5434690a11c0e000400380370d5a08d439790631d2234d430e435f83da0a5485080811c0e00dc759835f2226110c88b86c90b37103c4d744439d6642841af911303da1a340008007006e1abc88883d91d224e241c9c7bd10360a4a1afc1ed006e1ab41c99116852b4284703829522260204000803708860d7c88b867322220f6434b8213000e0a4c6268c2f10320fd443e87bb2cae01dc2cd891b07463312339c9c3088517068318397b08e1cbc125839720090d7e1af83848887428470382952226084c00080071d66110c88b85c10d2e26bc1498819102a21f442e86d722220f6421286732cad1b5e20780368887381c75982950102176401b86272142013488982130002001c342868308420bf41f684399d22092c21ac0951f220a2a17ed0a10002001c831809901721f2c40a8d3505150a568508e07137602042e98e07052a0bf421a91cf086f020410d8754886b428488b91110d3200dc2d685d31d6610941c98bb707d6184a17ec2fd1d6603441c642fd852a445c01b85ad0ba6428400080070726184c41187bd10360bf4145439384364014874838510fe4284000800720c640f4b254295806e0e141ad8e5a8103020415480810d1a40b47038001000e42840fc8295126e445a14ad02d1c0e020485082952226170c0fc868d009e0004003937f1d6620940ec429583f2000400380370d5a1ae488b87a92221020681680812226381c1008155809e055488883d90dad05567488e07040210da040c155052a381c81680370e9658c48318081222e188c748882f0885020601b85ad1c0e57843d58e5b138a10d421c83930102249c9c6474b82aa40b47038eb30e96445c8309111138a109402780372cd6201c3e880b9105e3a423a5c03702aa0a543a5916b0f5717347384155852a40b47038001000e00dc85081f90f56445c2e38c871012217c41a91130d2e055417e85970b6e622cb2b4835a14207e40278001000e00dc2d681d905fb0bf401b47aba05a0a543d58e07214220d488985c3104a07e40278001000e07668f081d8906b42840fc804f0002001c01b874b078e210479686448f57381c85081f90002001c01b8eb30f56444c2d683e7222e321c8e3881505160bf682b82fd218d1eae8508e0703f200040038fcd100e471c3de88150516092c7038e91218e4e248cc988a87cf00dc313874b0b9a284a017c3c703f20f9c411910d0f6e1ee401791c7106a59442b7839c852b0a8c14a4437886e00da36bc86d100e) (ReplayFast.packedGroup 6 0x1d74c8180fb0a6a001c6138c1d2e060ea427686d92b5a0bc2218c007260e309a165c75d000e114464b94f711ca1b641658c90885b1d745c143fb87f6001c6149939184d0fee0038c290e2e042c3388c208797001c5108359a9c204ba0c1c4e129e504fe29a8559198a0f2c31b926a825f060c09f930910ce4bf4271812f000e0c66a858c0a8327151c9fc84c30c09060e09781f7025e04fc0c9930910c6210c0039383253e02cc06880c50d0e10dc0c1844b085a35fc1fe9624832704c498488650bea496c43188430aae001c0c98cb3196222740e099390a16327c65793830e3e1fcc05980c5076a24642188c9483274c2443292870a6a001c9c1929f01a2033c0628687086e42fc89a869f0896326ca3e8c98827f001c510812fabde067c29a816f06b2547c795930d0326044c09780b310be138c0599309027e0c64433413fa612219c97e8865250e218c2718c1501f6584c09f8069183600440cf879718ea25dc5c9849907f60a8c5f381c317c1217e5158a31144a19b422588cc90bb618439d833090af2194bdc43ed87ee0fb4c8844378d1a10da427c1fb13a121060f688568b9717f42e546eb849e1baa31bc4810c6d20d607391128f3709743cd4477854211da14ac007052920be1858a328887618c221401f8426007a412c59913211b7627c86dc9047039cb964489998a122239dc7190e75202607392a88ffb160c45f407980f204223f7c24b29f900160fa80048fa314647c247b98332509a3d9c12911f105ae47a816a8ecf00f47ce415d8ece05723d7cf5d2d511eae264941e8f530b14a7f479b99ce25aa3c3c71d11bd1dee6c98d948eeb5594727453d8a7a47723b5c99329ad0bee00382fa8eb3588c13f4755a4f212621bac35306e91d2e0fb8c2b1842515460f464586a61912149c0fd052506a609281a927e51cbe6338007157d1cae544800716991c3eaea8f8d21463e0a36fcf8d2ab6575236dc6c728f91b5e7e18fc72a711b1e45994cf11751ae6734825f1fa11abe334843e8ce72d140038a808c8f039c488437586ea191641388b723164ab428285032da1188e65c8007160117b60d68fa08b8f3dc471f8f5312e23ec22a7c4e313b1152e78190a7090642ea29cc4d72ce913a6091956089b714cc94444b388f213bc9d844af822222ba245c0e711ed11de235998a88ab05fcbfb442187023ed20cac0c527f2133c0ca43eb80ea3ec21b4ce85212e097488043158e1e0da217fc23503cd0bee18a82fb05fe2a6a18bd38322b90a5618482f313b5067607a8bdf147d05a685f8e9d049e41da0a1c4e901f60c44245411b9da265947da40e7ac2255c40d580e7023a2762073d23309ea55c40d580e7095e48cc27a8ab681cf48cc27a9571034206ac234924701ce289c08d8559253a093208dc539000e28cc1f58b330dce046ca3540e788d2491c08680e7246613d426a84bf097255c40d081ab0a7e459cc90995702d2076453c8ac701fe1b9c188854f022e050c386870f302505a63ae831702d24a74a36834d063e18140ce889f15610676aa08477091229dc2e38a7c82d305a40ce929515dd06763739749157505a618b8489151203fc373819d09b63cfc14082870cd21df43638a8281cf48cc27a9571034206ac234924701ce188c30e8169000e328c9228b4882d32b4422a8a8481cf55c40d5923309ea12fc25c81a108d2491c29f91670842039c94e876328da0d3418f86050a9612cc0ec40e781ce0764513848915de23bc479816881cf039c29b86e3052a045ccd2429594f20a5454444218e0604342f6860f06220fac2104623944e2baa2a5c6e301ce188c5648abd158e152ca0c922c8c470c5cbe988a88c3b2bf40038cb48c3732c40038afa8c1f2d2c0038a868bdb289c57645c78e1e152ccb845c18fc242fa2cdc7ef159d15ce2ac815685af0ecc16b456f86d60d0219ac0070669136e274870d0f661b9c9a344b3adf612265a1800714fd11de5a0800714f511461888c96888728cc8a64439862227a221bc919185510d623c84b288434bcc4f343eda87a56821f5c11702c214e407e92d7272905060a08aa887cf535c3424397869e5bea0b4c35302d2141436f439585660d021c9c3552aa10d7e3a7870d2df222aa19acc0315610bf60038a74852b001c4e98c0314fd0a4e26d86e3052314dc2444283800e2aea0f9c1f31b3109960038ab6840b0d4c53a41f39bf237720ecca27122905f60038aa882ab001c4ec40e78dc61dd205dcadf00da2792025c007151500de0038aac805f01340734001805e27d4000802f01020aac70381d92222012c88983d9005e3acc0268037049609bc802947f0f3658ac322404b8176445c703802f00020204155804b1d2102ee00083e6809700dc2d68d791aea0994137906303620cd48024001800227d40174001805e02047038001000e3acc025902d043e444c05d911702aa444434a83d9084a322c1f58c9482ab00bc025902d043e444c10b90051c0e00b40f68290817700bc025902d043e444c10b90050b3e3acc01b872702aa02ec831415584ca0fb205dc1ed0506381a025c1ed0096444c0aa8e068097381c759804d03da00bc0408225200a00b40ec91110096445c2129653100e1ef43e8806f017604dc7cf817f0359012e0ec802f1af235d401b86270b9a012c831826502fa37541d68e5b0bda)))) (q (q (ReplayFast.packedGroup 6 0xa741c2834d071a06ac0d286e5127a20041c9493d95062a246038a80923b0a7449e48fb939a270448e809311f5265e4549459162512d63a884b516d1264e18894590705227e44f829e932317f411949778a8a5d924b8c1231fe125ae27891c52b825c447a1495793b60b2c51b490b932e0792229c453121525068138dd904123f0249ec3432e0924de2c285fd0e3a634249ac69b213924662fe9594922f0ad41c4c7190e890cee6678748856745dc8f5802506760acc1c4491380fe395a2c6c67105ee2cfa08fc11f0b1923e629d81030dda53e23ecd7b910ce21843ec89d891eb1e3c55b97b9301a219c4ed88610fb123ce43285f5038227621edc337038a070c1ed48ef8e3a13e4a9848e583e2373a46fc30f2ef123366a78d4d276122fe7b28158917b403c87d82091c2122de12683869163299c457c4b313fd1ece4f2830f0f6522ae073838691530b2c4f580931419227e0498a2e913b3d641c641fb897a133c0ad41efa142020481681ef03f62674802488f8596055a443c1ed1efe3d8489681f9135636fa43fd787189d21ee2948519082d21c621e843f077e48da437c5351fd5217e07e815690bb668c5c448579c2a382c2418dae8fcf4d0ca3647df8afa0ad23ecc70d13951ece29989e509c2495cae547a796022a1c4f38d4315851e3e562980d15fd1e1e51784e318320d549ab474b94ea2aec5548d4313b11c5e984886725fa46b458f467193fe561c59f465ba70a1d444ff4637ab2628ba303d68319dd15a60bd8ab2891b00f4246455f977e03f454d43938abe13841c985691586207c56245699a866034580455f95ee2afc4f1944b15e90e4e4f489db0726279a25ad9a318a10e0e165829f09c60b2c29a855f10ce218414f80fb2a6a560c25a954913962cf214fc9fd0ad227ea049c34301260a7cb8284b286070ac4b9f40938966024c1a1835b282504ce15a955c812712cc04992710a6a6004181409389660d0c1ad829d070649c43b1978b02660abc15880930c0e5c04ad7827e812703d4246952f008609fcaf09801012652fc505925b10ad181e1a1895501fa4714717458d866e09ec13f8243048a070c2ca91bf002d12ce0b0858d27fa12ca2c6c29d1001065638f81948a5705849fe8a308a4b48ec5294303940228b450f83031455045e27181170fbe569a24ec49d141512ce7a28a3080bf361c068805e886306949b443c589de26b21d2d687084e41ec3f3436187464b9436e84650de60e92180c4e309b5080ea488b1e82eb0d5c1c540fd998a54b407e8cc502060b2c45286e7165903f666284d7059649c410182a9180a05d407e95cd09fa0d0cc30836103ca38cc8648b152a362c4a07ec4d7059614d4259855f0a56219c07e92fd2b2e142a0bac203180a0aa49388cc509ae0b2c29a800706ae1c7c0119715070a043425983430abe14ac180886501fa246c92d8f090db205d412793a50cde3bda101ccc508620d1429283c5034a5b2c1c682030546091c0818f251c964b2a1e2c3c508611496218842d868a1564985842d30a9142ea858b3c89670b2c6fd4431998a3b6421844a7b0ee4e22228d2b30c0e245a21dd9151356054a218c2cb165d10b606a8000862b0b1475c40b1a52e30d2011c4fd034a527cc2488f531b21c7c961801b001a008c07780b10f0e079a16ed29716450b2e09798e70023004416e405f8b0e1634341843a802304bc25383a9000e251c008878f025e12cc097805f094e04bc9ad83a9025e001ca109923104202cc1a68451184e10b4a21831518c1017e09784a70a1610c43ae816f025e508405984310a8e04bc092998509fa05ac0cc805f011600441d48557000e2dfc3a582cb0a4a370c67c45258c0e151c232983922ea244a285c4310eba04bc1d49985284202cc0038c1d0a8e00440038c1f16fe1d2c22382cb08d6370c5e681bf201512ce0928199298911461d487d888630ea40038c2b12ae04bc0cc8451025e0ea421887d888a30ea40038c2909ae546a16ec3a905b910c609294c4885b001c18a8c6287f7156c22685e726c905ae0928199257e155c3d996af02d50fdeae98f8a87cf3e5c7c582d31ec101e6004801500f10f2e34790ae80bf155c02f85252e810ea60cd812e86c352ac30482a52dfe16f40e89045001207acb66435d8c42463a18cc47928dd0bc6277885c85ab04c41ae855709de1c7ca57819589660bba09fc4e1110a1b64ba68866825f04fc09787630a6a001c17882d50886065407d93092a6a560c7f58867022631ac034932b02de0d9caa687a7288e1784067868904662e3a16ad92b025d065608e813f825e0d84c9f8ee1027e0bc4271819f2612219c99592fd0226542ca918c16827f0bc40978361327e067cacc98910ec6155c0ca816f07ee4cac3d384c1098e0ea4662810d0e0604fc08186371e3a0c6479382d51dc90ea62a1917507ce56aa1acc359089652921acca55089a292a18ccc15089628d2178c377025d04fe662813f22e25402097c12f06b2001c1e584e32612219c97e83188597196c150846b0f1a2e0a097c13106b204bc2ab8535000e0f2c984886310ca210c2fa816f27060d8c94f89570166031406780fb07f61d74c81842d0596326c65b89992e06329436c933907fa4b94b078c8e85971d74984886710c2218c42184e3059610c4513933907fa583c2a289bf08f2) (q (ReplayFast.packedGroup 6 0xb74058835702ca1b6461b80f5297e496c43292e53082137c617416582ca0d64432838317b105963a784db09be4a5c61740b186ae006c05881650db230dc07a8533297e496c9728865307d0596058801b17ba1d3c0b2888d09b619ac45984a91b9902c61ab85330c760e44be0947d0db230dc07a94bf24b621942ad80b0872322ec3f494bf070703d421842dd9656006c58b89510a6618ec16e855b10ca4a1ca3e8b3086b3610426f929719850d0e083978c82cb058429985490e9e05946b284db116622ec25584a30952462c95692db0fd206042879467306e52fc04a8423072204049a442e385c627e2180c9ed05c7042c16fc6d9142d0a7e1ab8a1683df05849fe816106ae2544299854914d61d3c2a183c50db2223426d88b30946137c28781ef149d0a76956874f28ce143c33486e0842748ec1ac41ef87fa26920a2cab5028a06ac31d8abb0a6651f445d92db0ab64a5c55641ab80362a820a2cab500362a8431d8abb0a6651f445d92db2b4e2762089c74f0601024e2358c788037006c0d58113180a0a741a197050ad1006e17181450226301414e83432e0a568c00d80930c1252ac2e58847053e2004c5a86d9069a07bc07e873b0c96236c4c187d7124107be0898c0513ce2c0447e8a871586192c8a5873b1989024e0898c050686568c0f78b2f0226301462d8113180a5164517401b8686568c14e81132e0a0b8c0a28c0500361824a5585cb108e62d436c834d053e18e416f821301fa024c39d89250c950b7e299874f0d8e1db214fc11306864d44304829d2e0a660436180d708be09ecb2196cc84270a740898801028a30142e583430c125bfca5585bd316a5c14171890110d2331439d864b0dde165200dc5330686568c14e81132e0a0b8c0a281ab180a006c0498213053e0d5c9c289fb11f6042c98486d910ca25ec94386dd28f90a7e1a181132b463014049829f0ea210bc1c1421393fe1d445ba401b8686568c14e970505c6006c4e98a89103e2a1200dc2e300361f6455b401b86860a740899705180a06ac29982e3028a2bfc4f4843911fe24041c986e52b4e045c1ab886700d221844e587330e1617848da82350466070c0e281df0566006c1ed41ef8226301455c4145923a05140ab81ab1565051616f8113180a084c423834d053a200416582e3028a22a45cd87d7162505160898145053a084c40080fd09de61840f28343035607ba16fc2e30426044c6028093028a0a7440080fd09de61840f28343059606ac87481ef11520bdc58242138226538414e880105c624743a54145923a084c0a287230225084e0a28113180a084c22082df18b6221443392fd10c213840898c0506860a74b8282cb132e0c3c1d2870d09ca1ce42f0863713fa2d5c07d847110de01a410683f5238a3fe21d2c2cb14e22ddc07d89c685bf0a740898c05028a084c22083432e0a0b2c0498b2d0596196a109c113180a05141a1829d2e0a0b2c0d582e304260b7c60b8ceb16e657cc3c342df8596264c1c6421385c6044c60281450596024c5968113180a024c1a1829d2e0a13841658a03262219c20a2c1450357044c0d58822828b2acc1d2891d05c62a2c0898c0506862ae455b97b910ce4bf443088650bea1384299829d11be0c3c37281c113d2518cb8197b70e6a1ccc662814501ea2b8438585e100d2084c27686891dfa0b7c46643a58226301448e82e311ea2ae2171c34305c50de644990ee86c31b9cbf44113b242044a181d5ab2b5a04b417542038a860d8208fd0c92d0637a2089c3430225006600c8078822b150c7a14113ab460e94181817b074a0c0c101829d2e7222740d2837901fa269c2a1858d09c64c2443392fd022a03eca858c1906ae0f14379811f2c46005c0ef81132836264208ac379113a069418183a501fa150c10181150b1a269c14e84b306ae0f1436c86f30a161b7631c811e8967069425987168b1b28bc25989ee822b0e8c2328114874b22740d58ab3060622740d289d9053a200453a889f15750c0e9388378840723cc1bc9271116236042a1889d034a269c2778479053a5ce4101871f06ae0c0c1e286d9228a09fc3ac86390dba05ec0d2829d0a1628bc5c583a50226584a285c5350356069425988af0e9e1db445d92db26122164bd3420391e60de4938817b11e622740d2829d040628bc271930910c6219c8c592fd070a0d34abb850a840723cc1bc9271113a06ac0d2829d0966163449e930910c64ab41c2834d0405181e30388ea927b06944f748f386f249c44588543113a069414e81ab11e60d5c18183c50db2451413f863915722acc2998abb0e9e1db445d92db0a9f153cbd346dd87461b72479c74b156522c644e81ab034a0de493888b101fa05ea458ccc51162453c54b89e315ea2a04376830d01fe4db2458ccc511e62ae20e0c1c113d11636259858d116106260b081888faf1f5c8d648af821622c244fcd43155121a65628a1d13d112d6a488c12871b299451d8a7113fa1384b3e4379853a0e141a6838d035606941bc891d096a227c4348ce0913f0a741c681a5070a05ec874809306ae10bc4fd44b5853a2bcc57f8a8513ca350c4008ac086f30a741c2834d071a06ac0d2891d127a0de444f84b514c9227e1ab8993113d0de60bd86e50ea20de4457493d853a0e141a6838d0356069449e8b01150e2bd48a889e6927b) (ReplayFast.packedGroup 6 0x4a4278847907ba1ca42c2806d03664724aed81a500be30149b4834305da63b417743438d0e176c6b884b7189906ce03685452d7e06cc16f8665055506ce03686590a8a5afa036c345025201b42e9831480db01b42ec834280db06cc0b1806c836706cc16f949301aa4da20d9c129020a0f0c036c1b30e5215144b581290b12161c16f806d09e211e429184d30bbe078401283cb0f0609c432c82aa8797147c28d877d19ea036406586c1333e02920d9c72902520b7c278847903661df41e584d31a4a362406d86c128650f2e09483c38bba0c521c2cb07000e29ca0d9c54512d604a4394806d09e24cf408283c50b12161c2a2847909a60f0c0128405036647ac3bc4383a8a642fc89e86a122690b7e16f812909e2151423c83830bb617640ef85d312d658e41c283c48793012c5bf43c59ad60e966c682c51a710e163be86c32e790e0e16f834382520c56394830d85de0c6c17642df8e5204a4278847905be390c18682ef05da0c54ab08fb9065a40f218ac729025211e4278830d05da0bbc69d831516f202241154315865a34b2186cd790bb50b7e332854505be14743c442df8cca09fc2a282df12d50b8e165891085bf13c409484790bb61ca417680170cca0cb413d42dd85ba42ac859869121690b7616e869b0d2a42e216ec3cb21590b5689586990d3e44e2158c6970d4244c2036c545025201b214fccff1a510a76b568d38838334e46c28d08837b1be49c54195862a3b0a0c3cf5f2b9e49cc0ca405f80be3014216405f80be2ae402f951f030e28bc98480fb10ca496ca5f8b2e832b629c06e8c091b6a1dec12e8f9a830f061c151812c830f017c09682a9003606941239297030e185c7cb8fad1ea6082c5c54187834a04a41ab81871a4a06520d5d5cf1ec505d61628fb480db13c41a1405f80be01b4c1e80bb00be331407e914f10ca17d494381c10dda3592074d2590b5a26e205dd297034a017c662876901fa006c1ab81870e061bb405d80e915fe11acbf18a9f048e5c72074c1a500be03f46628357030e1bb426b82911aca03d445c949d10c22adc46f8a8a81770694299801b07160a8c12382dc80db03f40d5405f81d2006c550805f00da60f407481bd06ae006c1e29913025265cc3b4986b017605d20dec01b0752066c171417581ea0f2492d88652f722fba074d51f00be03a4152801b02ea06f40e3d40b2f9506f6a059717007e11ac2a184172a5210046a2417586ae03a402f82a50036541414f96d70dae0ca419182e703be644c23c85430caa19245b19177056104b60d2817481d3017c00d80e92816573cbe5411784ae411a074c05f05520d5c1c28117034a017c154835700da1da400d829f01d212fc260866f070503a648f86490caa150c23599130dae0c8c07482e70d9230242e989072a52185417592cf247604b4084411786ae5c5402f40bbac3a0f8cad792e480bf547c00d829d154260f43b4806d05aa02ec1d283572e560abc2609973002e12fc25d99130546006c1c5838500be19bc1a484790a860c4c36b81c7037902ee14e82d500da0b7c276983d0c2e14cc1ed8423061a43ec56e87850176045a211c7b313d10e0eae786d685bf0d5cc89829d05aa01b43b4801b12c60e0cc1e855907b60a7c16f81bf1ea50f6e54f89d5103e2a6a14ec2d500da006c14e83c5878a219492d83c901f6283a158c2b132e60d042659476879352fc5f4938116350f16984888514350a7614e876906ae0b5403683a52e560abc1e297210036502c4d18e2e878b0d5c3b483a5098212fc1518385054619bc36b43a586ae006c1d2940b06b2145c28c83c5093e4c9c4d1914901de5ef21e2d7292e421294aa58340874b006c1ab991307060a8c14f43918b6646221acd40b1fb10a7603682d506b260f414e43838a860e0a1acc35906ae006c2ac82df070a0e4425f84c1083e19bc36b81c910ea072a16fc0d505bd0e4600d89630ed201b416a83573226150c14f8383923e069c92c95af291a56b4ad5859522ee05c4316834081d30c8c07482e686b30d5cc8982d500da006c1c38f97070612fc26084ed0cde0d641f595cf1ea50e0e4b187691f2e3d4c1ac846525ca5eac69284790a86540c21a852d0c6a0faa1acc6171f5a1864105885d09390c062a1948c85c72a94553881f13ad0a7600d829d16364e1458e42d580da006c27882d5034a4a5cc24861716f50b7e1c08000800b405c89f903720f2167c00242dd8c2e0b7480b9105041644fa16eca99153e2a6c3988a9085ab13c4c2481290ed20d5ccb9801b00da06940f7c24703de084cad78fb4853f1c3c1c242139ea63ec412f8e3e83df3e5c1238165858a3d4a058d7212b5e25ba036c0b105aa07bc38f80b1247a1b6427794af307a544c0b282130a66136c3a789e915122a7c570830d00da045a109c4e309be277a0f7c71f016248f436c983d02ca07bc295810b13fd07bea89874f1aca22ec96d930910aa136a0b2c3570e3e13bca57986102520bbc0d29752828b155c277816f079102c6a8f8951003605140588165053a084c0f7429d82c24ff4507421392a205140b2816101620d5c9fe821305be5f02109c1610a66152445988bb23164b6c3f498410ab660dca5f84ab094612a422280f50302084c059829d0a4905960588951028a0d5c171835700360c0414f86d90b8a5f02058c951028a))) (q (ReplayFast.packedGroup 6 0x1ac2d686270b2a45dc39082910f423e4c18f831b06321c0c95b4291822205ec2e6806b0b5a189c2ca872105221712190c321151e0bd455e4321860e0bcc5464291822205ec2e6806b0b5a189c2ca8721090e45dcb26847b069609cc13886f30e7e4a743d0810d1f260c7c30291d7082226e42f7927d0c2505ee3388dad30b60c8433886d1090e1d942c285ad069609cc135827106de05ec1b182910e761cfc086812503325b72148cdad08fa161427f915b0e060234276888117cd05ee243834b04e209cc19086711b5a039c1f286d90b0a03d403586390d8205ec8ad8703011a1214b0181ac82f7039c39d860d0a7205ec57a8af715ce2b6c26c82908a731b1c29c86dd114a2bb236ec76f117621446648aef2526122229cc9150a722b541488ad28d8f001c283952d0a722d2ca8d872a8d83121c2c292270cc21cec344824c87cb16142d681ed1bd2184c9138d6707ca1cec3b3810c86df175c1a5824b06821464294817123de105c11c81ed1aaa37a211cc36f1ff2416474290ef012e08e4902955e86df1b0415b90cd21ba0dbc829467186421614243834b04e609c44bd86711fa61b4c2e2976d25ca3d94762810c80773fe401d90ee8d833f44804836f202919c62c285ad0c26489c27c83888643121c1a582730642392c3388fd28d13001c283952d160d19c60888487069601acb11827304e21dac0f483c88cc3039c5398a8f153e2a749498a968c973d0c96e84ef08850c86243864b06420c7c18d83630cc119ae6b58d39056e3582330c111069609cc7e99507092a125cad7896104e2092c03580e72c46174c3b588ef062a581c26581291bd214b40d6840b28763d2a325c111090e0d2c03580e70c96588c2e98315029204c40d643a5874a14b46c582c51a6d196e7f09097058a43021b7c36f1019192e243864b069505d67cb81751ea5192e088827304e2092c03596230ba60c54173841f098e132c0948325064e475c08684810a8656b47d28f53110e2682322c4fd0e8d18de073887e89335f6c24c41e583da079447544878222046c00d81a705b601ac24395af1fee541c27786270c5218b43fe86d6890f121c08d801b05b61b5c30cc3231fa5185669b8fe1201e14b4350840b2015177669c8d0904b23562243c11b0036069c16d940b1bc6121c2ee8cc50cfe120c1278e9f125e3a52241d0791dee120c83541659a8e355c1278d068237006c0d3838102ca541c30a940b090e046c66246158036069c0b2950706f6039c7e9906501ea392c02f983d198a04340bd8af72c1a2bc457a96eb15e5108680b82531d3d059600d81a70a860594b8f85dd0cce502c316861482cb150c00d82db090e186431b849107023e5c0b284208c6f523421a86670c5a0a7230cc487065218561c0801b09660b6a2face99201e094c838419188f249640d385b52b5e12440c885ce8bbf392c7e945dd8a86262cad784a0832313244c4418dab4206440c691528b8b48f49e2810c8b2712ec264874483fb250447381fd11c90f9e4b788cf0efa0f9c3d482c71da90dfe1bd801b06fe0b6a2c7c2c11f2913962c78e2909ca120c70e458f84a2095c471458d8b1a163c15c879b1dcd163e77a8e5c8b1b2ff41288257057239aa2c3cefb04ba38822b4c0430a3205c41ac810e8a57296c2a482b90a5514962928569218a0b0487f45698a4a0b1c15c90d88a93420c73f824f209d137600d82db04ae097426e90468a572ff477945259e723c3c15d8f18843f391484182591cfd06c610f81b088e3006c23882da8a473b4c76f82571c3511c6238896e8a3b147415e82c32c160954824451d9ad2095477582b71dd1142e7228ee3057223b2272d0411cc512de01e983086bf14cc270835e89673dc47a982531c7d12ae7a98f8b057e3ed2035c021000e2382010c00f128d00760dc81b52e7240f416d400f89560d1400e801b036a008400781b7037653c437e401d80d6007400d82db124e06e40da82f5119d01ae035801d036a06dc25990c9125512ce1ab980480d760141ab81b5003a06dc116801b05b6163c2c084b30c12199c03544b39302164c2c0870112fe06e40da86e507cf1dd4860406b837206d44c08c150c7601aa00ec1110956006c16d85930b1e06d4010800f003a16040dd837b149a0f9c4c082a90cce305431d90db22020adc80943e789560e040db81bb07cd12ae19b801b05b606e40da81bb200a432c81e82b731dd128e3c582da893f15e4ade43c1822206e4a8c40798782030c0334013834a006c15199470112004c24f8be72e0e451a009c111002601e224fc2332a9e08aa1bfc37f00a1127600d82db093a0e04109449d80361c3c16d447187023db2220c4fd243658ea21cd8a704f709ec16d427d84fa398416d4431869e5e22217c64506a64562216c6452ae9108ec468f5287bb0c4437288b487971d3c37385312a4a230a16dc2db15420b2c58b8aa1000e2f3402f8bcb154205840038bcd079603f4c288bdb24e24be45ee43db85ee563a1e5caa107962a84cab800729f62f321e5c2cb05b50f0ebbf9749118a1b6497e899524150ac614082b105a90d0e0ff877285bf2e7c5478b0717462e9c2268c8483671514330406d8372550a017c2df0e5204a4278847900da0a640ef801701125bc472182ed01b6033c118832d2ac217346c18d891a1633ec0178d4880db) (q (ReplayFast.packedGroup 6 0x1440d2801b05b606240b4818733c613c400781a92c0606445488a99153a2a7c54b8a7309be11343a780bb2b764ac45464191834a05a40c488b7022201440118189030e678c0078805034a13c4a4f81690352064400d82db0176008c028800f00360b6cb018b8d0336068c65d8b0e834714ec24c419b96124f2c5c8419182222f045e28bc91626017c0b08b9b23d60ce40d1866d0e9a0c645dc418782d206940c888ab01fa078a0b4d61106ae0d340c4802300a2006c16d8a8b02d20b5c07e8bbd17821d5425a41698222006c0d280510046062423c84f1293e003c40291eb030e0c042a181692866173a0c3c1dd00360b6c0c3837b0dbd05a60888543121a0694278949f0046006c8f58169086a596c68f41698046006c16d81872f8e0dec18e868702d1062693881a500360b6c937872103dd008e4db81a500460d34b8a40238222006c0d28247059a01446028f21059e0b5c3a7854d001e331429b847508d60aa416f855f2b9a5c5401184510636066c17a80fd175a2e5c58684d911f21c540b081211096462c956850f268a06243cc83fd176a02cc35742f5952e4a0c07a8d4a85bf3314a12885f07962a5a16bca9f01fa2f0a167c00f034a53ac03d846b0552038c486801b05b607742c88111013a1e441e042cd9e4230140288bc112722f2454e80fd0a6a0b2cb018b1300be2ec4b388b9a84e70c7418d8f0a83bb069400d8246830f061c0ee41e380a22e120c8c0511515061e0d2801b05b60a8c12382cc82b70224119411f8b025f82074c4b9098e056a028c051030e07b40d2801b048e0b7a028c11f04e607b40d2801b05b60144166919929d101460c381ed011603a430b811f034a006c4af805124b25a147a640518222014408f895f030e07b404580e90c2e03640d28273070e020c03d801b0a8e52a471886f500d6455c01781e31a4e08741bf4051823e257c0d2827300360b6c31a805081d304440c3811f04e6022c04180d905ea04ec27e801b032203a44dc85470b121174a5482cf0a42146c27493528323061c08f82730116036417a84fd034a07b400d87430e92375cbfd82d72c0a150c8c3819085af1d0c9f884fd0e92375cc4d84c9098a04ec041808b06061454294863520fa0b5a181c743011613f43a48dd72ff604eca1b833a85eb006c4cd82e905b50b7e0f681fd0f5e22f416f820b041a37f216fd29b1ff109ce08f818704e60d1408d4273803606940f68247093909c627e948902a6056c9e2812323dd06ae4ad8dc2823f07b400d8e33025a047a0c3c187055209c4a044187830e0aa40f681a5003606ac16d4187855207b40d2801b05b609cc0c3827305520a4600d90c705b509ce15481a5063a0e2a138c1ed06ae047a135ce4b20c9081e26784c127b9078617a830f18d5027e4aa955d01de027c084417ba32609f204fc17b12a901761e38612804b044426584c700ba47ac04f802482f70524982414f8faa32246498449194d00160a7817b000a121c1a582730bc9053e0a78479000a121c1a582731a960c94193898b23ae35ac69c82c31a2d06564dc8159024604a47f8415182a206541618f50832b3e541648f4682f70014243834b04e641920a8c1951d9d053e0028487069609cc8328d4b007716d4c114005890e0d2c139827101ce03d40bd803b021a001425f84fd02a2053c27d8703046a37a47e98953063651b492082df000e19841b08a94800b00ec0bd8487069609cc135827103c2001409d833a800b0d2c12587031fa6196c07786d3021e392c01e82d105c208d46f4800519460d8400397c483c300ec0bd8487069609cc10381e08473039c00386891745081e3a4946d0e060c6c7e941e1890e0d2c139817b0076081c08682710e921c0c7e98325064e03bc087803d046a37a44a981e10b0a392c09483150bb2176cb9285130a420e920f0c0e7090e0d2c1398271007605ec3a487031fa603bc087803d1bd208d418d865b04d6092c11c897b03c20bec1908ba3111e1a2211cc27304e21d243818fd301de043c01e8235021a3d94725812925fd081e26487490e060f1201dc111007605ec243834b00d6611438c871d2c4507960f6860683c343ec7fc90591d0a24a404b8f7a82e326c44c38ba680770444243817b069609cc135827100d6150c01d96232b5e3f4c32d831b064a0c9c72582af0e5205c40ef81e10bb2081c08a840d074a0792103d2e50a86042418195e9008a36446f4840b12a60794a2989b1321e29420b8c315083e04a4ad6403b890e0d2c32882730b0a1d940b88711090e0d2c13980e70ca21d940b885850a8605ec13582710c721a0411c803b0db21b4424b85d70cd6105c2948341069a079410394530c2a0adc86e42079246186c30f853306163efc65941e5ae4a43ec7fc90591d0a440c1038cf6807708e42c284870696194413986630a8605ec138824b00d625ec7e9832501de0794148840d022a192c08490fb21de00ec01e94a0852304443b2858502960e946b542398b0a121c1a5865104e6039c3b281710d02150c0bd826b04e2102c207823912f63f4c08a864b01de1b543d142398eca161423c86cd0da21244335852d0222175c1a5824b00d6147c18f82391bd2079401e92cd23d505c62a1840106320c940b88fd323de116420b417b822205ec2e68627052201ac2d691e30b290a46088817b0b9a) (ReplayFast.packedGroup 6 0x3c0978687033e04fc3f08fb28257067c05e8459018a10049fc959f10e204ac0b682c1099e542223ec2d5159a2b24563859b213e54021f0c45f112a210c956847d159a2bdc5728adb076e620c1f080b327061cba23ec89b25b62254421950115de2b8c56c866d0ab614049db445f87fa2b942248ada87fb11342258ad687cb112c57142dd89ca152a16ac91500223272158c4b908fa0f92123c4512039071e16e82b10d3a0b52060c5830806091a05ec46b017a0304150847501c2071c060845e838f089c36540c1818219640e340c181820a9c26c846b07f9030605e846b0182067c07140c1b39a0b8c060416d82da4cea060c46b017a038c0d09421270603045558ab313b210ae55d871315510e565808ac30e26279a060c58108d602f4071819f0696038401f855f087102f605e839508ea051c06085470856067c1a580cf20ad10ae1ca84750b7211ac2fc82a7085603922fcc39509fe11d21cac1c70729149e00382cb19550e5606085430bca469c4c7845e81830e54060845fa38a1792060c3950182003420a846b09b2106220ac5b9039a11d2060c395017a030423581b511aa011c2f283fd89fe10621cac0bd018211ac0da83fd072a23540238418872b06d41fe82a708d6117c36285f90b661054201812d0a52149c11380bd018200340e8867103160e522c9c5f92eb5117e23583fd054e394c1fe846b08be071c0e282a7018a06d434586cb064261d40c58670872b0acc1338394882b11ac3008db30829117e05e80c10c6218bc16d43fd88ea16e41fe842b807e07421fec0bd08ea1924124846b054e1964072819f0696415a16dc5572b0a0b060da88d5008e105a15ace811c560b0474f41899e12422416090c08307150c22f84012fba062209fcab503ee10ac008805f182a04fc007998313f104fe0fb842b00be30541ed813f07fa0f6c9e5800f14d104fe0fb842b00be30540c180fd0a8a2f7c09f967d09aa33041d1849a827f07dc21580fd17be017c60a83db14d633a409f933c830707dc21580fd00be305407a8183056a25b4a5f835524b62194c28888519d10ad60fb842b00be305407a930300221ae20c1c1f70856017c60a80f5260601ac00880fd00361b1c5b88b6f0d82060c36c8b6d09de27e408293c50e76164c15a871d1fa60b6c19846c783ee10ac02f8c1507b625b41aa83fc8d8310ac0088b6f02161ae600789f887fb003c535424b84960ff20d5c24b035505ee125817a8ad3092c8f642db849615a208fc24b023d06ce0d982da8d5f20f416d43cb87960b6a036c06d05b5024e04982da838f092c0e3420384060b6a1acc24b06b10ace15982da8c03180416d401b80360b6a1f6c24b07d911de23b82da8d53092c92c405b8496016a10ec24b04391a5612596888d131d5c16d41a78496069a33ec24b228d19e61258e428ce3272416d46678eb60b6a256c4ad05b5074e0e982da86df0dbc16d41478496051a332c24b1ce5198eac682da8cbb092cab5465b94220b6a32bc24b2a9d194e12594768ca3228416d464b8496195a31ac24b25bd18ce1258ff68c3f253416d46158496601a303cf2305b5181612586528bff092c93945ef8496611a2f2d6d305b5173e12592008b8b216c16d45b5b2420b6a2cac24b31e1164612595d88b1362ec16d4581849661e22bbc24b0c69129612584a48abf092cb8b454d84965d1229cc24b1a7d14de12596988a3f092ca1e451d8496464a287c24b202113fe12595ce89db092c39b44e98496481a26cc24b233112d612591b28933194416d448584964522137c26f05b5070e0e182da83a3092c0e8426d84da0b6a1a3c34705b509a613482da84cf099c16d426184c20b6a122c24505b5098e13182da8397092c0e541cd849607320e4c24b03910aae12582aa85430a8416d429b85360b6a23ac65d05b509fe13f82da84f309e416d445d8cc60b6a0e2c1c505b509d613a82da88af092c333434b84960d2a14cc29905b5090e12182da88a3199416d443595d2001c64f442b82ae2ad21fec1d1056a00fc9e143e5895e0f8e1b08746873f0e7c71d883283574664ae781aa80eb01d47a743dd8a3a0ae4291429781ce0a5a0a2c6330259014602880ba822304440a243cb822225da036c11100d9080e08882028567044415943c182221f9a178c11105e10e96088845687270444ae2438d82221aa21c3c111133d0dfe08883e2862704441894185822206121bdc11108550dbe088857686630444198436182224bea19cc1110f550c860888760862b0444a61430f82224e32181c11129590c06088893a85eb044493242df8222638216bc1110f710b3e0888896829704440a542cd822217fa12ac111237d091e088946883df04448f541e3822219f20eec111296906a60889352834b044492f41a38222468a0cdc111268506460889176825b04442ca40bb8fea055c5594051825a0b2c55c800f00a20b2c02f80bb0dca0be49ec40bb8e1a276c05d8ac2825b01443fa800f025a017c0c34189822211ac2a184790cf1061e0c3839313a5061e9c2838c82370aa408d4169b3a243c412a86b8825b0144396800f103e017c4c987a681771d3c1ee405198be1fd4629800f00a2017cc068a3c80a3017c39699390f1d004e70086951c05003e0078089054661fc09680128047055c579400f834a3e7c1a281110046))))) (q (q (q (ReplayFast.packedGroup 6 0x1a7479990d5057243e20add0f702b60ae479886971e6d056e869869721ad024e00d834701ce0a640d686af012602240f5824502b6099c19182cf1a962f9c379888a848b07ac1a3801b01ce06b42e582990d5e024c27e82cd00d61d8c38d94990e92639434284af0de652cc22c841883d70d1c2e5809300d615ec2c582450e0e056c2aa993f063e0cc20afc2d3009e20c20adc01b01ce0a640d68089026e07b4166813f06d6057c0ad41dd9856302c59093cb1851056e88f9067214a382434f911d01a23a4c75a95472d423b1a049c01b01ce0a640d6808902b607741c38127053218240f585930125077627e806b03ba618413d43878036039c0d6808929160e1c8f785e4870f0a640448609046a522c2de815b09fa0054082893703d50dd60f283c885df04a41778017084e0f220afc15f06e730ac5908c2918164f2c555436d81ce255cb9789e886a7223c55542d9800e0b62048c3c701210d460cd985a860f1fdcb1642cd88ea0b32180d00f1e6a0b2489f42dbace6372216cc04b14e90b56539804b151d0b361a380048583001c2838c9c857f358469c82bf1b190ab620893bc852b1b44c32428f83220d02024c107009106f60738b0d00962e8a0bed52d0a0d053e0a7800708bd05b6073814f009605b46268b53088e2d720b6c0e702fa05b42248b5082fb11342258b4e82db039c5ad804b1925057e1a8804b8916057c94e816d000e2ae4156815f052a012c27e8007068e52bc09f828706ea2aea025c04b02be0ab414a816d000e0c1c2168b01068e5eb441692db229e06f4577416d82be001c0be82c1253a04fc1668aff06a60a3c3a7816d29a50b06160815f052a4c7c94942c18582057a0bec29502be001c0be82ad09fa4a7430493010db24a4c55d42ad855a0994166c007085e2aea0bec15f02fa0d4c160c007253a2aea0bec36d0ed2057c14a817f000e5bec0be830715364a7438f99c30cc105f62998007085a0dcc414882d114e4a1c96d850d2f4e1dc426f86d9156e4a7438f93e315c1057e0af817c852b039c47b82ad02aa0c2414a42ad82be001c44c428f8a660d4c36d427b851e07aa0afc2f304f6057c14ac42d050509ee0af82f30242001c073882b15ed056e304815a833f041446a415f84f6001c073815f033e2bcc1cb834715e9067e13d83472f26057c1798121069e001c1b6861d0a6654ec95e843109be2bac36c92e515bd057e245834f05e604841b9882d25b6209c9a592510a0a057c2b0829500d654ec26a834f02420bcc25482d9055a067c3b1800701ce2ad4160831908bd0b0613d806b04050a561a7812105e60dcc413934b2a7612a416c82ad09be135441692db24a214142b092bd04f60d1c8c597190166001c0358aed15b210c436c8301156a112c8b58ae284f70bcc1a7800706da122c13d82950696230495e8ab0852b0bcc245842d04f60d3c003836d069654ec95e84df15de609c570427b89165e4c132419f86f60c020cecdb30839065ecd081938b2a1d0a0b6d2e10d265d0a0aec199290904ae2c09910817b0a544ee82f7157902ee0ae8652802302f400880bb08b2031420093f92b3e1f8c1df88710d0605b4313862f05b6150c8d384188177004405e8686802302ecce680bd027e04ac0038011195a064c1269116832719a43368bed192504ae05e813f025619a45f687e0825f16e42b4412b957602ec555812b0e9e02f409f99cd036a05bc09784cf024a04c49fc8ab30a6627645578aa909c6112c821412f827e064c299819710c6156c0ce8199302e063c95f80b3018a1a1c097819f07fa2b6489a80cd070d067e232960307ca44d20cec13f032e218c2a741978e9e4ab43ca834d032e02cc0628797155d064ece68ab2825f51549ad8ad68257673409580bb0a4e2ae2095d9cd017a04fc09585470ed204bc0c984510ca20674136827b238a067a13dc19302560674136865108a204bc00380bd027e151c3b481c3033e09ec16086870b810b0600382c11d36000c04b87c11016596478b42c18d26188434385f31d3909ee05e904720ea1a7c34e869320da41c483b8465315e0e44cc28f68833f155c20e85210a5209ec0cf904720ea1a743499071235641da0cfc00700061f044058097033e5a54892427b8a52148473c8e9b0d3a1a4c74c91ab1d39067e00180350f921ec40cf90bd0dd63c5a0cfc5a30c85064e0978007017a04fc09582871b66067c3ae816f032609ec8238e791aae42a412b8035012e589485e80a90806153431987c51e1225cc860427b9b6604fcc6f85950d0e1f8474e9077224e44f4c87809711d1067e05e865d007e00020cec4510cc609ec4ad818d85324712097c12f01762442097c0bd027e04ac2a380bb05962b5409785030a121d340b785b5032636cc0d58ac903da112c0c6854d0abe003401f819d20720b5423e945510ae0f1c23288ad1d2d06760b7877d20fa0cf41b18ff0831b04fc165816f03262b242258ad50a8e10643c184650db22b1c23e873106e22b42097c12b0a8e02ec05e81b50b6a36cc0d582cb027e4b8c2cd8ac9025e112c56899852c0a06740868e2b1e5e3bdc12b8465049e0f84353412f89c22b5409f859b1592513422588c71192211496d95010aba245428082cd276e2b1a095c5b50a8e15dc3ae9625098e35d42bb831d1b66511c0c680d1082d02ee09580bd0176) (q (ReplayFast.packedGroup 6 0xc4a011c0170efe1ddc3be80b106d216442768023096a0c94098871f1b22086c3a440238a56008c194852d1aba0ae468940239ab60ae4688401781620da425284ed0db2005cb9087030b920d2c48685e924de008c1ab972a8047039c01182f90622042a0adc2490a55042eb988a3712ae061a011c34b01ce008c08582f714da2794537853b07524a844fd401781620da407384ed0db21df400b852b048a056c1a28411088632a42048ad1169219e40b08fe91941005e3bf85910b7a06d436884b5064a0c6c89484790c9612ec2608017062502c61b4859109da16f40da863907fa163405886d1096a0c940ef824b06960c343bf912908f20b4c325430d849616f431c836909da0ff42c686d1036a02c42c884b503be086c170832506961dfc3a484b905a712ec189424b87fa16f431c836909da16346d9834505a65c82122c4a500160c8c18e972b0492192cace415b894a002c19183690b2213b417c8245043614740ad86c3182a4a7409f410b81ce320463d8ac1021628e2122c32306d20c7418582f901ce0b9c1a2882f06e62af433c8b332f2a3192058c63906d213b42de858d0da212d418d841f026202c43259128826313b436885bd094a003418d84b5083e092c2c8803f046636cc36c873d061a131c2678131048a0b4e4c59822848b36cc1a2864b048a0b4a208c00705e62b02204cad1059632a21fec32306d213b4287825d1d020ae471543f7912239621f2ce6904a23a6a1b4c3e506d10fb62c38f1887cf13b46d983e1094a00fc004859107fa0fda1f2c77d07ca0fb41f383fd8efa0d2c1be84ed1b660f8428b877d094a002c2c885430822667438183410c12147436443ed89da36cc1f084a5007e00242c883f707d90f863be83e1034e262ca8343f78efa150c208870306961824b6686c90ffe0e2a1f6c77d07cf13b425285bd1b660a5400581470fdd0f9619283290fdd05162e6814487c31df4b948632872f0d9c1f6439181aa0f9a1b9cc6705962af21a4c00706160c244f24171908205c219cc577083502ee19480ba864f17bc07042ef800e0a2a142d29d1665046617782cd00360a141938533067204fc1658ed90dfe0d2465b8b490e9e057c52284f1023221942b0855b089632342298c96823314cc08c4349a70a5ee4372875118de2924432886717b2218407a978308da2eaa142c01b064e0ce41428c271db20b3400d84e1270a5ee43728751194a2924432886717b2218407a846d05422eacbc897b70bc25e74647433995a24e1456a4327a53a0a12177c2d1050b006c613980d1815057e0b08535205d0166330800717522c1c5c793cb1755005601284fd025209ec38f830d002a53249618059007a521c11093b0802b1c7c094830d0cde0b3401284fd04f602940ac815f0542036c9f882852cfe0ef400a91ef285d057e094871f004a13f40af827bb22a26ac0ac415f825219bc07dc2cd04f1029606a827881270b3403588d504f2033c0524059864e0c6c15786d10e3e04a41a4830d0cde006c01284fd00d65324961843b31b2016401e84951c821bec46a80930a3603ec17780cb014903ee02c802503cd024e29685db081204b2012c093004a09ec07d815f27e209367f8989b323503ee16c86d901ce006c1b980fb0ce629049228c9d0df232ac8c6834d327e093207dc01b14420dcc00d80930db203ec19c88a31da10dce00d827b159e009404982cd1f5a3ec434e82991efd0ce608580fb26126074307411381ce27745668ad502262b4a198c0e7000e012c33989d30e56044c543427b84f6024c01282670d1a0b347d68fb11c7e3dc42cc919084f70094198829b045a0b343a486c30982176413d433185361c7c40e427b85360b3413c866f2dfd088668c8d1d056e346a0e1c2d906e5057e0128093059a006c0af826d0b7a070c11084fd122638e413d88d1119604fa13dc4fd00d60d1c0f7963b0676125419c42218db2039c110827b17be0cc416c8aab01f62882198cec91d963b0c75f869d189a28ac30d810b06122b3a13dc27b147e3b247658ebf0d3a28ac21a8acf248a2d1a110c06b021a617437c8495044204fc2e588d11a4a068a110c4ef2945057e0498386804b182430685fd004a5104049826303da0b342e340258bfa1cfc301809300d6006c01286d1064a057c0f582213046349419842218db23da416941eb859a01ac086932727a20c8c07784950cce23520afc73d0e7e057cc4d812929920884186415f8e7e4b1c9318970804b057c049802502a661d46a5402580d617f4301819102be1cfc0498025092a07ac1c3c3f71f2d07ae0e19875021e03ac8b0402580d6655404496f1024612b4357802482bf07ac30485fd0e7e180c04982cd00d6057c08686f3092a12bc0c8806d0cce61741c3813f1efe34947d8917531450e1e2aa91752931057e04981ed059a108c13398750436057c09ec13d1f2d057e7658ec11d86368475d815f1d790b4e13d8a3f1da109ee073800700962a044e992a5091107ae301834728ad024e00d80e7035a024c0f581290e3e0a6413d42cf859e1a6434f9140859f44cc349913484f70b34337830d043609e2122c0e7035a04a426985110a3610720f5c01b01ce06b49f8809282b7056c0f5909121060ae478141eb83d6091415c8f050d1e3c02122d08f0d1e424a0f5d0850d1e42020adc15b0d26) (ReplayFast.packedGroup 6 0xbe455e43e9a6ee2b321f3c0350b46467a107c0e71952046430e4031859a099cc3a82b50a4a399c04b969510221f1c018820f07d236a2107c2cd0a4a099c7338621056a025c136987507fa0fb415d8da7041e00a41f343ed91ae0fa601480aa80630ad401882671cce025c05543e7814e001cb14425d8a4a0ad412e8188843f087c7f243e5800e039c5a289f3110a0c44c1043e382b2035496342d981ce0b646118aab12da2c821d6c8d9058e0aec786437d85023e341be83e507c63a421bec25d222a0a0400f9143049e41d419190db0576440212dc25b0695087e10f850a84b70eb4004849c843f096412d8e83056e087a16ec32304e900e6004861900120eb401c8fdf1e260b147e74009875a00e400f8db306960f9c1be8cc507d20b74004825d064614921f4c039075a0d2c1f3837d003e195c3a183e885bb0b7419183fd12ea0fb21fec3fd058e0ae484343fd9e0e0aec77c43e981fa13748a1437d87ce36cc1d6834b12b60df401c801f0a860fa420e84a1097e1004201867d0cae1e842bc8681027e13747c19887227503f666286370dda1b9c07e8afc87d3150c1ac43e780720eb41f383e51cf10f9e01c83e3803e0c8c74f8e8505763a02004c24f04ba00221d6c48706950e7e0738b45169229e45fd8488801341cc1cf8ef30cae41bc00482bb209e03bc0218db313460454087439f858e4152182c8d5014302848c042fb906e21da169c2cf217a42fc34890b081770c7419180ba85a313f448c4215884241e20ffd861025904ce182813283e7066c3cf41e184023d020edc2fb03c22e9c17c8b8e816302c45d141cba02a41dc1298e9c839307fc10a8dc080730e041a5400994b6397c74190e531be0eb40f990ed07ae167400490ff3342085c812890310d9002687283ad21da167436c839f0c0a072c0e48f190a4a15e4004803905a620cc16891c703b6079c812439f87ae07b410b90250b8659042f886e7073d0f867c9870687871bcc0f1436fb0ea1d22119c36f238a0dbc26184b90466089411183f908c6118400083ad9b6609b2119c3ad06de35d46d982cd07863f6c11943c38a42144c1f4841a875b086c26184b908ca5d8a1d4cde7009a26144084373956a0a24555436f88ca0da62908513082d0cee77682531db50cd627f801f29550c4e30c90c6860b2554077955c85fb11fc07691d6833b15dc158819c85ef1acc70b42518c5a0942169c1c9039600343ef42b1828e002cc294295a706032494f40c18af60302149c06b05610a1603583e282b7056c55542838616104213fc47104f905160dc814482370d1408d407980f601e213ac96f04f10946124801a837706ec368812c849709444b3424580d60dba120c6b1075908163f0813e83b3415c13a415587fe09fa0a0c191247e04b2098c53f26b220240988c29040a05040988155026e545cc7d81d9052614fc9ac81311555081629f93590262545c61341418262050429f9517048208149ac8cb68483050429f880926b2188a102c155026204dc0a0853f2a2e4d6456a82050e5605849b098fb03b1081629f87ec82630504141951704ca2024a8b8141026220240038ab933960cd40aac7f502aa12c20c3c4d9082a10620aad31b09ee05520a0c53f26b2050455588090a7e4c6c25f84f726b21fb423392470282545c0ec8187040a291c5a597a51edd081651086e326c6491442982850f6a52020c3d517028214fc9ac8c268283545c0038ab7000e14fc3f6931b09ee0bf494e814113b104c600381312c2227620adc007040a2aea098c00714ea2aec55c8ab70786001c55b8ab915762ac4c378a7482173dd41828e3681630b2c547401f89da16f425285911b6600fc05880170046515c08582952ac61b3c00f813102b636ac6768241048904c639681ed1e060f8434686090261056e27680b100460a54cce95630b16129400581870c66056a0c3c0170b221824346801f0e5a02c40f68db309da061c79488791e61061e00b85910c121a3400f8023052a558c367810b0b7a515c39681ed1b6613b40c388791a1a389412782411ddd061e00f8023052a558c367810b0b7a515c27681871a1e090200fc023052a558c2c5999d01620da4252800b0572007c31982490a91007e2c884a5007e0da400b86090d1a13b46d980b100460a54cce95630572092c18986cf0b16042c39681ed001616f417b824f05a60ca428e84e9003e0f9c6c8833a86271cb40f6908320fe0f84346860910f24202125c023052a6674252803f0496378214ac0171b6613b44c5424b821616f401194570162129401f999d2ac637bc6798d970d9e093c6ed824186520f9c296410b8046005c39683690b2207b4252803f004e002c6d984ed0b7a145414a810b07c21824205824b05720c4c7068de11bda37ac6cb8241049e37c428e8dda86270ae43468313210221e483f43138d1a0bdc12782d3061b17bca9442f79cfa21e473d42d3a09a21e4825424b8b22129401f801709da36cc08583e10c12102c346872d03da002c364851d0262061c12288791dde093c71242459b46093c6c741879de2093c71341319e02369443c8efe8217008c28a85bd09da36cc14a80b10261007e8698def219e420c86b801f1d55008e05884ed0efa008c08581318aee14aa085c0230a52146c29080170de21dfc3be85910b7a06d425a813103be))) (q (ReplayFast.packedGroup 6 0x64fcb8880790df21df41a2834707c6039c71e823700da019c08182c080f3012418d993f00b2003c0e14059809200c40b5819904990126018800500d6003c02c871b2c7616bc187831d00921df41a389090b220aac13a404980b21c6cb1d806b006216bc187800f000a0d2c32d805900621c6cb1d85af000a1d8c93484fd0c2626e402491c5040e09ea024c0590e3658ec01885af001e0d2c166806b061e0c7413a80590e3658ec01885af0ec649a44dc80050c26024c03c83ab009101e6049800d00b21c6cb1d876324d200c42d780050c2601ac18783651216616c27e83e100f2352a049c0590e3658ec01885af0ec649a44dc80050c26003c1a5985b0182033c049916b07c1024e02c871b2c761d8c934806b006216bc187831d063e616c2aa85f7034647cc28a8092818345cc138820680b3030400780310db2001448580ed00b2044409281730a2e14642b74059868e003c1338263063a648c8648058824b03b41a382cd000a0304485800f006204448e28173228a0dac367937d06810446166800f079207f4052838681db00c4007834b0efa00142c880ed022215dc915411189fa001400780310b220d2c3be8777018201ac13a8e5f1f8a0ae415b852305ae0dac3e8834081db0aac36f40c1801e00c400284fd0e3e4fc40b5812905da00542e9834b2d0a59fc37c88be806300c400d80050e8617fc9e28719271609ac00d87430bfe3f4a018c0c100623f4a060d38b09fa0304018906481830e24725403180624e2c00284fd0e865744006891681473a6c34e8e98810f449434e9122807342f473c90a91ef2411a018c039069600143a190f3006101b60258f1b0e55019e56a8abd06aa29e201cc005271613f49e28743274a1c6401c90f30bbd00e66eb815930ea3a341918391068d001627e8039000a1d0c9d28159044e4192002c089000a00e427e948b2786049409180251fe2007c6a54005800a019c01c82d109fa0224a4584413172132c0928225004a0d2c3bf877d0eee02ec0514005807200141c099011c71001600d80670072007c1a2801b000a096c139838a80cf00e4a5884d1079d00e6007806d00ce00e41a5829880db00e49c593c50e861c6411285de80cf1dfc3be8f850efe1ddc3be82d100d60694201841d2ff60114c7294872db100e6168806b05ba1314264803900ce021c39e86f9034a08d4021806c810f00e416e871905a201ac3a186030629019e01c82dd0e321c7c72582d1010e019c26484c500d61be40d2806d821e03b4060403985ba1c6438f8e4b09921314168806b00720534043807f03de019c39e96ff2ac616f424a81410535019e3a182271fa500e616e87190e3e392c38d82d109fa01aca44811129561d0c01c813f000a180c00d806d1fa6010c10d815d0576019c06882cf0d0e0dac06181bc80cf006c3a186030e320b44036806b099a019c4a581bc8577425c84482bb2181044616e94890e321344035873d266208d4ab184ed0222009216ec4fd29621d1416e83170692096c0ae802486930c5cb1d860309fa1d1448993ed290a009433e8be6862f52c416e800509fa1d14035814d010e01fc1b781ef04ea0c749f9838b05c30d2c01242dd8112639427e87452ff658147b282dd02920d1c3be802304ea19bc5f342dd9eca13f49f69485004a008c5f342d58caa0c8214fc29f0d3e24d214fd10f0d3a426a08ad327022a3c4214dc19f09e2244a147c03f0abd06560ca828f1d9e0ae47c4428f85760b1c76041bd83de0a3a0afc1bd05aa0e14025815f1409082e4478aab072a10ac1b641c99b96082c0e4420f87d219020edc5a9156106a60ab828282fb039c0ab817d009619cc542872b26ee12220bec34915a1055e003815702fa0e7a07fca3f000e03fa0cacf810b1e3b0a07fc04b13a603fc244417389fa049413d410793ba0b2c520410599fa0c8c14f40a39cbe16bc0ca83dd1f8902860b9852d014605a2032c347007b0fb416680a11fa603bc19180651eca043c13c803d05320414b3f81fc80cb02847e9832307da0b340328e4b04f216142be82a105321842032c0a11fa60fb4077806505c205d400d952f03fa041411583c8820b006c14c83c880cb25ec7e9831b064a0c8c1f680ef078a0b34082817508f2006c03580e7035a04a427881072ea255842698065033e024c28a92ed0281041618d929f062e033c16e40a187fe0fb42f086d90b5e48a4a2b94cd0e0636b48d88701092a12443358411020a4f3407a82cd00d60a8405081a90252067c176973b276106a600d833107ca083a0cfc107033d0416335848107da0b3400d806b03b63e8c0f6829b014207a42218107020a23540d481270c5507a67fc89a121dd076e00d83c70c16076c20582a103d110461ff85af23625ca4a6b94d9244a04fc16686830532175c23282ce88173fe471690ee87ff0fb403585550ec64a7493483fd07fe3f4c2d792290e065ca46d694d90e02125424883c106a251c47c9831f2e1e0ee40a58a5908660fca1ffc2cd00d60ffc2d7972906420d4418e86b504f110260d6838687ff0fb43b18fd307fb03bc18d96ef0f410fb683285af059a352c8d8877f0b110fa68ce800287cb039c22a83e514f10d26073891507d22b52050c0a104f101e6baf83b908b601ac25b810900f22352188c34915a20c444ee4029805201ba141c28315a2) (q (ReplayFast.packedGroup 6 0x179c058823881ff188434e91c3227d00e6166800900710306c6f803f01760b3404991c50832035c7bf8fa5000e028401f98df017600d404b91cd0155028601f8093039e15e48e2971131be02ec1669875001241c483a904720f241ac34e80a10182001c0668ea7109e3edc80d40c18006083c3e286ed05f5028616684188127637c01f80bb059a61d40048219012641c483a904720361a74b0f8ea701923dc2049d8df043207b401f80bb059a61d404980a1216e408485e85c30c42166449f40bb8abe00f2050c21931be024c8109875216e170c0f682cd217a1fac34d8ea9019a42c2049d8df012607b4c3a824f059a028405d80ff020a1a7435091330516205411e80c0820b093c166809722761884b1440ff849e0b3404b800700960bcc07f913b27be203c40887ad0f8e25940ea40ff8d3a170c35085eb226603060668eb68177028412782cd012e637c04981ed30ea02ec89d85c301da08fc2b880c081db203c40587ad102a075c179828c8183170c060828d0ac6206417c887d06850306003830b05e625a41a140bb8142093cc6f809303da4f7c407881310161eb43d88815051a0bccb0d81d68143093c1668097043261d481990350d3a16641ae40938012425c82c824f059a09e4880987521f61a7404991c506f1024e88085990d3a07b410c90270b86092a031ce1f1c5500f6004837d217a045c73c40199cce0ad41278188801300241a3800904ce0c8c6a580090036024c18e807500c600649e894d70646099c131803d01420a5417f82e68143002418e801b00ea099c01e80930e06124424b801908f21204131844303ca07a2031c0190012006c191826701ce102200cc063063a028403580090036024c03a8703048600640cf406386460c7403180a100d6002400d809300ea1c0c121819f065217dc13382632a5e37a4b9d83c88143002419182671a95018e18e8009003601d4049870309e2002400d8093063a01d4381847929ae099c131803d2dfe0dd2012c025227a44ec34990b6802f00d48cd8876802b00cc16d4009801200542e78092802b0024158801506460d1474680bb090d0056004854d06560ca40a38323068a3c44993848701760412004c323002a00247e94015802e0cac194831d0aee005425285bd0016147412491690b16003438087050efe36441ac4015863a005c03180750efe15dc19583290646070499c959d04923c44ba780150141018e1a58017868a005c1c08323070e067425285430016018a05dc3450646005c1c082a50b22030412480ed000a1c0c23c832b017503b6993842281830d142bd945711ba005c152859107020cac19180bb8442108c24a80ba802f030400b85cf0182007c36f40c18126005e00b80ff01da0c8c0838111003e030407e8f3f220a0ae486f411181da0c8c6a54107802e121c19183351a9503b600b862d00d6041c24380ed0caa0014086873b09de07fa083c01701ff1e043be92f481db005c07f854d0bba03b2082c54308f23d0c15f91d681ff005c2a68703062503b600b854308f20cac31686528183005c00f932130a5005e060801f002e0014035834506460c741948105043e0e2c086825b08f21cec24a84ef0df661840c240c18182005e07680170dbd03b630c80098126006c6d9834506460c74076838b0012097432b86c3022a1472076c09306460e040ca8093003636cc242811504910306049801b0c32064c049861900360c8c3a1865704b9024e30c8267069618641338547033901e600881ac80eb64fc006406d8cf6078c9f74025b10e42f4347869d217d00566af8d37057a3452006c025002a0034035800501ce150c1b8834b059a0044101806d2f8e04fc0a780752706082c3234075827e001c1028687202a450474e91350006034c06687c5217e384c3fd828911a501b615082cd02de11e42ab806b0a8611ac0c1875308ed00961a9800c802b01b400280e7021a0054006888f1e3e0c244f189e1004a2292036c00d111e00140868915001a223c0738005020e2b3495280258022401a00ac005001a223c4ec888f18d1003600280e7035a003408680ff1da10036036801501ce00140d68075069600947a9800d1da20b241988112804b0b347d891c504ce3e9471f8f791ee100560738005035a00540498bdf1da20d2c0128fb5058e3e5a00ac0e7000a06b400a8bdf05c2054200ac0e7000a06b47a981ed09de120400a406d89de12040738005035a01b403c81ed01263d4c00ac0151f4a58141a589a08127039c00281ad1346010c0778f8b012612940124093a61e3ed203cc06d001a43ccc8a8742801b039c00281ad00ea0d2c277807908120014c4d800d03d501e60738005035a05d203ac4ef000a1be42a296052b5a4714255406d81ce00140d6957d000a0472033c53f0ad5018e46e824880bf18b422b40598aee105a024c40f248d00c621b80070409003e0d4817c801b0014073800d019e0e049c181ac801b1c7c007800d06ae5cac17582e70e92018cb3f400f801e003400d805f02360c8c14b8074801b003c002800c802b125c24995ad0955003e0cb826c801b4a7c07384091ea63e5cb04815f055e082480f8dbe800b0034002803100b20054007834a800b0014018877d09fa0034094827b00b2012400a832302d1003602c80490062001427e989b1fe20c8c18d800d0246) (ReplayFast.packedGroup 6 0x14600d8051015e03b2028c0a505520a8c00d801f01aa03b402880ab0c5a017c09d863500b600245c440af8a8e02bc11e42458af662a211ec0bb007a087209dc13b08ad03b600b801a8103006c0768e35010100160028472847700144bc4239800a0a7a11bc005242d08d600282f68443001419d421f800a09da10dc0051fd904ce0028132821700140854219800a200a10ac00507dd084600287e482570014095420f800a17120bdc00502f5027e002809e80270014009401d800a00720d9c0050365082e00283ca841300141594207800a12320ffc005072d07f6002868883eb001412241f1800a415a0f5c0050c3d07a6002843883cb00142bf41e3800a64420aac00502a90766002833683af0014af541cf800a3ff20e4c00529cd070e0028e54838300147dd41bd800a34c20ddc0051a0506ae0028d008353001474541a5800a40aa0d1c0051ffd06760028e86833300148864197800a416a0cac0052131064e002910a831700148144189800a1e220c2c0051c09060e0028e8e82ff001476d417d800a34ba0bac005200905c60028ffa82db001413e416b800a388a0b4c0051ad9059e002833c82cb0014887415f800a380a0aec0052139056600290e682af001484d414f800a3a220a0c0051c6d04f60028ea2825300147ad4125800a438208ec0051bc9046e0028eae823300147504117800a385a08ac005067d044e00290188223001482f4107800a3a42082c005222503fe002902c81fb001488c40fb800a3aca076c005003603b42af800b04a2415a076c0051112006a073c14f03ed0306200942881770014af285b4816300140ec40af800a35e2055c0052bc900060028000814f00148638474814b00141484081800a0202051c005222d028600290a0813304e4037d66b100e1ef4027806e812f10941c74093878e5fea043c3d3094d01d62d781ba80cb001488a4063800a43a2029c0052bad012e00290c6807b00146ba4039800a4442019c005125900c60028f98804700146dc401f800a3e7a00cc0051c0d005e00282e8801f0014a15400d800a2222004c1c91b9600241728dc4801308344874005802e001400f80f50096003c00f8005059a006c00b800901ce003403a801906ee110c8808dfd20b23a14310802b012e08fc40889110f8e0b2c0534019801e006c0068075000a0b3400b8009111e00e2006c00506c6003c00c826d000a05fc166801b002e00240068443212e44046fe905900463ab40c58f96801b003c002801b06ce003200cc005001e006c01e8033001e006c00c8031003e03d40028017009706640a9401f800a003c00d801f007b64ac006403b86e62a2a00fc019001e0b3400d80170012007c01cc311220237f482c81671d0900ce1408038803f0014410801e80630c440078017001237f482c909704da3a140328ff9012e281c87d401f8032003c00d801f068e039c01d8910804702641d4401f8032003c00d8283000a00243b1893307fa3c7a00cc00f0036039c1718005801e006c00c8075069a0b64007801b01ce006400281ad00ea0c6c09e4019803229d4007801b0032012c5554019801e006c0738911000e003c08c801b068e1e4a007c01f06961d74004800f02d21df432c801900623f4c1fe80228063151c3ae806b25c60114a43838c8047007c004813f0d0e00c40e54019801e007c1a5800902d21df48038032801f007c1a580091b664b8c00c800f0efa1064008c0db07d5003e00f80110696151c0d58217054e16546d9875d32ba1e0c32f864d0a9a40e4011831b001d004627380108047005c0738195035a036c9aa816d075a43d2007c01f002e01ac1e0801102fa055c0078311083e4f0a00cc01f069636cc971875d002e0024035803d02ca5a7c01180bb0cbe19342a68019064a0c6c15683c101c200446a240198012006200fc3450012007c029803c803f002408d86d70176007c6d9854d26423314243867f09060cd412780fd1d3d00ee55d8ab715560d7c55c40178076005c0048e691d0a021cc6f803f30ea39e405d8e99059a3a6c05180931cb20864b888e9f0e86018c0b8814d1c7d024e31082110b8603b411d4087802e3a1472882c3056e38ac74080ef2a5e38fa01dc017001201ac00d8d091d0a021c728827f058a0adc74f94950efa0c94ad8803b05e2121a043c01b31be00fc05d405387020faa01cc0090dae03ea019c0090429005e01c82cd0066005c00480a51f6100e601c801700121b5c0b4811b04521aec15540398072005c00480530dae094c06a8f5280a700e4019801700120b3413c8607202644ec06591330b3e3adc02991412cd240d40fa823d060d014e0299212807300cc00b800920ea0b3436b80d5096500ce00b80090c7209d40b480cb01b200cc7e88ea720da16944a787dd0f921ec4c4e90772cd2406c0f890588067025c00b80090c7205a4ce28017001218e40b480a5015600cc7a94017b1be00fcc3a80bb059a024c0e79711238a165c0508097007202bc3108087002d02be04b913b224a241489980d7015d005e86090a907ce1bb400b40878c420b3400187c50f9220dc3d8863f01fe021a057cf7f1f623eb47d286210d3a00d40574039814200fc04981cf0b2e4714b8898df017661d40608007012e0b3400d80e70072021c01a80ab0f8a1f2441b87b1073a0e8424080ff2276)))) (q (q (ReplayFast.packedGroup 6 0x13bc03d80510c76019435485431b024b3c2b481912f160e34041c02b014501ee2778535000e4a74131874f0a8605d496e849b0db203d43b8936f297d00c60078007004215640e484e1131a03d413e80f300f6022404180d501ae07bc2a1820b030e00c40df99aa805f041c04b81d3000e008404b875d03660724a2c802f04d5041e003826681ff072400380730ea20992051c687014503ee306803681a7459c89a8449006d02ee04b81fc8167118401b40af84720192024c6c5009100ae015813e815311e42658123060a05b204bc097001e0a3c05740a5833a05c412c81948133022434a40978a8e0622043c449002101ce1468ab880e313ec01b406f83b2082202cc22f1c11013e116823c8093071c028403182ea2c2a013c2a1003e035400740198a6250b2009c5ef03e100465578007049d003e0098019001e367400880270062013c02c8171023201bc0398005039e16b402481cb07a602540268425012e1f3c3e687d3106e1eec3e18849073a0e6c03880a9089e169c48d4073801e01bc0188073054901be00882a50132009c316800f00b205f40de801300220014037863480b3004400982a500b202640024059810e009c3168011002618d402c8000810f0044152811300620064027800f046a094c00981970b5636741528087039e01ce06d9960809f009c15296310062003c067996080630a940188117019e0502024c0bb0ad100c615280490032003c009819d004e00446ce82a5000a053c1e980370b5a013405981ab0376039c0d881ed0c1a070c03982410f6e59e40c1402780220064009800f1b3a0a940328031004e00143f8893107a620e43df80a5009e0864026811300e5013e90880e7038607b40278072814b019449888390f7e0f4c12f80a50432484407381c103da26f2052c5a30226021a013c00f004e0a92024c0db028100c60ce825f02e100460078017002600c4152400f80260a94007801100631af435d80048023041c00c801100260a94024800501b60294094856d00610296152801301f60012007c0190022004c00782a500ca001405280fb01a606740c5856d0325034e06980ff170220e43df811f023604f410089bc823f2e0441c87bf2712044e0f680e681ff0fdc0d440fb81b60a5a052c013001e001415286b700ca004400c82a30422066408280a32c822092007c00f00ca004415285b3044a18f402486bf020e03fc051803912860a7c07d404980920a92008c2a5234a029400882a5002614e400240a5854a085c00980e70a721af4002409981b60aa2037c2a70439012611280e6802705d400980170002459c09a91a6804f036c10940138026026401385b7075e074405d40138132009c0ba85b7054a1aa4206811f0ad2115c20783a3075e18a401b801300de510414e81cf05fa044c02480a482270c0c21f406f8002014409c802da49a0722015c205000e09ea009c02702ea0ebc20785b70ad20264152802b042a06140e6822500260142015c02702ea0e8c01b83af0826103c2db840d0d5202641528113288201bc015802d02fd044e0e881128273178c41a4113839e0f642fa4099804e16dc152817507461034207805f054e58c423c821d0aa2155410e8871014a05a2013c1750b6e0abc8d383b30016009c022840f082610340a3806f806e0a940e780bb042a0f6430a85690bea09140e586e9043607b404c811300de04e4110816a8227044c12981c2813305fc04c81c0855f103c0ba841331260002138c271000e2b92155d167006d0aa6ab88000854b0a9400642a78a820002152c1f1064e0c342348000852f54fc011411d823a0a5c0ae42a3820a006410080fe842305d4108429f819e007a14bc3d70329055e0ab815d07a20652002c3f500090a561dc8036835f1c0c07e407989e600da02ac0550082082200ac1af0b561fe400a881705dd001600280368037006c03c429180360c42141c01b05050a3600d8792817b006c05e415b8036056a144c01b0bd909fe00d980284fb006c22a427b803610da13cc01b1f5109de00d8ca284eb006c4a44273803625120d6c01b035909c600d8c9284db006c611426b80362882133c01b1641099600d89f284c7006c615425daa6e10f2117d11b07a64472106c873045e05ca0f0cdbb041a078210fc5432342067a0bac1751b660a9c02541bf8bba055410f91d682eb13640ba8172807b005c01e91d682eb06fc0ba425b892e1c1a128c4f9065d06de0db974104aa4ec2127c01b183d08ce23c8233234d022e0458036849b0fd401b420b83e200346f1804a83bb006c0ee408f811e00da017c02f0415072613281c884972c4401b42478802531c01b41898eba062211ec8eb02e507de5f5817281e7006c07941c98036309a01dc01b007500de01b81c880b311a42a08059048d072600d8c1c82e7006c1e4410b803606b4085407583ee01ac0e4871b08de232c33b867529461d1430482df0d5a01d41bd8173021a352c8e2841882e705543a281732e220dbc11bcd4501c107de03581c90e360bd43a441c9b25613f4926813b803608da076c01b1815039e00d82aa815703048de8ba0814b006c07340818036244202dc01b155501460fb801b8fea0204052805106b61d8cc75946d22d2133439282a90036016c0b681670392189c738852908b2185202dc2a9003614748bc8459080d) (q (ReplayFast.packedGroup 6 0x18e2df804700ae1592010c021238a011c2df8075044e018c05480b504a2213203ac021238a0a642df807508d6000203ac1b501ca038400d827906420002030c1050d3a028202dcd831ab21a646c44031b0ea0002010c06108d60084096803101e201ca018c0210b7e011c02d91c50062023c07d80a3099a00da018c075003216fc02381190a8600c42c580ee806316fc39d803080eb0084b0885bf008e04b48e281b508ea126403a811900ee0d8491e407780a201cc0e486e5030e44da03ac073026e07b4047807503921b9470a8e9f00ee5dd4001407586c2028a010c02108ea0186b0880ed00010086b0885bf008e016c09691c500ea48a438185c92e42040407693c3015e0184441822500420142030c0ed0a8616fc023805b04660274063806101c1031e28d841a813b06d44ac809d018d01d602385bf00ea04642a186f301dd01d68e280190b7e011c02d808f01f605c401b81fb29260634998804903d2590c03a917881df006420d8403006103b604491c48043008487a40eb804e0002063c5f711a902760f4809d01c102f61c18050800f001c0ed40bb800e053a05ac007052102be00382828077001c01d40a9800e02f204fc00702b50266003827e8007001c0014091800e276203fc007156101ae2db81348043113487d85e70d42178c5df8299212d0066096801901da01440198299025a03b4028802129ae00642fe80ae8043106400c80ed00a204b401085cd00660a6407e4021803200846d9806b05320122035c0ed00a204b4039802100fe17543a0806a80ff01cc028895d00d707243728039227e1a6c8a1405780f213ac08c4021825a00640109065018e011403580ef0212043c10f807f046100862c281df026500660768051083202ec8e2817301ea006404f80210602179c04c807b006e03540a84021813e006407a871d02e604b40768419238a05b43c6895900a216142bc806b28ae1c1c2478543075e040418c841b0bce146c20281b70012015c04888d501524d3c5ea8021005644f204fc4190b0a15e4096825b0832011407a857904a200642c18284803303d420c91c50af202d400c80450126094408c94870a86106c28d809f2ac100662e880f50e3a10648e285850af204b4075841b0a3610148328707075e1fcc00c8d4a81d716142bc812d0a8603aa07ac12d01e900ce019807281fb03b4169805081eb01cca6b80f183921b9407e40ed804e394a075c70720c9031e2c285791a96096c7e940bb883247140aa40b3889a09c202dc07109e20462016c00700b50086294851b0a420cb45ea87a4803301ac07882551fe1001e09080210032001c92680bb0205008600c802d02c20064098872d004202cc90592c529ae16ecaf680c68167006409880510042178c27580b30c9e20d2059c0b3018f0064098805102720082059c02108f2006429f85510e5a04843b1886b02c213ac098806b022e57b4ab094d701d656ac0a4829a804311e400c853f0aa21cb4090876310d60584275813100d604040cb81952e52535c0bb91b10336079407f879d016600840cf40b3803202cc07a93d1011a03b414c80c701c103fe39681210032065c0b08177236207940ca8101016614fc0bc8763000e09340a6820701fe0d340a1826a82ef006408080b30a7e13aca46841882c302ec090c5730031040e13b81ae81eb025c039853b003204c4028863b249a019409081992c2203fc0b0819d11761fa40bb80f5020614f437f419d8032025c098924d00e601440e486e52f8103b603c80ec8333673400c41978202383a0cac1012589049e0159448814703ec3224021824e028a00cc00704da0084003826d02063b6400c8072804300847b941918b721a520c5c5b900be09a20c4c5cd00b9061e2268080830b01742e885cd0e11060e08b95ed02520a620c0c537001d024602b809081db0a54076810682ff02d4089417d8b6e04fa0bcc0790166159a0b5c40102d505062dd81188147028c2694019914a006436c83990281044e04c811282e301ec14a803682d70a5421e401584b200520b4c06903c1058e04b820a829f095cc83401989ae0062036c1b900d9051e0ec83c080430b2c010405f812e017a097c097025d050604b820e827f025c2b4413d812e18d209ac09708ad04b604b85b48253025c3544121812e069a08fc09708a104661e383b2822f0f1c30b403787f200da089c3f1006d041e1f9803682030e8c01b40f9874e00da079c465006d03b622d8036811b023401b40b58bf600da051c3bd006d02661dd803680f713e401b403180d604b2017d65b281d0086017800701da00840e484e1110a6034433807310c2025ca6586d9094500860038267005e03b401081dd012e074a010c00707b609ac09085350e3601d402880210f4a0d344be94e501ea462c91d88630ab600da010c555118201442a1876308f221ac6c08021001e02642b4817a8043001c0b0802100f6218c432918b24b600c40c0407b8a6a156c10180368063001c6c0816104ea09cc0108535297e05e407a810101f202d49af83c3002100be0178073006207240039385253a098a018c107005e00c4003802100e6058429a807b253a098cb36874f069a4ff4135847506fe00dc26f898d09b603d436c8c3680f7041c01780310ab2000409d801f02c607d2018c007004201cc23c800f0062) (ReplayFast.packedGroup 6 0xa6404b80328013003400482990452003a004c4190b620034013801f00320172002c00d004e007c0028009045206142d685b108310026002800d004e007c0048419286216c408c8185008e005c14c4009800a0034013801f0b5a00dc0c24005801200142008009082e1464009800d01aa032c21e84cf031e04ec2008009082e00340658ba10cd2009c297801300a20a0400f8089005500260098401001a009c0288281003e002406a80cb00822e8421e8669097a1334005829902e600849f294310a5e05041fd80990e8e0722010c01f001a009c028800900160a640b985e70802032c5d0843d076a19a4034839900260a0431c86a5113620fc1ef84df0101002e006800b01962e840208027003e039c044802102fa50c2010c14101dd002e010822309b10026004800b0b6e012c00684012b3e009c017813f053205ccb328022805f037c2a9800d0e1212f426784c3005e00de0078298805f05ccaa980228017002406f80bf018a004c00f9431001604640228047005e1c24478813a805f4f942978013001a009c0288281003e19a40bd8299005705cc1fd80808017037c00685790af616fc0b684e9053205cc8e780228013154c00680cf005e1e344ac800b0b7e00f45d084012b3e003414c81732cca0022005c02f2862003406780c117421004acf801f0232002c023817b005500be00680cf01822e84200959f004e16dc09f802100570a6403b40138802003429f8067019e0972006c00d002600ac01b853f0ad600bc2db80490d0e04fc3938e5b01560084064820c8097003c0104049805600dc29f802f0b6e01b42b29247015a02d402b9601046d00de015800d0026014400e801f006e0b4c051805b0096014c05a8413081a031c5d0959f0e1202fc09d8021099e130c1df80b106660154af6806f008a522a01bc013001a00ac05280bd0042013a015c00d0026007c20c8049093200dc015805f0d0e396c34180c102ae031401d809f0512022402c405f80260034015803700a2014c04f80ae805700dc00680130a7e01b420b809f08021a1c0159120806f0da4006801300a200dc058805f0aa214fc19984010d0e00ac069801080bf00dc20c804908ba0034009801f00be04ec02780b500961c241df805d01120002027c7271cb6013a02fc013001a014c34381eb018a0302029c013001a007c02580c51741012e028802b016644d201bc013006e00c403c4037802621ec20c818b161600dc0399611022a159492384f5225201d2024c4190026020c00f4013801a007c098807b02ea1064024800f00a60644044801b0026038a024c07b02ea106402581f10a6e0c9a006c01d001a01ec0ba841901160b52006c00d06ce0034035801f009215543b1816f025602f422e91d708f20462024c06b008e0ec40aa80b100be0122036c1a100cd01ae585801d083201b4058862d003e01ac22e819b0f42022e1b3800c80db10640c581e30019012605e845d0932051a006c08b001a012403680b1004221ec585816680db003404580bd0316007422e8499033601241c987a10ebe0514036804e811700340b1408383e201ae316818b027a01ac029400d826201ec09d804b03e2003419380890a6e03d203dc4750179012600f805102c602f4024807b031604ec04180b50116022401d81f6811703842ba820c810704ec05e807b0316007422e84990336007c045808901060e92045c18930b5020e0708575045501ee05e845d0932007400f80b100422c2c0f9807901ca000203cc0a100a101260b180bd08ba1264028801d003e159492684b90392178c02480b1004221ec585941500f207ca024c01f00a249340e485e30aca12e429f8163009216842008079814e01c6043912e8093007405e845d09320d4201bc097023e02f2017c1e9067202f200fc0370ec600dc024801f017a00bc22e8499003a07ca01bc049005e091c00f80bd08ea020a017c049003e02f423a80710a7e01e401b8369082e14a4200802f014e044a01bc049003e02f423a8021016200dc05393ef009d00de024801f017a103407c807100f2092c29f84752cb6117424c801d02d60a5406180c9006e07bc2e6814a80e3012400f80bd08ea117400e807b02d6100414a80c3018a02fc09d8071011603c401b8021016203e420985cd08f6396c2d0806e80f7007c02480a700f6023412680212cee02c203dc049014e014400f803b02e602a401084191cda01ec8b181c881530124053801f01624fbc475401f8152035400f40a9855603aa053c49f1f2617340a28e6d01da1062024c049004e03ec0734049809205d420c80a7009205d420c86490caa07c42f780a90cc9012602880ff070603fc02481291cda04bc313816b016202fc1244049883205540f4804909b2147c05440ff80a2025c039863b00ca16b402f8181016103f6143802c81f7023400740a181420414350803881eb1b2c0c8804a81e301c4045810681df043483240bd817a1062076c02102d902ce22480b281cb1734113805c814b0034097804a80a7014c05283d103ad01ee03d817e802b025400a40c780be07c205ec02102a902d636480bc815f44848528699223902a604680e0814716dc2d88048813b008400f80db081e0552047d5790391008e0b4802280ef05cc0f3800880c703640004021804211a4031802080eb072437280b502b1))) (q (ReplayFast.packedGroup 4 0x179c0e48173038a04b4039800f0c7212640c5836100261a5c00a801101020edcafc853310c62194421928703c610a40d6850925a2191200ac00d00160014079846b00a2000c2f38173038a178c0e480db003a11a400080d7013a003c24c83612c76006a009c00501e6000406b80db001a027408e400f823a014434e80648007002c0068005013a036c06880d7000211ac22c80f3088a014408e815f0352046c0c983d5079a000c04a804d0f8a1f043e387ad106e1eec40587cb1036003c0f481110c72484c05c823f0c4a1a8a007c7cb009a00d404a805104d2009403293ef10ee06940fc8fc900520a2c0ea80b701ee0d3c3ed400b801a001404e80db01a2035c000846b00a21164079820d01624fbc005811d17e606a408d81a3002a064a006c00508d6036c0b1400b823a1a5cc8740018bc20014235846908b203cc222800b023e01cc00880812bf6219c41d92eb00d20002005c00508d611a4031800508d611a401881548013025c03980fd0c761aac44d92db2bf60202002c01f001a009c028800500721134224827100160024006801f249a16b40138182801700b4002800d004e014400f8087001a009c00f800b0532003c044812506120242005c05102e6179c0b24009803e003401380050012002c02881730bce01c2005c02700a2) (q (ReplayFast.packedGroup 3 0x14407981730bce0412003c001000a11ac028846901e61114003803b02e6179c004809d02ba06a40c9826f04c200d403280bb0221001e0018001000a11ac02880f3011e0014003800b81b200da003c007000a11ac028800100c20192003c763001615540398003000a11a4222840f0b72003406e828f007e126400782ad30ba262c040807f000e1bda007d4570525003600280cd081e000c000829701e5002e38d81b50aaa000c000800501e602248b0864501d213f448981530246024c2768043021e235414c876301ba535404d82ac80070004002846b00a211a422c80f3088a035c06d801d001a027400580030bc6) (ReplayFast.packedGroup 2 0x28001012e047c2a3809d04750006001800508d611640938003000200140798469000e00240058155081e0a5c044800d03fe042a006c009000a03cc0008003000e002c0588155081e0a5c0dc85550ec6090c002807d010a07bc46a847f05590026000800508d6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38285 : (runProg 6 (evenMask 217) (s38285,get4 s38285 0) p38285).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1.H3 := by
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
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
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
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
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
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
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
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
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
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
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
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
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
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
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
  have Z1042 := (m.sepC 20 (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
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
  have Z1123 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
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
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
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
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1372 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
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
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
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
  have Z1466 := (m.sepC 28 (by decide))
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
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1549 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1554 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1571 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1591 := (m.upC 30 0 [26, 14, 62] (by decide))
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
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1653 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1654 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1659 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1665 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1676 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1697 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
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
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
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
  have Z1838 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1847 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1852 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1861 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1913 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1936 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1983 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1986 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1992 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z1999 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2009 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2038 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2041 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2055 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2057 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2066 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2071 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2072 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2077 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2078 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2079 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2084 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2085 := (m.upC 39 1 [38, 55, 7] (by decide))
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
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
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
  have Z2179 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2180 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2195 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2197 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2199 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2200 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2205 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2210 := (m.upC 42 0 [43, 40] (by decide))
  have Z2211 := (m.upC 42 0 [43, 46] (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2217 := (m.upC 42 0 [40, 58] (by decide))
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
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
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
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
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
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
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
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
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
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2686 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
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
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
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
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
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
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2966 := (m.upC 57 0 [49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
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
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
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
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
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
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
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
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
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
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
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
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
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
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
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
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4165 := (m.poolC true [13, 41] [16] 0 0 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4167 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4205 := (m.poolC true [14, 26] [16] 0 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4293 := (m.poolC true [19, 47] [16] 0 0 (by decide))
  have Z4295 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4373 := (m.poolC true [22, 26] [16] 0 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4375 := (m.poolC true [22, 26] [32] 0 0 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4381 := (m.poolC true [22, 31] [16] 0 0 (by decide))
  have Z4382 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4383 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4384 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4397 := (m.poolC true [22, 41] [16] 0 0 (by decide))
  have Z4399 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4400 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4405 := (m.poolC true [22, 55] [16] 0 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4407 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4413 := (m.poolC true [22, 61] [16] 0 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4509 := (m.poolC true [26, 62] [16] 0 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4673 := (m.poolC true [41, 47] [16] 0 0 (by decide))
  have Z4674 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4675 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4693 := (m.poolC true [47, 55] [16] 0 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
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
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [40] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [46] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [40] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [46] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 63] [40] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [46] 0 1 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6252 := (m.poolC false [15, 24] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [15, 27] [46] 0 1 (by decide))
  have Z6284 := (m.poolC false [15, 54] [46] 0 1 (by decide))
  have Z6289 := (m.poolC false [15, 63] [40] 0 0 (by decide))
  have Z6290 := (m.poolC false [15, 63] [40] 1 0 (by decide))
  have Z6292 := (m.poolC false [15, 63] [46] 0 1 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6364 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6398 := (m.poolC false [18, 63] [40] 1 0 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6448 := (m.poolC false [20, 63] [46] 0 1 (by decide))
  have Z6452 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6520 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6530 := (m.poolC false [24, 63] [40] 1 0 (by decide))
  have Z6532 := (m.poolC false [24, 63] [46] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6549 := (m.poolC false [27, 51] [40] 0 0 (by decide))
  have Z6552 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6556 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 63] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6592 := (m.poolC false [29, 54] [46] 0 1 (by decide))
  have Z6597 := (m.poolC false [29, 63] [40] 0 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6599 := (m.poolC false [29, 63] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6626 := (m.poolC false [30, 63] [40] 1 0 (by decide))
  have Z6628 := (m.poolC false [30, 63] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [39, 54] [40] 1 0 (by decide))
  have Z6669 := (m.poolC false [39, 63] [40] 0 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [53, 63] [46] 0 1 (by decide))
  have Z6705 := (m.poolC false [54, 63] [40] 0 0 (by decide))
  have Z6708 := (m.poolC false [54, 63] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [57, 63] [40] 1 0 (by decide))
  have Z6712 := (m.poolC false [57, 63] [46] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 54] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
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
  have Z6939 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 63] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 20, 63] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 30, 57] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [15, 24, 27] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [15, 24, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [15, 24, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [15, 24, 57] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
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
  have Z7392 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [18, 20, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [20, 54, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 24, 54] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 24, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [24, 51, 54] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [24, 53, 54] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 53, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 54, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [30, 53, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [30, 54, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  intro h16 h23 h26 h30 h64 h70 h72 h78 h87 h90 h92 h93 h102 h128
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u29 := (R u93 Z1466 93)
  have u38 := (R u102 Z1943 102)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s38285 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3498,(R Z7457 u30 30),(R u1 Z3 1)⟩,⟨Z999,(R (R Z4938 u23 23) u87 87),Z999,Z999⟩,⟨(R u109 (R u102 Z1918 102) 109),Z5503,(R u109 (R u102 Z1918 102) 109),(R u109 (R u102 Z1918 102) 109)⟩,⟨Z2665,(R Z6850 u30 30),Z2665,Z2665⟩⟩,⟨⟨Z176,Z3800,Z7638,Z176⟩,⟨Z1201,(R Z5068 u78 78),Z1201,Z1201⟩,⟨Z2155,Z5705,Z2155,Z2155⟩,⟨Z2834,(R (R (R Z6991 u64 64) u70 70) u128 128),Z2834,Z2834⟩⟩,⟨⟨(R u26 Z476 26),(R Z4188 u78 78),(R (R (R Z7765 u64 64) u92 92) u128 128),(R u26 Z476 26)⟩,⟨Z1421,(R Z5192 u78 78),Z1421,Z1421⟩,⟨(R u45 Z2299 45),(R (R Z6066 u30 30) u70 70),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R Z2994 u90 90),Z7233,(R Z2994 u90 90),(R Z2994 u90 90)⟩⟩,⟨⟨(R Z746 u16 16),Z4506,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1665,(R (R Z5333 u23 23) u87 87),Z1665,Z1665⟩,⟨(R u113 Z2510 113),(R (R Z6669 u64 64) u128 128),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3204,(R (R Z7343 u16 16) u92 92),Z3204,Z3204⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3572,(R (R Z7511 u64 64) u128 128),(R u65 Z31 65)⟩,⟨Z1025,(R (R Z4969 u23 23) u87 87),Z1025,Z1025⟩,⟨Z1996,(R (R Z5545 u23 23) u87 87),Z1996,Z1996⟩,⟨(R u49 Z2688 49),(R (R Z6907 u70 70) u92 92),(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨(R u65 Z237 65),Z3858,(R (R (R Z7659 u30 30) u64 64) u128 128),(R u65 Z237 65)⟩,⟨(R u72 Z1243 72),(R (R (R Z5088 u23 23) u78 78) u87 87),(R u72 Z1243 72),(R u72 Z1243 72)⟩,⟨Z2206,Z5776,Z2206,Z2206⟩,⟨Z2859,(R Z7073 u30 30),Z2859,Z2859⟩⟩,⟨⟨(R u43 Z531 43),Z4248,(R (R Z7816 u64 64) u128 128),(R u43 Z531 43)⟩,⟨(R u93 Z1496 93),(R (R Z5225 u23 23) u87 87),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 Z2322 109),(R (R (R Z6289 u16 16) u64 64) u128 128),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R u107 Z3037 107),(R Z7259 u30 30),(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨(R u72 Z812 72),Z4588,(R u72 Z812 72),(R u72 Z812 72)⟩,⟨(R Z1756 u38 38),Z5376,(R Z1756 u38 38),(R Z1756 u38 38)⟩,⟨(R u49 Z2527 49),(R Z6748 u16 16),(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨(R Z3260 u128 128),(R (R (R Z7376 u16 16) u64 64) u128 128),(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3661,Z7571,(R u65 Z65 65)⟩,⟨(R (R Z1068 u23 23) u29 29),Z5016,(R (R Z1068 u23 23) u29 29),(R (R Z1068 u23 23) u29 29)⟩,⟨Z2047,(R (R Z5571 u23 23) u87 87),Z2047,Z2047⟩,⟨(R Z2758 u38 38),(R Z6933 u70 70),(R Z2758 u38 38),(R Z2758 u38 38)⟩⟩,⟨⟨(R u72 Z331 72),Z3881,(R (R Z7687 u64 64) u128 128),(R u72 Z331 72)⟩,⟨(R u26 Z1317 26),(R Z5135 u78 78),(R u26 Z1317 26),(R u26 Z1317 26)⟩,⟨(R u107 Z2230 107),Z5811,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R Z2887 u128 128),(R Z7177 u16 16),(R Z2887 u128 128),(R Z2887 u128 128)⟩⟩,⟨⟨(R Z588 u16 16),(R (R Z4375 u23 23) u87 87),(R (R Z7850 u64 64) u128 128),(R Z588 u16 16)⟩,⟨(R u93 Z1518 93),Z5268,(R u93 Z1518 93),(R u93 Z1518 93)⟩,⟨(R u109 Z2358 109),(R (R Z6398 u64 64) u128 128),(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨(R Z3099 u128 128),(R Z7293 u16 16),(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩,⟨⟨Z906,Z4700,Z906,Z906⟩,⟨(R u107 Z1828 107),Z5410,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u49 Z2576 49),Z6779,(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3372,(R (R Z7410 u64 64) u128 128),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3756,(R Z7601 u30 30),(R u65 Z127 65)⟩,⟨Z1122,Z5047,Z1122,Z1122⟩,⟨(R u102 Z2086 102),Z5663,(R u102 Z2086 102),(R u102 Z2086 102)⟩,⟨Z2778,(R (R Z6962 u30 30) u70 70),Z2778,Z2778⟩⟩,⟨⟨(R u72 (R Z402 u70 70) 72),(R (R (R Z4134 u23 23) u78 78) u87 87),(R (R Z7735 u30 30) u92 92),(R u72 (R Z402 u70 70) 72)⟩,⟨Z1401,(R Z5164 u78 78),Z1401,Z1401⟩,⟨(R u43 Z2248 43),Z5866,(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨(R u26 Z2956 26),Z7200,(R u26 Z2956 26),(R u26 Z2956 26)⟩⟩,⟨⟨(R u45 Z622 45),(R (R Z4408 u23 23) u87 87),(R u45 Z622 45),(R u45 Z622 45)⟩,⟨Z1608,Z5300,Z1608,Z1608⟩,⟨(R (R Z2459 u16 16) u64 64),(R (R Z6532 u64 64) u128 128),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨(R u109 Z3145 109),(R (R (R Z7319 u16 16) u64 64) u128 128),(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩,⟨⟨Z982,(R Z4915 u78 78),Z982,Z982⟩,⟨Z1862,Z5447,Z1862,Z1862⟩,⟨Z2628,Z6818,Z2628,Z2628⟩,⟨Z3451,(R (R Z7433 u64 64) u128 128),Z3451,Z3451⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3506,(R (R Z7467 u64 64) u128 128),(R u65 Z19 65)⟩,⟨Z1003,Z4948,Z1003,Z1003⟩,⟨(R u109 Z1936 109),Z5508,(R u109 Z1936 109),(R u109 Z1936 109)⟩,⟨Z2672,(R (R Z6862 u64 64) u128 128),Z2672,Z2672⟩⟩,⟨⟨(R u72 Z184 72),Z3816,(R (R Z7642 u64 64) u128 128),(R u72 Z184 72)⟩,⟨Z1219,(R Z5072 u78 78),Z1219,Z1219⟩,⟨Z2178,Z5756,Z2178,Z2178⟩,⟨(R Z2838 u87 87),(R (R Z7003 u30 30) u70 70),(R Z2838 u87 87),(R Z2838 u87 87)⟩⟩,⟨⟨(R (R Z506 u78 78) u90 90),Z4205,(R Z7776 u30 30),(R (R Z506 u78 78) u90 90)⟩,⟨(R u26 Z1425 26),Z5199,(R u26 Z1425 26),(R u26 Z1425 26)⟩,⟨(R u45 Z2309 45),(R (R (R Z6100 u64 64) u70 70) u128 128),(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨(R Z2998 u90 90),(R (R Z7237 u64 64) u128 128),(R Z2998 u90 90),(R Z2998 u90 90)⟩⟩,⟨⟨Z750,Z4511,Z750,Z750⟩,⟨(R Z1675 u128 128),(R (R Z5337 u23 23) u87 87),(R Z1675 u128 128),(R Z1675 u128 128)⟩,⟨(R u113 Z2514 113),(R (R Z6708 u64 64) u128 128),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨(R Z3208 u128 128),(R Z7351 u16 16),(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3615,(R Z7532 u30 30),(R u1 Z36 1)⟩,⟨Z1034,(R (R Z4974 u23 23) u87 87),Z1034,Z1034⟩,⟨Z2017,(R (R Z5549 u23 23) u87 87),Z2017,Z2017⟩,⟨(R u113 Z2712 113),(R Z6913 u70 70),(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨(R (R Z269 u8 8) u38 38),Z3862,(R (R Z7672 u64 64) u128 128),(R (R Z269 u8 8) u38 38)⟩,⟨(R u72 Z1247 72),(R (R (R Z5103 u23 23) u78 78) u87 87),(R u72 Z1247 72),(R u72 Z1247 72)⟩,⟨(R u43 Z2213 43),Z5780,(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨(R Z2865 u64 64),(R (R Z7117 u64 64) u128 128),(R Z2865 u64 64),(R Z2865 u64 64)⟩⟩,⟨⟨(R u107 Z548 107),(R (R Z4260 u23 23) u87 87),(R (R Z7832 u64 64) u128 128),(R u107 Z548 107)⟩,⟨(R u93 Z1500 93),(R (R Z5230 u23 23) u87 87),(R u93 Z1500 93),(R u93 Z1500 93)⟩,⟨(R u109 Z2326 109),Z6300,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R u107 Z3045 107),Z7274,(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩,⟨⟨Z822,Z4620,Z822,Z822⟩,⟨Z1771,Z5380,Z1771,Z1771⟩,⟨(R u49 Z2531 49),(R Z6754 u92 92),(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3317,(R Z7388 u16 16),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R Z87 u70 70),Z3696,(R Z7578 u92 92),(R Z87 u70 70)⟩,⟨(R Z1091 u87 87),Z5020,(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨Z2055,(R (R Z5575 u23 23) u87 87),Z2055,Z2055⟩,⟨(R u102 Z2763 102),(R (R Z6937 u30 30) u70 70),(R u102 Z2763 102),(R u102 Z2763 102)⟩⟩,⟨⟨(R u72 Z384 72),Z3885,(R (R (R Z7696 u64 64) u92 92) u128 128),(R u72 Z384 72)⟩,⟨(R u26 Z1327 26),(R Z5150 u78 78),(R u26 Z1327 26),(R u26 Z1327 26)⟩,⟨(R u107 Z2236 107),Z5854,(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨(R Z2891 u128 128),(R Z7183 u16 16),(R Z2891 u128 128),(R Z2891 u128 128)⟩⟩,⟨⟨Z592,(R (R Z4383 u23 23) u87 87),Z592,Z592⟩,⟨Z1560,Z5274,Z1560,Z1560⟩,⟨(R u45 (R u43 Z2383 43) 45),(R (R Z6448 u64 64) u128 128),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,⟨(R (R Z3103 u92 92) u128 128),(R (R Z7298 u16 16) u30 30),(R (R Z3103 u92 92) u128 128),(R (R Z3103 u92 92) u128 128)⟩⟩,⟨⟨(R Z930 u90 90),Z4716,(R Z930 u90 90),(R Z930 u90 90)⟩,⟨Z1838,Z5417,Z1838,Z1838⟩,⟨(R u49 Z2590 49),Z6786,(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨Z3380,(R Z7414 u30 30),Z3380,Z3380⟩⟩⟩,⟨⟨⟨Z141,Z3761,Z7614,Z141⟩,⟨Z1128,Z5052,Z1128,Z1128⟩,⟨(R u102 (R u72 Z2090 72) 102),Z5668,(R u102 (R u72 Z2090 72) 102),(R u102 (R u72 Z2090 72) 102)⟩,⟨Z2787,(R (R (R Z6970 u64 64) u70 70) u128 128),Z2787,Z2787⟩⟩,⟨⟨Z429,(R Z4150 u78 78),(R (R (R (R Z7740 u30 30) u64 64) u92 92) u128 128),Z429⟩,⟨(R Z1408 u92 92),(R Z5179 u78 78),(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨(R u43 Z2252 43),Z5870,(R u43 Z2252 43),(R u43 Z2252 43)⟩,⟨Z2963,Z7216,Z2963,Z2963⟩⟩,⟨⟨(R u45 Z633 45),(R (R Z4414 u23 23) u87 87),(R u45 Z633 45),(R u45 Z633 45)⟩,⟨Z1617,Z5305,Z1617,Z1617⟩,⟨(R Z2484 u128 128),(R Z6556 u92 92),(R Z2484 u128 128),(R Z2484 u128 128)⟩,⟨Z3158,(R Z7325 u16 16),Z3158,Z3158⟩⟩,⟨⟨Z986,(R Z4920 u78 78),Z986,Z986⟩,⟨Z1876,Z5453,Z1876,Z1876⟩,⟨Z2648,(R (R Z6828 u64 64) u128 128),Z2648,Z2648⟩,⟨Z3456,Z7442,Z3456,Z3456⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3524,Z7484,(R u65 Z23 65)⟩,⟨Z1007,Z4954,Z1007,Z1007⟩,⟨(R u102 Z1983 102),(R (R Z5526 u23 23) u87 87),(R u102 Z1983 102),(R u102 Z1983 102)⟩,⟨Z2676,(R (R Z6877 u64 64) u128 128),Z2676,Z2676⟩⟩,⟨⟨Z191,Z3823,(R Z7648 u92 92),Z191⟩,⟨(R (R Z1225 u8 8) u23 23),(R Z5079 u78 78),(R (R Z1225 u8 8) u23 23),(R (R Z1225 u8 8) u23 23)⟩,⟨Z2197,Z5768,Z2197,Z2197⟩,⟨Z2843,(R (R (R (R Z7008 u30 30) u64 64) u70 70) u128 128),Z2843,Z2843⟩⟩,⟨⟨(R (R Z511 u78 78) u90 90),Z4216,(R (R (R Z7786 u30 30) u64 64) u128 128),(R (R Z511 u78 78) u90 90)⟩,⟨(R u26 Z1429 26),Z5205,(R u26 Z1429 26),(R u26 Z1429 26)⟩,⟨(R u109 Z2313 109),Z6218,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R u43 Z3011 43),Z7246,(R u43 Z3011 43),(R u43 Z3011 43)⟩⟩,⟨⟨Z773,Z4562,Z773,Z773⟩,⟨(R u49 (R u1 Z1697 1) 49),Z5354,(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,⟨(R u113 Z2518 113),(R (R Z6715 u16 16) u70 70),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨(R Z3232 u64 64),(R (R Z7357 u16 16) u92 92),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3620,Z7558,(R u1 Z40 1)⟩,⟨(R Z1039 u92 92),(R (R Z4978 u23 23) u87 87),(R Z1039 u92 92),(R Z1039 u92 92)⟩,⟨Z2022,(R (R Z5556 u23 23) u87 87),Z2022,Z2022⟩,⟨(R u113 Z2719 113),(R (R Z6919 u16 16) u70 70),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R (R Z273 u8 8) u38 38),Z3868,(R (R Z7677 u64 64) u128 128),(R (R Z273 u8 8) u38 38)⟩,⟨(R u93 Z1293 93),(R (R (R Z5109 u23 23) u78 78) u87 87),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u43 Z2222 43),Z5784,(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨Z2870,(R Z7141 u30 30),Z2870,Z2870⟩⟩,⟨⟨(R u107 Z557 107),Z4293,Z7837,(R u107 Z557 107)⟩,⟨(R u93 Z1505 93),(R (R Z5234 u23 23) u87 87),(R u93 Z1505 93),(R u93 Z1505 93)⟩,⟨(R u45 Z2330 45),(R Z6316 u30 30),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R Z3073 u64 64),Z7283,(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4676,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u102 Z1776 102),Z5388,(R u102 Z1776 102),(R u102 Z1776 102)⟩,⟨(R u113 Z2551 113),(R Z6765 u16 16),(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3328,(R (R (R Z7394 u16 16) u64 64) u128 128),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3713,Z7586,(R u1 Z100 1)⟩,⟨Z1099,Z5026,Z1099,Z1099⟩,⟨(R (R Z2072 u8 8) u38 38),(R (R Z5579 u23 23) u87 87),(R (R Z2072 u8 8) u38 38),(R (R Z2072 u8 8) u38 38)⟩,⟨(R u102 Z2770 102),(R (R (R Z6945 u64 64) u70 70) u128 128),(R u102 Z2770 102),(R u102 Z2770 102)⟩⟩,⟨⟨(R u72 Z388 72),Z4076,Z7721,(R u72 Z388 72)⟩,⟨Z1360,(R Z5154 u78 78),Z1360,Z1360⟩,⟨(R u107 Z2240 107),Z5858,(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R u113 Z2928 113),(R (R (R Z7187 u16 16) u64 64) u128 128),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z606,(R (R Z4397 u23 23) u87 87),Z606,Z606⟩,⟨Z1579,Z5280,Z1579,Z1579⟩,⟨(R u109 (R u107 Z2409 107) 109),(R Z6458 u30 30),(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,⟨(R u45 Z3113 45),(R Z7305 u16 16),(R u45 Z3113 45),(R u45 Z3113 45)⟩⟩,⟨⟨(R Z934 u90 90),Z4732,(R Z934 u90 90),(R Z934 u90 90)⟩,⟨Z1849,(R (R Z5424 u23 23) u87 87),Z1849,Z1849⟩,⟨(R u113 Z2604 113),Z6794,(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3388,(R (R Z7422 u64 64) u128 128),Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R Z163 u8 8),Z3765,(R (R Z7626 u64 64) u128 128),(R Z163 u8 8)⟩,⟨Z1136,Z5056,Z1136,Z1136⟩,⟨(R u72 Z2094 72),Z5677,(R u72 Z2094 72),(R u72 Z2094 72)⟩,⟨Z2804,(R Z6975 u70 70),Z2804,Z2804⟩⟩,⟨⟨(R u65 Z446 65),(R Z4166 u78 78),(R Z7754 u92 92),(R u65 Z446 65)⟩,⟨Z1412,(R Z5183 u78 78),Z1412,Z1412⟩,⟨(R u107 Z2272 107),Z5984,(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨Z2973,Z7222,Z2973,Z2973⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4474,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R (R Z1646 u16 16) u30 30),Z5309,(R (R Z1646 u16 16) u30 30),(R (R Z1646 u16 16) u30 30)⟩,⟨(R u49 Z2491 49),(R Z6592 u30 30),(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨(R (R Z3181 u30 30) u64 64),(R (R (R Z7331 u16 16) u64 64) u128 128),(R (R Z3181 u30 30) u64 64),(R (R Z3181 u30 30) u64 64)⟩⟩,⟨⟨Z991,Z4925,Z991,Z991⟩,⟨Z1884,Z5480,Z1884,Z1884⟩,⟨Z2652,Z6836,Z2652,Z2652⟩,⟨Z3463,(R Z7447 u92 92),Z3463,Z3463⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3547,(R Z7492 u30 30),(R u65 Z27 65)⟩,⟨Z1018,Z4961,Z1018,Z1018⟩,⟨(R u102 (R Z1992 u70 70) 102),(R (R Z5530 u23 23) u87 87),(R u102 (R Z1992 u70 70) 102),(R u102 (R Z1992 u70 70) 102)⟩,⟨Z2680,(R (R Z6901 u16 16) u70 70),Z2680,Z2680⟩⟩,⟨⟨(R u1 Z206 1),Z3830,(R Z7653 u30 30),(R u1 Z206 1)⟩,⟨(R u72 Z1239 72),(R Z5084 u78 78),(R u72 Z1239 72),(R u72 Z1239 72)⟩,⟨Z2202,Z5772,Z2202,Z2202⟩,⟨Z2850,(R (R (R Z7030 u64 64) u70 70) u128 128),Z2850,Z2850⟩⟩,⟨⟨(R u43 Z521 43),Z4234,(R (R (R Z7796 u30 30) u64 64) u128 128),(R u43 Z521 43)⟩,⟨Z1433,Z5217,Z1433,Z1433⟩,⟨(R u109 Z2317 109),(R Z6236 u16 16),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R u107 Z3028 107),(R Z7253 u92 92),(R u107 Z3028 107),(R u107 Z3028 107)⟩⟩,⟨⟨(R u72 Z808 72),Z4574,(R u72 Z808 72),(R u72 Z808 72)⟩,⟨Z1731,Z5360,Z1731,Z1731⟩,⟨(R u49 Z2523 49),(R (R Z6721 u70 70) u92 92),(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3237,(R (R Z7365 u16 16) u30 30),Z3237,Z3237⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3641,Z7567,(R u1 Z44 1)⟩,⟨(R (R Z1063 u23 23) u29 29),Z4999,(R (R Z1063 u23 23) u29 29),(R (R Z1063 u23 23) u29 29)⟩,⟨Z2041,(R (R Z5567 u23 23) u87 87),Z2041,Z2041⟩,⟨Z2734,(R (R Z6925 u16 16) u70 70),Z2734,Z2734⟩⟩,⟨⟨(R (R Z323 u8 8) u23 23),Z3876,Z7682,(R (R Z323 u8 8) u23 23)⟩,⟨(R u26 Z1310 26),(R (R (R Z5113 u23 23) u78 78) u87 87),(R u26 Z1310 26),(R u26 Z1310 26)⟩,⟨(R u107 Z2226 107),Z5788,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z2878,(R Z7173 u16 16),Z2878,Z2878⟩⟩,⟨⟨Z579,Z4306,Z7843,Z579⟩,⟨(R u93 Z1514 93),Z5253,(R u93 Z1514 93),(R u93 Z1514 93)⟩,⟨(R u45 Z2336 45),(R (R Z6348 u64 64) u128 128),(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨(R Z3077 u64 64),Z7288,(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4692,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u107 Z1815 107),Z5401,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u113 Z2555 113),(R (R Z6770 u16 16) u30 30),(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3352,(R Z7401 u92 92),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3719,(R (R (R Z7596 u64 64) u92 92) u128 128),(R u65 Z117 65)⟩,⟨Z1107,Z5042,Z1107,Z1107⟩,⟨(R u102 (R u72 Z2079 72) 102),(R (R Z5583 u23 23) u87 87),(R u102 (R u72 Z2079 72) 102),(R u102 (R u72 Z2079 72) 102)⟩,⟨(R u102 Z2774 102),(R (R (R Z6958 u64 64) u70 70) u128 128),(R u102 Z2774 102),(R u102 Z2774 102)⟩⟩,⟨⟨(R u72 Z398 72),Z4108,Z7728,(R u72 Z398 72)⟩,⟨Z1383,(R Z5159 u78 78),Z1383,Z1383⟩,⟨(R u43 Z2244 43),Z5862,(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨Z2946,(R Z7192 u92 92),Z2946,Z2946⟩⟩,⟨⟨(R Z615 u92 92),(R (R Z4404 u23 23) u87 87),(R Z615 u92 92),(R Z615 u92 92)⟩,⟨(R u93 Z1601 93),Z5284,(R u93 Z1601 93),(R u93 Z1601 93)⟩,⟨Z2435,(R (R Z6492 u64 64) u128 128),Z2435,Z2435⟩,⟨(R u109 Z3137 109),(R (R Z7310 u16 16) u92 92),(R u109 Z3137 109),(R u109 Z3137 109)⟩⟩,⟨⟨(R Z959 u23 23),(R (R (R Z4907 u23 23) u78 78) u87 87),(R Z959 u23 23),(R Z959 u23 23)⟩,⟨Z1856,(R (R Z5428 u23 23) u87 87),Z1856,Z1856⟩,⟨(R u113 Z2614 113),(R (R Z6805 u64 64) u128 128),(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3433,Z7426,Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R Z167 u8 8),Z3793,(R (R Z7632 u64 64) u128 128),(R Z167 u8 8)⟩,⟨(R Z1144 u70 70),(R Z5063 u78 78),(R Z1144 u70 70),(R Z1144 u70 70)⟩,⟨(R u109 (R u107 Z2129 107) 109),Z5697,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨Z2819,(R (R (R Z6981 u64 64) u70 70) u128 128),Z2819,Z2819⟩⟩,⟨⟨(R u26 Z465 26),(R Z4176 u78 78),(R Z7760 u92 92),(R u26 Z465 26)⟩,⟨(R u26 Z1417 26),(R Z5187 u78 78),(R u26 Z1417 26),(R u26 Z1417 26)⟩,⟨(R u107 Z2276 107),(R (R Z6026 u64 64) u128 128),(R u107 Z2276 107),(R u107 Z2276 107)⟩,⟨Z2984,Z7227,Z2984,Z2984⟩⟩,⟨⟨(R (R Z695 u16 16) u30 30),Z4492,(R (R Z695 u16 16) u30 30),(R (R Z695 u16 16) u30 30)⟩,⟨(R (R (R Z1651 u16 16) u30 30) u64 64),(R (R Z5313 u23 23) u87 87),(R (R (R Z1651 u16 16) u30 30) u64 64),(R (R (R Z1651 u16 16) u30 30) u64 64)⟩,⟨(R u113 Z2506 113),(R (R (R Z6600 u30 30) u64 64) u128 128),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3193,(R Z7339 u16 16),Z3193,Z3193⟩⟩,⟨⟨Z995,Z4933,Z995,Z995⟩,⟨Z1888,Z5498,Z1888,Z1888⟩,⟨Z2661,(R Z6844 u92 92),Z2661,Z2661⟩,⟨Z3489,(R (R (R Z7452 u64 64) u92 92) u128 128),Z3489,Z3489⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3500,(R Z7459 u30 30),(R u1 Z4 1)⟩,⟨Z1000,Z4940,Z1000,Z1000⟩,⟨(R u109 (R u102 Z1924 102) 109),Z5505,(R u109 (R u102 Z1924 102) 109),(R u109 (R u102 Z1924 102) 109)⟩,⟨Z2669,(R Z6851 u30 30),Z2669,Z2669⟩⟩,⟨⟨(R u72 Z178 72),Z3810,Z7639,(R u72 Z178 72)⟩,⟨Z1212,(R Z5069 u78 78),Z1212,Z1212⟩,⟨Z2175,Z5707,Z2175,Z2175⟩,⟨(R Z2835 u87 87),(R (R Z6997 u70 70) u92 92),(R Z2835 u87 87),(R Z2835 u87 87)⟩⟩,⟨⟨(R u26 Z478 26),Z4192,(R (R (R Z7767 u64 64) u92 92) u128 128),(R u26 Z478 26)⟩,⟨Z1422,(R (R Z5194 u23 23) u87 87),Z1422,Z1422⟩,⟨(R u45 Z2300 45),(R (R Z6068 u30 30) u70 70),(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R Z2995 u90 90),Z7234,(R Z2995 u90 90),(R Z2995 u90 90)⟩⟩,⟨⟨(R Z747 u16 16),Z4508,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R Z1672 u92 92),(R (R Z5334 u23 23) u87 87),(R Z1672 u92 92),(R Z1672 u92 92)⟩,⟨(R u113 Z2511 113),(R (R Z6672 u64 64) u128 128),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨(R Z3205 u128 128),(R (R Z7344 u16 16) u30 30),(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3575,(R Z7526 u92 92),(R u65 Z32 65)⟩,⟨Z1027,(R (R Z4970 u23 23) u87 87),Z1027,Z1027⟩,⟨Z1999,(R (R Z5546 u23 23) u87 87),Z1999,Z1999⟩,⟨(R u49 Z2694 49),(R (R Z6908 u30 30) u70 70),(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨(R u65 Z239 65),Z3859,Z7663,(R u65 Z239 65)⟩,⟨(R u72 Z1244 72),(R Z5098 u78 78),(R u72 Z1244 72),(R u72 Z1244 72)⟩,⟨(R u43 Z2210 43),Z5777,(R u43 Z2210 43),(R u43 Z2210 43)⟩,⟨(R Z2861 u64 64),(R Z7086 u30 30),(R Z2861 u64 64),(R Z2861 u64 64)⟩⟩,⟨⟨(R u107 Z542 107),Z4250,(R (R Z7826 u64 64) u128 128),(R u107 Z542 107)⟩,⟨(R u93 Z1497 93),(R (R Z5226 u23 23) u87 87),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 Z2323 109),(R (R (R Z6290 u16 16) u64 64) u128 128),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R u107 Z3041 107),(R Z7263 u30 30),(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨Z813,Z4600,Z813,Z813⟩,⟨(R u102 Z1768 102),Z5377,(R u102 Z1768 102),(R u102 Z1768 102)⟩,⟨(R u49 Z2528 49),Z6751,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨(R Z3261 u128 128),(R Z7379 u16 16),(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3680,Z7574,(R u65 Z69 65)⟩,⟨(R u93 Z1076 93),Z5017,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z2048,(R (R Z5572 u23 23) u87 87),Z2048,Z2048⟩,⟨(R Z2759 u38 38),(R Z6934 u70 70),(R Z2759 u38 38),(R Z2759 u38 38)⟩⟩,⟨⟨(R u72 Z333 72),Z3882,(R Z7691 u92 92),(R u72 Z333 72)⟩,⟨(R u26 Z1321 26),(R Z5136 u78 78),(R u26 Z1321 26),(R u26 Z1321 26)⟩,⟨(R u107 Z2232 107),Z5813,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R Z2888 u128 128),(R (R Z7178 u16 16) u92 92),(R Z2888 u128 128),(R Z2888 u128 128)⟩⟩,⟨⟨Z589,(R (R Z4376 u23 23) u87 87),(R (R Z7851 u64 64) u128 128),Z589⟩,⟨(R u93 Z1547 93),Z5271,(R u93 Z1547 93),(R u93 Z1547 93)⟩,⟨(R u109 (R u102 Z2360 102) 109),(R Z6416 u30 30),(R u109 (R u102 Z2360 102) 109),(R u109 (R u102 Z2360 102) 109)⟩,⟨(R (R Z3100 u92 92) u128 128),(R Z7294 u16 16),(R (R Z3100 u92 92) u128 128),(R (R Z3100 u92 92) u128 128)⟩⟩,⟨⟨Z921,Z4704,Z921,Z921⟩,⟨(R u107 Z1830 107),Z5411,(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨(R u49 Z2579 49),Z6781,(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3373,Z7411,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3758,(R (R (R Z7604 u30 30) u64 64) u128 128),(R u65 Z128 65)⟩,⟨Z1123,Z5048,Z1123,Z1123⟩,⟨(R u102 Z2087 102),Z5665,(R u102 Z2087 102),(R u102 Z2087 102)⟩,⟨(R u102 Z2779 102),(R Z6964 u70 70),(R u102 Z2779 102),(R u102 Z2779 102)⟩⟩,⟨⟨(R u72 (R Z403 u70 70) 72),(R (R (R Z4136 u23 23) u78 78) u87 87),(R (R Z7736 u30 30) u92 92),(R u72 (R Z403 u70 70) 72)⟩,⟨Z1403,(R Z5172 u78 78),Z1403,Z1403⟩,⟨(R u43 Z2249 43),Z5867,(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨Z2958,(R (R Z7201 u64 64) u128 128),Z2958,Z2958⟩⟩,⟨⟨(R u45 Z625 45),(R (R Z4410 u23 23) u87 87),(R u45 Z625 45),(R u45 Z625 45)⟩,⟨(R u93 Z1610 93),Z5301,(R u93 Z1610 93),(R u93 Z1610 93)⟩,⟨(R (R Z2460 u16 16) u64 64),(R (R Z6536 u30 30) u92 92),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,⟨(R u109 (R u93 Z3147 93) 109),(R Z7320 u16 16),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨(R Z983 u87 87),(R Z4916 u78 78),(R Z983 u87 87),(R Z983 u87 87)⟩,⟨Z1866,Z5449,Z1866,Z1866⟩,⟨Z2645,(R Z6819 u92 92),Z2645,Z2645⟩,⟨Z3452,(R Z7434 u92 92),Z3452,Z3452⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3517,(R (R Z7478 u64 64) u128 128),(R u65 Z20 65)⟩,⟨Z1004,Z4949,Z1004,Z1004⟩,⟨(R u102 Z1972 102),(R (R Z5522 u23 23) u87 87),(R u102 Z1972 102),(R u102 Z1972 102)⟩,⟨Z2673,(R (R Z6868 u64 64) u128 128),Z2673,Z2673⟩⟩,⟨⟨(R u72 Z185 72),Z3817,(R (R Z7643 u30 30) u92 92),(R u72 Z185 72)⟩,⟨(R (R Z1222 u8 8) u23 23),(R (R (R Z5074 u23 23) u78 78) u87 87),(R (R Z1222 u8 8) u23 23),(R (R Z1222 u8 8) u23 23)⟩,⟨Z2179,Z5757,Z2179,Z2179⟩,⟨(R Z2839 u87 87),(R (R Z7004 u30 30) u70 70),(R Z2839 u87 87),(R Z2839 u87 87)⟩⟩,⟨⟨(R Z507 u78 78),Z4206,(R Z7777 u30 30),(R Z507 u78 78)⟩,⟨(R u26 Z1426 26),Z5202,(R u26 Z1426 26),(R u26 Z1426 26)⟩,⟨(R u45 Z2310 45),(R (R Z6168 u64 64) u128 128),(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨Z2999,(R Z7238 u92 92),Z2999,Z2999⟩⟩,⟨⟨Z758,Z4512,Z758,Z758⟩,⟨(R (R Z1676 u92 92) u128 128),(R (R Z5338 u23 23) u87 87),(R (R Z1676 u92 92) u128 128),(R (R Z1676 u92 92) u128 128)⟩,⟨(R u113 Z2515 113),(R (R Z6710 u64 64) u128 128),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3209,(R (R (R Z7352 u16 16) u64 64) u128 128),Z3209,Z3209⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3616,(R Z7534 u30 30),(R u1 Z37 1)⟩,⟨(R Z1036 u92 92),(R (R Z4975 u23 23) u87 87),(R Z1036 u92 92),(R Z1036 u92 92)⟩,⟨Z2018,(R (R Z5550 u23 23) u87 87),Z2018,Z2018⟩,⟨(R u113 Z2713 113),(R (R (R Z6916 u64 64) u70 70) u128 128),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R (R Z270 u8 8) u38 38),Z3863,Z7673,(R (R Z270 u8 8) u38 38)⟩,⟨(R Z1249 u87 87),(R (R (R Z5105 u23 23) u78 78) u87 87),(R Z1249 u87 87),(R Z1249 u87 87)⟩,⟨(R u43 Z2214 43),Z5781,(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨(R Z2866 u64 64),Z7124,(R Z2866 u64 64),(R Z2866 u64 64)⟩⟩,⟨⟨(R u107 Z551 107),Z4266,Z7833,(R u107 Z551 107)⟩,⟨(R u93 Z1501 93),(R (R Z5231 u23 23) u87 87),(R u93 Z1501 93),(R u93 Z1501 93)⟩,⟨(R u109 Z2327 109),Z6304,(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨Z3047,Z7278,Z3047,Z3047⟩⟩,⟨⟨(R u72 Z823 72),Z4673,(R u72 Z823 72),(R u72 Z823 72)⟩,⟨Z1772,Z5381,Z1772,Z1772⟩,⟨(R u49 Z2532 49),Z6760,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3321,(R Z7389 u16 16),Z3321,Z3321⟩⟩⟩,⟨⟨⟨Z88,Z3707,Z7581,Z88⟩,⟨Z1095,Z5022,Z1095,Z1095⟩,⟨Z2057,(R (R Z5576 u23 23) u87 87),Z2057,Z2057⟩,⟨Z2764,(R Z6939 u70 70),Z2764,Z2764⟩⟩,⟨⟨(R u72 Z385 72),(R Z4052 u78 78),(R (R (R Z7704 u30 30) u64 64) u128 128),(R u72 Z385 72)⟩,⟨(R (R u26 Z1328 26) u30 30),(R Z5151 u78 78),(R (R u26 Z1328 26) u30 30),(R (R u26 Z1328 26) u30 30)⟩,⟨(R u107 Z2237 107),Z5855,(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨(R Z2892 u128 128),(R Z7184 u16 16),(R Z2892 u128 128),(R Z2892 u128 128)⟩⟩,⟨⟨Z593,(R (R Z4384 u23 23) u87 87),Z593,Z593⟩,⟨(R (R Z1571 u78 78) u90 90),Z5275,(R (R Z1571 u78 78) u90 90),(R (R Z1571 u78 78) u90 90)⟩,⟨(R u45 (R u43 Z2393 43) 45),Z6452,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨(R (R Z3104 u92 92) u128 128),(R Z7301 u16 16),(R (R Z3104 u92 92) u128 128),(R (R Z3104 u92 92) u128 128)⟩⟩,⟨⟨(R Z931 u90 90),Z4720,(R Z931 u90 90),(R Z931 u90 90)⟩,⟨Z1840,(R (R Z5419 u23 23) u87 87),Z1840,Z1840⟩,⟨(R u49 Z2591 49),Z6788,(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3382,Z7415,Z3382,Z3382⟩⟩⟩,⟨⟨⟨Z149,Z3762,(R (R Z7617 u64 64) u128 128),Z149⟩,⟨Z1130,Z5053,Z1130,Z1130⟩,⟨(R u102 (R u72 Z2091 72) 102),Z5669,(R u102 (R u72 Z2091 72) 102),(R u102 (R u72 Z2091 72) 102)⟩,⟨Z2789,(R Z6971 u70 70),Z2789,Z2789⟩⟩,⟨⟨(R u65 Z434 65),(R Z4152 u78 78),(R (R (R Z7747 u64 64) u92 92) u128 128),(R u65 Z434 65)⟩,⟨(R Z1409 u92 92),(R Z5180 u78 78),(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨(R u107 Z2269 107),Z5872,(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨(R u26 Z2964 26),(R Z7217 u92 92),(R u26 Z2964 26),(R u26 Z2964 26)⟩⟩,⟨⟨(R u109 Z657 109),(R (R Z4416 u23 23) u87 87),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨(R Z1623 u87 87),Z5306,(R Z1623 u87 87),(R Z1623 u87 87)⟩,⟨(R Z2485 u128 128),(R (R (R Z6568 u64 64) u92 92) u128 128),(R Z2485 u128 128),(R Z2485 u128 128)⟩,⟨Z3163,(R Z7327 u16 16),Z3163,Z3163⟩⟩,⟨⟨(R Z988 u87 87),Z4921,(R Z988 u87 87),(R Z988 u87 87)⟩,⟨Z1877,Z5476,Z1877,Z1877⟩,⟨Z2649,Z6832,Z2649,Z2649⟩,⟨Z3458,(R (R Z7443 u64 64) u128 128),Z3458,Z3458⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3525,(R (R Z7485 u64 64) u128 128),(R u65 Z24 65)⟩,⟨Z1008,Z4957,Z1008,Z1008⟩,⟨(R u102 Z1986 102),(R (R Z5527 u23 23) u87 87),(R u102 Z1986 102),(R u102 Z1986 102)⟩,⟨Z2677,(R (R Z6882 u64 64) u128 128),Z2677,Z2677⟩⟩,⟨⟨Z194,Z3825,(R Z7649 u92 92),Z194⟩,⟨(R (R Z1226 u8 8) u23 23),(R Z5081 u78 78),(R (R Z1226 u8 8) u23 23),(R (R Z1226 u8 8) u23 23)⟩,⟨Z2199,Z5769,Z2199,Z2199⟩,⟨Z2844,(R (R (R Z7015 u64 64) u70 70) u128 128),Z2844,Z2844⟩⟩,⟨⟨Z512,Z4220,(R (R (R Z7790 u30 30) u64 64) u128 128),Z512⟩,⟨Z1430,Z5206,Z1430,Z1430⟩,⟨(R u109 Z2314 109),Z6220,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R u43 Z3016 43),(R (R Z7247 u64 64) u128 128),(R u43 Z3016 43),(R u43 Z3016 43)⟩⟩,⟨⟨Z774,Z4568,Z774,Z774⟩,⟨(R u113 (R u65 Z1714 65) 113),Z5356,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u113 Z2519 113),(R Z6717 u70 70),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨(R Z3234 u64 64),(R (R Z7358 u16 16) u92 92),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3632,(R (R Z7560 u64 64) u128 128),(R u1 Z41 1)⟩,⟨(R Z1040 u92 92),Z4992,(R Z1040 u92 92),(R Z1040 u92 92)⟩,⟨Z2025,(R (R Z5557 u23 23) u87 87),Z2025,Z2025⟩,⟨(R u113 Z2720 113),(R (R Z6920 u16 16) u70 70),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z300,Z3873,Z7678,Z300⟩,⟨(R u93 Z1299 93),(R (R (R Z5110 u23 23) u78 78) u87 87),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u43 Z2223 43),Z5785,(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨Z2872,(R (R (R Z7144 u30 30) u64 64) u128 128),Z2872,Z2872⟩⟩,⟨⟨(R u107 Z558 107),Z4295,(R (R Z7839 u64 64) u128 128),(R u107 Z558 107)⟩,⟨(R u93 Z1506 93),Z5248,(R u93 Z1506 93),(R u93 Z1506 93)⟩,⟨(R u45 Z2332 45),Z6332,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R Z3074 u64 64),Z7284,(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4684,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1781,Z5389,Z1781,Z1781⟩,⟨(R u113 Z2552 113),(R Z6766 u16 16),(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3337,(R (R (R Z7396 u16 16) u64 64) u128 128),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3715,(R (R Z7587 u64 64) u128 128),(R u1 Z104 1)⟩,⟨Z1101,Z5028,Z1101,Z1101⟩,⟨(R u102 Z2076 102),(R (R Z5580 u23 23) u87 87),(R u102 Z2076 102),(R u102 Z2076 102)⟩,⟨Z2771,(R Z6947 u70 70),Z2771,Z2771⟩⟩,⟨⟨(R u72 Z389 72),Z4084,Z7723,(R u72 Z389 72)⟩,⟨Z1362,(R Z5155 u78 78),Z1362,Z1362⟩,⟨(R u107 Z2241 107),Z5859,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R u113 Z2934 113),Z7189,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R Z612 u92 92),(R (R Z4399 u23 23) u87 87),(R Z612 u92 92),(R Z612 u92 92)⟩,⟨Z1582,Z5281,Z1582,Z1582⟩,⟨(R u109 (R u107 Z2419 107) 109),(R Z6460 u30 30),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,⟨(R u45 Z3117 45),(R (R (R Z7306 u16 16) u64 64) u128 128),(R u45 Z3117 45),(R u45 Z3117 45)⟩⟩,⟨⟨Z936,(R Z4904 u78 78),Z936,Z936⟩,⟨Z1850,(R (R Z5425 u23 23) u87 87),Z1850,Z1850⟩,⟨(R u113 Z2605 113),(R Z6796 u92 92),(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3390,Z7423,Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R Z164 u8 8),Z3767,Z7628,(R Z164 u8 8)⟩,⟨Z1139,(R Z5057 u78 78),Z1139,Z1139⟩,⟨(R u72 Z2095 72),Z5679,(R u72 Z2095 72),(R u72 Z2095 72)⟩,⟨(R Z2810 u23 23),(R Z6977 u70 70),(R Z2810 u23 23),(R Z2810 u23 23)⟩⟩,⟨⟨Z455,(R Z4167 u78 78),(R Z7757 u92 92),Z455⟩,⟨(R u26 Z1414 26),(R Z5184 u78 78),(R u26 Z1414 26),(R u26 Z1414 26)⟩,⟨(R u107 Z2273 107),Z5988,(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨Z2975,Z7223,Z2975,Z2975⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4476,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R (R (R Z1648 u16 16) u30 30) u64 64),Z5310,(R (R (R Z1648 u16 16) u30 30) u64 64),(R (R (R Z1648 u16 16) u30 30) u64 64)⟩,⟨(R u49 Z2495 49),(R (R (R Z6597 u30 30) u64 64) u128 128),(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨(R (R Z3182 u30 30) u64 64),(R (R Z7333 u16 16) u92 92),(R (R Z3182 u30 30) u64 64),(R (R Z3182 u30 30) u64 64)⟩⟩,⟨⟨Z992,Z4927,Z992,Z992⟩,⟨Z1885,Z5494,Z1885,Z1885⟩,⟨Z2653,Z6837,Z2653,Z2653⟩,⟨Z3465,(R Z7448 u92 92),Z3465,Z3465⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3550,(R (R Z7500 u64 64) u128 128),(R u65 Z28 65)⟩,⟨Z1019,Z4963,Z1019,Z1019⟩,⟨(R u102 (R Z1993 u70 70) 102),(R (R Z5531 u23 23) u87 87),(R u102 (R Z1993 u70 70) 102),(R u102 (R Z1993 u70 70) 102)⟩,⟨(R u49 Z2682 49),(R Z6902 u70 70),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u65 Z231 65),Z3831,(R Z7654 u30 30),(R u65 Z231 65)⟩,⟨Z1240,(R Z5085 u78 78),Z1240,Z1240⟩,⟨Z2203,Z5773,Z2203,Z2203⟩,⟨Z2852,(R (R (R Z7033 u64 64) u70 70) u128 128),Z2852,Z2852⟩⟩,⟨⟨(R u43 Z522 43),Z4240,(R (R Z7802 u64 64) u128 128),(R u43 Z522 43)⟩,⟨(R u93 Z1493 93),Z5219,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2319 109),(R Z6252 u16 16),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R u107 Z3031 107),(R Z7254 u92 92),(R u107 Z3031 107),(R u107 Z3031 107)⟩⟩,⟨⟨Z809,Z4576,Z809,Z809⟩,⟨(R Z1753 u38 38),Z5361,(R Z1753 u38 38),(R Z1753 u38 38)⟩,⟨(R u49 Z2524 49),(R (R Z6722 u30 30) u70 70),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3252,(R (R Z7366 u16 16) u30 30),Z3252,Z3252⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3654,(R Z7568 u92 92),(R u1 Z45 1)⟩,⟨(R (R Z1064 u23 23) u29 29),Z5000,(R (R Z1064 u23 23) u29 29),(R (R Z1064 u23 23) u29 29)⟩,⟨Z2043,(R (R Z5568 u23 23) u87 87),Z2043,Z2043⟩,⟨Z2749,(R (R Z6927 u16 16) u70 70),Z2749,Z2749⟩⟩,⟨⟨(R (R Z325 u8 8) u23 23),Z3878,Z7683,(R (R Z325 u8 8) u23 23)⟩,⟨(R u26 Z1311 26),(R (R (R Z5114 u23 23) u78 78) u87 87),(R u26 Z1311 26),(R u26 Z1311 26)⟩,⟨(R u107 Z2227 107),Z5804,(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨Z2879,(R Z7174 u16 16),Z2879,Z2879⟩⟩,⟨⟨Z585,(R (R Z4314 u23 23) u87 87),(R (R Z7845 u64 64) u128 128),Z585⟩,⟨(R u93 Z1515 93),Z5255,(R u93 Z1515 93),(R u93 Z1515 93)⟩,⟨(R u45 Z2339 45),Z6356,(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨(R Z3078 u64 64),(R (R Z7289 u64 64) u128 128),(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4693,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u107 Z1818 107),Z5407,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u113 Z2556 113),(R Z6774 u16 16),(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3353,(R Z7402 u30 30),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3722,(R Z7598 u30 30),(R u65 Z118 65)⟩,⟨Z1108,Z5044,Z1108,Z1108⟩,⟨(R u72 Z2082 72),(R (R Z5584 u23 23) u87 87),(R u72 Z2082 72),(R u72 Z2082 72)⟩,⟨Z2775,(R Z6959 u70 70),Z2775,Z2775⟩⟩,⟨⟨(R u72 Z399 72),Z4116,(R (R Z7729 u64 64) u128 128),(R u72 Z399 72)⟩,⟨Z1384,(R Z5160 u78 78),Z1384,Z1384⟩,⟨(R u43 Z2245 43),Z5863,(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨Z2947,(R Z7193 u30 30),Z2947,Z2947⟩⟩,⟨⟨(R Z616 u92 92),(R (R Z4405 u23 23) u87 87),(R Z616 u92 92),(R Z616 u92 92)⟩,⟨(R u93 Z1602 93),Z5293,(R u93 Z1602 93),(R u93 Z1602 93)⟩,⟨(R Z2456 u64 64),Z6518,(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨(R u109 Z3139 109),(R (R Z7311 u16 16) u30 30),(R u109 Z3139 109),(R u109 Z3139 109)⟩⟩,⟨⟨Z960,(R Z4909 u78 78),Z960,Z960⟩,⟨Z1858,(R (R Z5429 u23 23) u87 87),Z1858,Z1858⟩,⟨(R u113 Z2616 113),Z6807,(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3434,Z7429,Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u72 Z172 72),Z3794,(R Z7633 u92 92),(R u72 Z172 72)⟩,⟨(R Z1145 u70 70),(R Z5064 u78 78),(R Z1145 u70 70),(R Z1145 u70 70)⟩,⟨(R u109 (R u107 Z2139 107) 109),Z5699,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨Z2821,(R Z6985 u70 70),Z2821,Z2821⟩⟩,⟨⟨(R u26 Z471 26),(R Z4180 u78 78),(R (R (R Z7762 u64 64) u92 92) u128 128),(R u26 Z471 26)⟩,⟨Z1418,(R Z5188 u78 78),Z1418,Z1418⟩,⟨(R u107 Z2277 107),(R (R Z6028 u64 64) u128 128),(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨Z2986,(R Z7228 u92 92),Z2986,Z2986⟩⟩,⟨⟨(R Z696 u30 30),Z4496,(R Z696 u30 30),(R Z696 u30 30)⟩,⟨Z1653,Z5324,Z1653,Z1653⟩,⟨(R u113 Z2507 113),(R (R Z6626 u64 64) u128 128),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3201,(R Z7340 u16 16),Z3201,Z3201⟩⟩,⟨⟨Z996,Z4934,Z996,Z996⟩,⟨Z1889,Z5500,Z1889,Z1889⟩,⟨Z2662,(R Z6846 u92 92),Z2662,Z2662⟩,⟨Z3491,(R Z7454 u30 30),Z3491,Z3491⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3501,(R (R (R Z7460 u30 30) u64 64) u128 128),(R u1 Z8 1)⟩,⟨Z1001,Z4942,Z1001,Z1001⟩,⟨(R u109 (R u102 Z1925 102) 109),Z5506,(R u109 (R u102 Z1925 102) 109),(R u109 (R u102 Z1925 102) 109)⟩,⟨Z2670,(R Z6853 u30 30),Z2670,Z2670⟩⟩,⟨⟨(R u72 Z179 72),Z3811,Z7640,(R u72 Z179 72)⟩,⟨Z1214,(R Z5070 u78 78),Z1214,Z1214⟩,⟨Z2176,Z5754,Z2176,Z2176⟩,⟨(R Z2836 u87 87),(R (R (R (R Z7000 u64 64) u70 70) u92 92) u128 128),(R Z2836 u87 87),(R Z2836 u87 87)⟩⟩,⟨⟨Z489,(R (R Z4198 u23 23) u87 87),(R (R (R Z7768 u64 64) u92 92) u128 128),Z489⟩,⟨Z1423,Z5196,Z1423,Z1423⟩,⟨(R u45 Z2301 45),(R Z6088 u70 70),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R Z2996 u90 90),Z7235,(R Z2996 u90 90),(R Z2996 u90 90)⟩⟩,⟨⟨(R Z748 u16 16),Z4509,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R (R Z1673 u92 92) u128 128),(R (R Z5335 u23 23) u87 87),(R (R Z1673 u92 92) u128 128),(R (R Z1673 u92 92) u128 128)⟩,⟨(R u113 Z2512 113),(R (R Z6700 u64 64) u128 128),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨(R Z3206 u128 128),(R Z7347 u16 16),(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3613,(R Z7527 u92 92),(R u65 Z34 65)⟩,⟨Z1028,(R (R Z4972 u23 23) u87 87),Z1028,Z1028⟩,⟨Z2006,(R (R Z5547 u23 23) u87 87),Z2006,Z2006⟩,⟨(R u49 Z2700 49),(R Z6910 u70 70),(R u49 Z2700 49),(R u49 Z2700 49)⟩⟩,⟨⟨(R Z244 u70 70),Z3860,(R (R Z7666 u64 64) u128 128),(R Z244 u70 70)⟩,⟨Z1245,(R Z5099 u78 78),Z1245,Z1245⟩,⟨(R u43 Z2211 43),Z5778,(R u43 Z2211 43),(R u43 Z2211 43)⟩,⟨(R Z2862 u64 64),(R Z7098 u30 30),(R Z2862 u64 64),(R Z2862 u64 64)⟩⟩,⟨⟨(R u107 Z545 107),Z4252,(R (R Z7829 u64 64) u128 128),(R u107 Z545 107)⟩,⟨(R u93 Z1498 93),(R (R Z5228 u23 23) u87 87),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u109 Z2324 109),(R (R (R Z6292 u16 16) u64 64) u128 128),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R u107 Z3042 107),(R (R (R Z7264 u30 30) u64 64) u128 128),(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨(R u72 Z820 72),Z4608,(R u72 Z820 72),(R u72 Z820 72)⟩,⟨(R u102 Z1769 102),Z5378,(R u102 Z1769 102),(R u102 Z1769 102)⟩,⟨(R u49 Z2529 49),Z6752,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨(R Z3262 u128 128),(R (R (R Z7382 u16 16) u64 64) u128 128),(R Z3262 u128 128),(R Z3262 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3684,Z7576,(R u65 Z70 65)⟩,⟨(R u93 Z1077 93),Z5018,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z2049,(R (R Z5573 u23 23) u87 87),Z2049,Z2049⟩,⟨(R Z2760 u38 38),(R Z6935 u70 70),(R Z2760 u38 38),(R Z2760 u38 38)⟩⟩,⟨⟨(R u72 Z335 72),Z3883,(R Z7693 u92 92),(R u72 Z335 72)⟩,⟨(R u26 Z1322 26),(R Z5137 u78 78),(R u26 Z1322 26),(R u26 Z1322 26)⟩,⟨(R u107 Z2233 107),Z5840,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z2889,(R (R Z7179 u16 16) u30 30),Z2889,Z2889⟩⟩,⟨⟨(R Z590 u16 16),(R (R Z4381 u23 23) u87 87),(R (R Z7852 u64 64) u128 128),(R Z590 u16 16)⟩,⟨(R u93 Z1549 93),Z5272,(R u93 Z1549 93),(R u93 Z1549 93)⟩,⟨(R u109 Z2361 109),Z6436,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨(R (R Z3101 u92 92) u128 128),(R Z7295 u16 16),(R (R Z3101 u92 92) u128 128),(R (R Z3101 u92 92) u128 128)⟩⟩,⟨⟨Z922,Z4706,Z922,Z922⟩,⟨Z1833,Z5413,Z1833,Z1833⟩,⟨(R u49 Z2586 49),(R Z6783 u92 92),(R u49 Z2586 49),(R u49 Z2586 49)⟩,⟨Z3375,Z7412,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3759,Z7608,(R u65 Z130 65)⟩,⟨Z1125,Z5049,Z1125,Z1125⟩,⟨(R u102 (R u72 Z2088 72) 102),Z5666,(R u102 (R u72 Z2088 72) 102),(R u102 (R u72 Z2088 72) 102)⟩,⟨(R u102 Z2780 102),(R Z6967 u70 70),(R u102 Z2780 102),(R u102 Z2780 102)⟩⟩,⟨⟨(R u72 (R Z405 u70 70) 72),(R Z4142 u78 78),(R (R Z7737 u30 30) u92 92),(R u72 (R Z405 u70 70) 72)⟩,⟨Z1404,(R Z5173 u78 78),Z1404,Z1404⟩,⟨(R u43 Z2250 43),Z5868,(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨(R u26 Z2959 26),Z7213,(R u26 Z2959 26),(R u26 Z2959 26)⟩⟩,⟨⟨(R u45 Z627 45),(R (R Z4412 u23 23) u87 87),(R u45 Z627 45),(R u45 Z627 45)⟩,⟨(R u93 Z1611 93),Z5302,(R u93 Z1611 93),(R u93 Z1611 93)⟩,⟨(R Z2482 u128 128),(R Z6549 u92 92),(R Z2482 u128 128),(R Z2482 u128 128)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R (R Z7322 u16 16) u92 92),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R Z984 u87 87),(R Z4918 u78 78),(R Z984 u87 87),(R Z984 u87 87)⟩,⟨Z1873,Z5451,Z1873,Z1873⟩,⟨Z2646,(R Z6820 u30 30),Z2646,Z2646⟩,⟨Z3454,Z7438,Z3454,Z3454⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3519,Z7480,(R u65 Z21 65)⟩,⟨Z1005,Z4950,Z1005,Z1005⟩,⟨(R u102 Z1975 102),(R (R Z5523 u23 23) u87 87),(R u102 Z1975 102),(R u102 Z1975 102)⟩,⟨Z2674,(R (R Z6873 u64 64) u128 128),Z2674,Z2674⟩⟩,⟨⟨(R u72 Z186 72),Z3818,(R Z7645 u92 92),(R u72 Z186 72)⟩,⟨(R Z1223 u23 23),(R Z5076 u78 78),(R Z1223 u23 23),(R Z1223 u23 23)⟩,⟨Z2180,Z5758,Z2180,Z2180⟩,⟨Z2840,(R (R Z7005 u30 30) u70 70),Z2840,Z2840⟩⟩,⟨⟨(R (R Z508 u78 78) u90 90),Z4207,(R (R (R Z7781 u30 30) u64 64) u128 128),(R (R Z508 u78 78) u90 90)⟩,⟨(R u26 Z1427 26),Z5203,(R u26 Z1427 26),(R u26 Z1427 26)⟩,⟨(R u45 Z2311 45),Z6208,(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨(R u43 Z3005 43),Z7242,(R u43 Z3005 43),(R u43 Z3005 43)⟩⟩,⟨⟨Z761,Z4554,Z761,Z761⟩,⟨(R (R Z1677 u92 92) u128 128),(R (R Z5339 u23 23) u87 87),(R (R Z1677 u92 92) u128 128),(R (R Z1677 u92 92) u128 128)⟩,⟨(R u113 Z2516 113),(R (R Z6712 u64 64) u128 128),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨(R Z3210 u128 128),(R (R (R Z7353 u16 16) u30 30) u92 92),(R Z3210 u128 128),(R Z3210 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3618,(R (R (R Z7538 u30 30) u64 64) u128 128),(R u1 Z38 1)⟩,⟨(R Z1037 u92 92),(R (R Z4976 u23 23) u87 87),(R Z1037 u92 92),(R Z1037 u92 92)⟩,⟨Z2020,(R (R Z5554 u23 23) u87 87),Z2020,Z2020⟩,⟨(R u113 Z2714 113),(R (R Z6917 u16 16) u70 70),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R (R Z271 u8 8) u38 38),Z3864,Z7674,(R (R Z271 u8 8) u38 38)⟩,⟨Z1254,(R (R (R Z5106 u23 23) u78 78) u87 87),Z1254,Z1254⟩,⟨(R u43 Z2217 43),Z5782,(R u43 Z2217 43),(R u43 Z2217 43)⟩,⟨Z2867,(R (R (R Z7136 u64 64) u92 92) u128 128),Z2867,Z2867⟩⟩,⟨⟨(R u107 Z554 107),Z4274,Z7834,(R u107 Z554 107)⟩,⟨(R u93 Z1503 93),(R (R Z5232 u23 23) u87 87),(R u93 Z1503 93),(R u93 Z1503 93)⟩,⟨(R u109 Z2328 109),(R Z6312 u92 92),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3052,Z7281,Z3052,Z3052⟩⟩,⟨⟨(R Z826 u78 78),Z4674,(R Z826 u78 78),(R Z826 u78 78)⟩,⟨(R u102 Z1774 102),Z5385,(R u102 Z1774 102),(R u102 Z1774 102)⟩,⟨(R u113 Z2549 113),Z6762,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3322,(R (R (R Z7391 u16 16) u64 64) u128 128),Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3708,Z7583,(R u1 Z89 1)⟩,⟨Z1096,Z5023,Z1096,Z1096⟩,⟨Z2066,(R (R Z5577 u23 23) u87 87),Z2066,Z2066⟩,⟨(R u102 Z2768 102),(R Z6942 u70 70),(R u102 Z2768 102),(R u102 Z2768 102)⟩⟩,⟨⟨(R u72 Z386 72),Z4056,(R (R Z7711 u64 64) u128 128),(R u72 Z386 72)⟩,⟨(R (R u26 Z1330 26) u30 30),(R Z5152 u78 78),(R (R u26 Z1330 26) u30 30),(R (R u26 Z1330 26) u30 30)⟩,⟨(R u107 Z2238 107),Z5856,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R u113 Z2921 113),(R Z7185 u16 16),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z602,(R (R Z4388 u23 23) u87 87),Z602,Z602⟩,⟨Z1572,Z5276,Z1572,Z1572⟩,⟨(R u45 (R u43 Z2394 43) 45),(R Z6454 u92 92),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,⟨Z3105,(R Z7302 u16 16),Z3105,Z3105⟩⟩,⟨⟨Z932,Z4724,Z932,Z932⟩,⟨Z1841,(R (R Z5421 u23 23) u87 87),Z1841,Z1841⟩,⟨(R u113 Z2602 113),Z6790,(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3384,Z7419,Z3384,Z3384⟩⟩⟩,⟨⟨⟨Z161,Z3763,(R (R Z7622 u64 64) u128 128),Z161⟩,⟨Z1132,Z5054,Z1132,Z1132⟩,⟨Z2092,Z5670,Z2092,Z2092⟩,⟨Z2795,(R (R Z6972 u70 70) u92 92),Z2795,Z2795⟩⟩,⟨⟨(R u65 Z437 65),(R Z4156 u78 78),(R Z7750 u92 92),(R u65 Z437 65)⟩,⟨(R Z1410 u92 92),(R Z5181 u78 78),(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨(R u107 Z2270 107),Z5964,(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨(R u26 Z2965 26),(R Z7218 u30 30),(R u26 Z2965 26),(R u26 Z2965 26)⟩⟩,⟨⟨(R u109 Z659 109),(R (R Z4418 u23 23) u87 87),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1625,Z5307,Z1625,Z1625⟩,⟨(R Z2486 u128 128),(R Z6580 u30 30),(R Z2486 u128 128),(R Z2486 u128 128)⟩,⟨(R Z3179 u64 64),(R Z7328 u16 16),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨Z989,Z4922,Z989,Z989⟩,⟨Z1879,Z5477,Z1879,Z1879⟩,⟨Z2650,Z6834,Z2650,Z2650⟩,⟨Z3460,(R (R Z7444 u30 30) u92 92),Z3460,Z3460⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3545,(R (R Z7487 u64 64) u128 128),(R u65 Z25 65)⟩,⟨Z1009,Z4959,Z1009,Z1009⟩,⟨(R u102 Z1990 102),(R (R Z5528 u23 23) u87 87),(R u102 Z1990 102),(R u102 Z1990 102)⟩,⟨Z2678,(R (R Z6883 u64 64) u128 128),Z2678,Z2678⟩⟩,⟨⟨(R u1 Z195 1),Z3826,(R Z7650 u92 92),(R u1 Z195 1)⟩,⟨(R Z1227 u8 8),(R Z5082 u78 78),(R Z1227 u8 8),(R Z1227 u8 8)⟩,⟨Z2200,Z5770,Z2200,Z2200⟩,⟨Z2846,(R (R (R Z7021 u64 64) u70 70) u128 128),Z2846,Z2846⟩⟩,⟨⟨(R u43 Z516 43),Z4230,(R (R (R Z7793 u30 30) u64 64) u128 128),(R u43 Z516 43)⟩,⟨Z1431,Z5207,Z1431,Z1431⟩,⟨(R u109 Z2315 109),(R (R Z6230 u64 64) u128 128),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R u43 Z3018 43),(R (R Z7248 u30 30) u92 92),(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩,⟨⟨Z775,Z4570,Z775,Z775⟩,⟨(R u113 (R u65 Z1720 65) 113),Z5357,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u113 Z2521 113),(R Z6719 u70 70),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨(R Z3235 u64 64),(R (R Z7360 u16 16) u92 92),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3633,(R (R Z7563 u64 64) u128 128),(R u1 Z42 1)⟩,⟨(R Z1041 u92 92),Z4995,(R Z1041 u92 92),(R Z1041 u92 92)⟩,⟨Z2032,(R (R Z5558 u23 23) u87 87),Z2032,Z2032⟩,⟨(R u113 Z2726 113),(R (R (R Z6922 u16 16) u70 70) u92 92),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z318,Z3874,Z7679,Z318⟩,⟨(R Z1304 u90 90),(R (R (R Z5111 u23 23) u78 78) u87 87),(R Z1304 u90 90),(R Z1304 u90 90)⟩,⟨(R u43 Z2224 43),Z5786,(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨Z2873,(R (R Z7151 u64 64) u128 128),Z2873,Z2873⟩⟩,⟨⟨Z559,Z4298,(R (R Z7841 u64 64) u128 128),Z559⟩,⟨(R u93 Z1507 93),Z5249,(R u93 Z1507 93),(R u93 Z1507 93)⟩,⟨(R u45 Z2333 45),Z6336,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨(R Z3075 u64 64),(R (R Z7286 u64 64) u128 128),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4688,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1784,Z5398,Z1784,Z1784⟩,⟨(R u113 Z2553 113),(R Z6767 u16 16),(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3339,(R (R (R Z7397 u16 16) u64 64) u128 128),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3716,(R Z7593 u92 92),(R u65 Z115 65)⟩,⟨Z1102,Z5038,Z1102,Z1102⟩,⟨(R u102 Z2077 102),(R (R Z5581 u23 23) u87 87),(R u102 Z2077 102),(R u102 Z2077 102)⟩,⟨(R u102 Z2772 102),(R (R Z6950 u30 30) u70 70),(R u102 Z2772 102),(R u102 Z2772 102)⟩⟩,⟨⟨(R u72 Z396 72),Z4088,Z7724,(R u72 Z396 72)⟩,⟨Z1365,(R Z5156 u78 78),Z1365,Z1365⟩,⟨Z2242,Z5860,Z2242,Z2242⟩,⟨(R u113 Z2937 113),Z7190,(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨Z613,(R (R Z4400 u23 23) u87 87),Z613,Z613⟩,⟨Z1591,Z5282,Z1591,Z1591⟩,⟨(R u109 (R u107 Z2420 107) 109),Z6476,(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,⟨(R u45 Z3119 45),(R Z7307 u16 16),(R u45 Z3119 45),(R u45 Z3119 45)⟩⟩,⟨⟨(R Z957 u23 23),(R Z4905 u78 78),(R Z957 u23 23),(R Z957 u23 23)⟩,⟨Z1852,(R (R Z5426 u23 23) u87 87),Z1852,Z1852⟩,⟨(R u113 Z2612 113),Z6801,(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3403,(R Z7424 u92 92),Z3403,Z3403⟩⟩⟩,⟨⟨⟨Z165,Z3771,(R (R Z7629 u64 64) u128 128),Z165⟩,⟨(R Z1142 u70 70),(R (R (R Z5059 u23 23) u78 78) u87 87),(R Z1142 u70 70),(R Z1142 u70 70)⟩,⟨(R u45 (R u43 Z2103 43) 45),Z5691,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨Z2815,(R Z6978 u70 70),Z2815,Z2815⟩⟩,⟨⟨Z459,(R Z4168 u78 78),(R (R (R Z7758 u64 64) u92 92) u128 128),Z459⟩,⟨(R u26 Z1415 26),(R Z5185 u78 78),(R u26 Z1415 26),(R u26 Z1415 26)⟩,⟨(R u107 Z2274 107),(R Z5992 u92 92),(R u107 Z2274 107),(R u107 Z2274 107)⟩,⟨Z2978,Z7225,Z2978,Z2978⟩⟩,⟨⟨(R (R Z692 u16 16) u30 30),Z4480,(R (R Z692 u16 16) u30 30),(R (R Z692 u16 16) u30 30)⟩,⟨(R (R (R Z1649 u16 16) u30 30) u64 64),Z5311,(R (R (R Z1649 u16 16) u30 30) u64 64),(R (R (R Z1649 u16 16) u30 30) u64 64)⟩,⟨(R u49 Z2497 49),(R (R (R Z6598 u30 30) u64 64) u128 128),(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨(R (R Z3184 u30 30) u64 64),(R (R Z7334 u16 16) u30 30),(R (R Z3184 u30 30) u64 64),(R (R Z3184 u30 30) u64 64)⟩⟩,⟨⟨Z993,Z4928,Z993,Z993⟩,⟨Z1886,Z5495,Z1886,Z1886⟩,⟨Z2654,(R (R Z6839 u30 30) u92 92),Z2654,Z2654⟩,⟨Z3467,(R Z7449 u92 92),Z3467,Z3467⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3564,(R Z7502 u92 92),(R u65 Z29 65)⟩,⟨Z1021,Z4965,Z1021,Z1021⟩,⟨(R u102 (R Z1994 u70 70) 102),(R (R Z5542 u23 23) u87 87),(R u102 (R Z1994 u70 70) 102),(R u102 (R Z1994 u70 70) 102)⟩,⟨(R u49 Z2686 49),(R Z6904 u70 70),(R u49 Z2686 49),(R u49 Z2686 49)⟩⟩,⟨⟨(R u65 Z232 65),Z3854,(R Z7655 u30 30),(R u65 Z232 65)⟩,⟨(R u72 Z1241 72),(R Z5086 u78 78),(R u72 Z1241 72),(R u72 Z1241 72)⟩,⟨Z2204,Z5774,Z2204,Z2204⟩,⟨Z2853,(R (R (R Z7035 u64 64) u70 70) u128 128),Z2853,Z2853⟩⟩,⟨⟨(R u43 Z525 43),Z4244,(R (R Z7807 u64 64) u128 128),(R u43 Z525 43)⟩,⟨(R u93 Z1494 93),Z5221,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 Z2320 109),(R (R Z6256 u16 16) u92 92),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R u107 Z3033 107),(R Z7255 u92 92),(R u107 Z3033 107),(R u107 Z3033 107)⟩⟩,⟨⟨Z810,Z4584,Z810,Z810⟩,⟨(R Z1754 u38 38),Z5362,(R Z1754 u38 38),(R Z1754 u38 38)⟩,⟨(R u49 Z2525 49),(R Z6724 u70 70),(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3255,(R (R Z7368 u16 16) u30 30),Z3255,Z3255⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3656,(R Z7569 u30 30),(R u65 Z63 65)⟩,⟨(R Z1065 u23 23),Z5001,(R Z1065 u23 23),(R Z1065 u23 23)⟩,⟨Z2044,(R (R Z5569 u23 23) u87 87),Z2044,Z2044⟩,⟨(R Z2755 u38 38),(R (R Z6928 u16 16) u70 70),(R Z2755 u38 38),(R Z2755 u38 38)⟩⟩,⟨⟨(R u72 Z328 72),Z3879,(R (R Z7684 u64 64) u128 128),(R u72 Z328 72)⟩,⟨(R u26 Z1315 26),(R Z5128 u78 78),(R u26 Z1315 26),(R u26 Z1315 26)⟩,⟨(R u107 Z2228 107),Z5809,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z2882,(R Z7175 u16 16),Z2882,Z2882⟩⟩,⟨⟨(R Z586 u16 16),(R (R Z4373 u23 23) u87 87),(R (R Z7847 u64 64) u128 128),(R Z586 u16 16)⟩,⟨(R u93 Z1516 93),Z5256,(R u93 Z1516 93),(R u93 Z1516 93)⟩,⟨(R u109 Z2356 109),(R Z6364 u92 92),(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3080,(R (R Z7291 u64 64) u128 128),Z3080,Z3080⟩⟩,⟨⟨Z883,Z4695,Z883,Z883⟩,⟨(R u107 Z1819 107),Z5408,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u113 Z2557 113),(R Z6775 u16 16),(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3357,Z7406,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3733,(R Z7599 u30 30),(R u65 Z125 65)⟩,⟨Z1111,Z5045,Z1111,Z1111⟩,⟨(R u72 Z2084 72),(R (R Z5585 u23 23) u87 87),(R u72 Z2084 72),(R u72 Z2084 72)⟩,⟨(R u102 Z2776 102),(R Z6960 u70 70),(R u102 Z2776 102),(R u102 Z2776 102)⟩⟩,⟨⟨(R u72 (R Z400 u70 70) 72),Z4120,(R (R Z7731 u64 64) u128 128),(R u72 (R Z400 u70 70) 72)⟩,⟨Z1385,(R Z5161 u78 78),Z1385,Z1385⟩,⟨(R u43 Z2246 43),Z5864,(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨Z2952,Z7196,Z2952,Z2952⟩⟩,⟨⟨(R Z617 u92 92),(R (R Z4406 u23 23) u87 87),(R Z617 u92 92),(R Z617 u92 92)⟩,⟨Z1604,Z5294,Z1604,Z1604⟩,⟨(R Z2457 u16 16),Z6520,(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨(R u109 (R u93 Z3141 93) 109),(R Z7315 u16 16),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨Z970,(R Z4911 u78 78),Z970,Z970⟩,⟨Z1859,(R (R Z5430 u23 23) u87 87),Z1859,Z1859⟩,⟨(R u113 Z2617 113),(R Z6808 u92 92),(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3437,Z7430,Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u72 Z173 72),Z3795,(R Z7634 u30 30),(R u72 Z173 72)⟩,⟨(R Z1146 u70 70),(R Z5066 u78 78),(R Z1146 u70 70),(R Z1146 u70 70)⟩,⟨(R u109 (R u107 Z2140 107) 109),Z5700,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨Z2827,(R Z6987 u70 70),Z2827,Z2827⟩⟩,⟨⟨Z472,(R Z4184 u78 78),(R Z7763 u92 92),Z472⟩,⟨Z1419,(R Z5190 u78 78),Z1419,Z1419⟩,⟨(R u107 Z2278 107),(R Z6044 u70 70),(R u107 Z2278 107),(R u107 Z2278 107)⟩,⟨Z2989,(R Z7229 u30 30),Z2989,Z2989⟩⟩,⟨⟨(R (R Z697 u16 16) u30 30),Z4500,(R (R Z697 u16 16) u30 30),(R (R Z697 u16 16) u30 30)⟩,⟨Z1654,(R (R Z5328 u23 23) u87 87),Z1654,Z1654⟩,⟨(R u113 Z2508 113),(R (R Z6628 u64 64) u128 128),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3202,(R Z7341 u16 16),Z3202,Z3202⟩⟩,⟨⟨Z997,Z4935,Z997,Z997⟩,⟨Z1890,Z5501,Z1890,Z1890⟩,⟨Z2663,(R (R (R Z6847 u64 64) u92 92) u128 128),Z2663,Z2663⟩,⟨Z3495,(R Z7455 u30 30),Z3495,Z3495⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3505,Z7464,(R u1 Z18 1)⟩,⟨Z1002,Z4943,Z1002,Z1002⟩,⟨(R u109 Z1931 109),Z5507,(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨Z2671,(R (R (R Z6855 u30 30) u64 64) u128 128),Z2671,Z2671⟩⟩,⟨⟨Z181,Z3813,Z7641,Z181⟩,⟨Z1216,(R Z5071 u78 78),Z1216,Z1216⟩,⟨Z2177,Z5755,Z2177,Z2177⟩,⟨(R Z2837 u87 87),(R (R Z7002 u30 30) u70 70),(R Z2837 u87 87),(R Z2837 u87 87)⟩⟩,⟨⟨Z500,(R (R Z4200 u23 23) u87 87),(R (R (R Z7775 u30 30) u64 64) u128 128),Z500⟩,⟨(R u26 Z1424 26),Z5198,(R u26 Z1424 26),(R u26 Z1424 26)⟩,⟨(R u45 Z2307 45),(R (R (R Z6098 u64 64) u70 70) u128 128),(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨(R Z2997 u90 90),Z7236,(R Z2997 u90 90),(R Z2997 u90 90)⟩⟩,⟨⟨(R Z749 u16 16),Z4510,(R Z749 u16 16),(R Z749 u16 16)⟩,⟨(R (R Z1674 u92 92) u128 128),(R (R Z5336 u23 23) u87 87),(R (R Z1674 u92 92) u128 128),(R (R Z1674 u92 92) u128 128)⟩,⟨(R u113 Z2513 113),(R (R Z6705 u64 64) u128 128),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨(R Z3207 u128 128),(R Z7349 u16 16),(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩⟩,⟨⟨⟨Z35,Z3614,(R (R (R Z7530 u64 64) u92 92) u128 128),Z35⟩,⟨Z1031,(R (R Z4973 u23 23) u87 87),Z1031,Z1031⟩,⟨Z2009,(R (R Z5548 u23 23) u87 87),Z2009,Z2009⟩,⟨(R u113 Z2708 113),(R Z6912 u70 70),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R Z268 u8 8),Z3861,Z7669,(R Z268 u8 8)⟩,⟨(R u72 Z1246 72),(R Z5101 u78 78),(R u72 Z1246 72),(R u72 Z1246 72)⟩,⟨(R u43 Z2212 43),Z5779,(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨(R Z2864 u64 64),(R (R Z7106 u64 64) u128 128),(R Z2864 u64 64),(R Z2864 u64 64)⟩⟩,⟨⟨(R u107 Z547 107),(R (R Z4258 u23 23) u87 87),(R (R Z7831 u64 64) u128 128),(R u107 Z547 107)⟩,⟨(R u93 Z1499 93),(R (R Z5229 u23 23) u87 87),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u109 Z2325 109),Z6296,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R u107 Z3044 107),Z7270,(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩,⟨⟨(R u72 Z821 72),Z4616,(R u72 Z821 72),(R u72 Z821 72)⟩,⟨(R u102 Z1770 102),Z5379,(R u102 Z1770 102),(R u102 Z1770 102)⟩,⟨(R u49 Z2530 49),Z6753,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3263,(R (R (R Z7387 u16 16) u64 64) u128 128),Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3686,(R (R Z7577 u64 64) u128 128),(R u65 Z71 65)⟩,⟨(R u93 Z1088 93),Z5019,(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨Z2054,(R (R Z5574 u23 23) u87 87),Z2054,Z2054⟩,⟨Z2762,(R (R Z6936 u70 70) u92 92),Z2762,Z2762⟩⟩,⟨⟨(R Z352 u87 87),Z3884,(R Z7695 u92 92),(R Z352 u87 87)⟩,⟨(R u26 Z1323 26),(R Z5148 u78 78),(R u26 Z1323 26),(R u26 Z1323 26)⟩,⟨(R u107 Z2234 107),Z5846,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R Z2890 u128 128),(R Z7182 u16 16),(R Z2890 u128 128),(R Z2890 u128 128)⟩⟩,⟨⟨(R Z591 u16 16),(R (R Z4382 u23 23) u87 87),(R Z591 u16 16),(R Z591 u16 16)⟩,⟨(R u93 Z1554 93),Z5273,(R u93 Z1554 93),(R u93 Z1554 93)⟩,⟨(R u109 (R u102 Z2363 102) 109),(R (R Z6446 u64 64) u128 128),(R u109 (R u102 Z2363 102) 109),(R u109 (R u102 Z2363 102) 109)⟩,⟨(R Z3102 u92 92),(R (R Z7297 u16 16) u92 92),(R Z3102 u92 92),(R Z3102 u92 92)⟩⟩,⟨⟨Z925,Z4708,Z925,Z925⟩,⟨Z1837,Z5415,Z1837,Z1837⟩,⟨(R u49 Z2588 49),(R Z6784 u30 30),(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3378,(R Z7413 u92 92),Z3378,Z3378⟩⟩⟩,⟨⟨⟨Z139,Z3760,(R (R Z7611 u64 64) u128 128),Z139⟩,⟨Z1126,Z5050,Z1126,Z1126⟩,⟨(R u102 Z2089 102),Z5667,(R u102 Z2089 102),(R u102 Z2089 102)⟩,⟨Z2782,(R Z6969 u70 70),Z2782,Z2782⟩⟩,⟨⟨(R u1 Z414 1),(R Z4144 u78 78),(R (R Z7739 u30 30) u92 92),(R u1 Z414 1)⟩,⟨(R Z1407 u92 92),(R Z5178 u78 78),(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨(R u43 Z2251 43),Z5869,(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨(R u26 Z2962 26),Z7215,(R u26 Z2962 26),(R u26 Z2962 26)⟩⟩,⟨⟨(R u45 Z631 45),(R (R Z4413 u23 23) u87 87),(R u45 Z631 45),(R u45 Z631 45)⟩,⟨(R u93 Z1614 93),Z5304,(R u93 Z1614 93),(R u93 Z1614 93)⟩,⟨Z2483,(R Z6552 u92 92),Z2483,Z2483⟩,⟨(R u109 (R u93 Z3151 93) 109),(R (R Z7323 u16 16) u30 30),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R Z985 u87 87),(R Z4919 u78 78),(R Z985 u87 87),(R Z985 u87 87)⟩,⟨Z1875,Z5452,Z1875,Z1875⟩,⟨Z2647,Z6824,Z2647,Z2647⟩,⟨Z3455,Z7440,Z3455,Z3455⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3521,(R (R Z7482 u64 64) u128 128),(R u65 Z22 65)⟩,⟨Z1006,(R (R Z4952 u23 23) u87 87),Z1006,Z1006⟩,⟨(R u102 Z1981 102),(R (R Z5525 u23 23) u87 87),(R u102 Z1981 102),(R u102 Z1981 102)⟩,⟨Z2675,Z6875,Z2675,Z2675⟩⟩,⟨⟨Z187,Z3821,(R Z7647 u92 92),Z187⟩,⟨(R (R Z1224 u8 8) u23 23),(R Z5078 u78 78),(R (R Z1224 u8 8) u23 23),(R (R Z1224 u8 8) u23 23)⟩,⟨Z2195,Z5760,Z2195,Z2195⟩,⟨Z2841,(R (R Z7006 u30 30) u70 70),Z2841,Z2841⟩⟩,⟨⟨(R (R Z510 u78 78) u90 90),Z4208,(R Z7782 u30 30),(R (R Z510 u78 78) u90 90)⟩,⟨(R u26 Z1428 26),Z5204,(R u26 Z1428 26),(R u26 Z1428 26)⟩,⟨(R u45 Z2312 45),Z6216,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R u43 Z3009 43),Z7244,(R u43 Z3009 43),(R u43 Z3009 43)⟩⟩,⟨⟨Z772,Z4556,Z772,Z772⟩,⟨(R u49 (R u1 Z1688 1) 49),Z5353,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u113 Z2517 113),(R Z6714 u70 70),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3211,(R (R Z7356 u16 16) u92 92),Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3619,(R (R Z7545 u64 64) u128 128),(R u1 Z39 1)⟩,⟨Z1038,(R (R Z4977 u23 23) u87 87),Z1038,Z1038⟩,⟨Z2021,(R (R Z5555 u23 23) u87 87),Z2021,Z2021⟩,⟨(R u113 Z2718 113),(R (R Z6918 u16 16) u70 70),(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨(R Z272 u38 38),Z3866,Z7675,(R Z272 u38 38)⟩,⟨(R u93 Z1292 93),(R (R (R Z5108 u23 23) u78 78) u87 87),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u43 Z2221 43),Z5783,(R u43 Z2221 43),(R u43 Z2221 43)⟩,⟨Z2869,(R Z7140 u30 30),Z2869,Z2869⟩⟩,⟨⟨(R u107 Z556 107),Z4280,(R (R Z7836 u64 64) u128 128),(R u107 Z556 107)⟩,⟨(R u93 Z1504 93),(R (R Z5233 u23 23) u87 87),(R u93 Z1504 93),(R u93 Z1504 93)⟩,⟨Z2329,(R Z6314 u30 30),Z2329,Z2329⟩,⟨Z3067,(R (R Z7282 u64 64) u128 128),Z3067,Z3067⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4675,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u102 Z1775 102),Z5387,(R u102 Z1775 102),(R u102 Z1775 102)⟩,⟨(R u113 Z2550 113),(R (R Z6763 u64 64) u128 128),(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3325,(R Z7392 u16 16),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3710,Z7584,(R u1 Z91 1)⟩,⟨Z1098,Z5025,Z1098,Z1098⟩,⟨(R (R Z2071 u8 8) u38 38),(R (R Z5578 u23 23) u87 87),(R (R Z2071 u8 8) u38 38),(R (R Z2071 u8 8) u38 38)⟩,⟨Z2769,(R Z6944 u70 70),Z2769,Z2769⟩⟩,⟨⟨(R u72 Z387 72),(R (R Z4068 u23 23) u87 87),Z7714,(R u72 Z387 72)⟩,⟨(R (R u26 Z1333 26) u30 30),(R Z5153 u78 78),(R (R u26 Z1333 26) u30 30),(R (R u26 Z1333 26) u30 30)⟩,⟨(R u107 Z2239 107),Z5857,(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R u113 Z2924 113),(R Z7186 u16 16),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨Z604,(R (R Z4396 u23 23) u87 87),Z604,Z604⟩,⟨Z1578,Z5278,Z1578,Z1578⟩,⟨(R u45 (R u43 Z2395 43) 45),(R Z6456 u92 92),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,⟨(R u45 Z3108 45),(R Z7303 u16 16),(R u45 Z3108 45),(R u45 Z3108 45)⟩⟩,⟨⟨(R Z933 u90 90),Z4726,(R Z933 u90 90),(R Z933 u90 90)⟩,⟨Z1847,(R (R Z5422 u23 23) u87 87),Z1847,Z1847⟩,⟨(R u113 Z2603 113),(R (R Z6792 u64 64) u128 128),(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3385,Z7421,Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R Z162 u8 8),Z3764,Z7623,(R Z162 u8 8)⟩,⟨Z1134,Z5055,Z1134,Z1134⟩,⟨(R u72 Z2093 72),Z5671,(R u72 Z2093 72),(R u72 Z2093 72)⟩,⟨Z2801,(R (R Z6973 u30 30) u70 70),Z2801,Z2801⟩⟩,⟨⟨(R u65 Z440 65),(R Z4165 u78 78),(R (R (R Z7753 u64 64) u92 92) u128 128),(R u65 Z440 65)⟩,⟨(R Z1411 u92 92),(R Z5182 u78 78),(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨(R u107 Z2271 107),Z5972,(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨(R u26 Z2966 26),Z7220,(R u26 Z2966 26),(R u26 Z2966 26)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R (R Z4420 u23 23) u87 87),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨Z1630,Z5308,Z1630,Z1630⟩,⟨(R u49 Z2490 49),(R Z6588 u30 30),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨(R (R Z3180 u30 30) u64 64),(R Z7330 u16 16),(R (R Z3180 u30 30) u64 64),(R (R Z3180 u30 30) u64 64)⟩⟩,⟨⟨Z990,(R (R Z4923 u23 23) u87 87),Z990,Z990⟩,⟨Z1882,Z5478,Z1882,Z1882⟩,⟨Z2651,Z6835,Z2651,Z2651⟩,⟨Z3462,(R Z7445 u92 92),Z3462,Z3462⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3546,(R (R Z7488 u64 64) u128 128),(R u65 Z26 65)⟩,⟨Z1016,Z4960,Z1016,Z1016⟩,⟨(R u102 (R Z1991 u70 70) 102),(R (R Z5529 u23 23) u87 87),(R u102 (R Z1991 u70 70) 102),(R u102 (R Z1991 u70 70) 102)⟩,⟨Z2679,(R (R Z6892 u30 30) u70 70),Z2679,Z2679⟩⟩,⟨⟨(R u1 Z200 1),Z3829,(R (R (R Z7651 u64 64) u92 92) u128 128),(R u1 Z200 1)⟩,⟨Z1238,(R Z5083 u78 78),Z1238,Z1238⟩,⟨Z2201,Z5771,Z2201,Z2201⟩,⟨Z2847,(R (R (R Z7026 u64 64) u70 70) u128 128),Z2847,Z2847⟩⟩,⟨⟨(R u43 Z519 43),Z4232,(R (R (R Z7795 u30 30) u64 64) u128 128),(R u43 Z519 43)⟩,⟨Z1432,(R (R Z5208 u23 23) u87 87),Z1432,Z1432⟩,⟨(R u109 Z2316 109),(R (R Z6232 u64 64) u128 128),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3021,(R Z7251 u92 92),Z3021,Z3021⟩⟩,⟨⟨Z776,Z4572,Z776,Z776⟩,⟨(R u113 (R u65 Z1723 65) 113),Z5358,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨Z2522,(R Z6720 u70 70),Z2522,Z2522⟩,⟨(R Z3236 u64 64),(R (R (R (R Z7361 u16 16) u64 64) u92 92) u128 128),(R Z3236 u64 64),(R Z3236 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3635,(R (R Z7566 u64 64) u128 128),(R u1 Z43 1)⟩,⟨Z1042,Z4997,Z1042,Z1042⟩,⟨Z2038,(R (R Z5566 u23 23) u87 87),Z2038,Z2038⟩,⟨Z2731,(R (R (R Z6923 u16 16) u30 30) u70 70),Z2731,Z2731⟩⟩,⟨⟨(R (R Z321 u8 8) u23 23),Z3875,(R (R Z7681 u64 64) u128 128),(R (R Z321 u8 8) u23 23)⟩,⟨(R u26 Z1309 26),(R (R (R Z5112 u23 23) u78 78) u87 87),(R u26 Z1309 26),(R u26 Z1309 26)⟩,⟨(R u43 Z2225 43),Z5787,(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨Z2876,(R (R Z7169 u64 64) u128 128),Z2876,Z2876⟩⟩,⟨⟨Z565,Z4300,(R (R Z7842 u64 64) u128 128),Z565⟩,⟨(R u93 Z1513 93),Z5252,(R u93 Z1513 93),(R u93 Z1513 93)⟩,⟨(R u45 Z2335 45),(R (R Z6346 u64 64) u128 128),(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3076,Z7287,Z3076,Z3076⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4690,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u43 Z1789 43),Z5399,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u113 Z2554 113),(R (R Z6769 u16 16) u92 92),(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3351,Z7399,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3718,(R Z7595 u92 92),(R u65 Z116 65)⟩,⟨Z1105,Z5041,Z1105,Z1105⟩,⟨(R u102 Z2078 102),(R (R Z5582 u23 23) u87 87),(R u102 Z2078 102),(R u102 Z2078 102)⟩,⟨Z2773,(R Z6954 u70 70),Z2773,Z2773⟩⟩,⟨⟨(R u72 Z397 72),Z4100,Z7727,(R u72 Z397 72)⟩,⟨Z1372,(R Z5158 u78 78),Z1372,Z1372⟩,⟨(R u43 Z2243 43),Z5861,(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨Z2942,Z7191,Z2942,Z2942⟩⟩,⟨⟨(R Z614 u92 92),(R (R Z4402 u23 23) u87 87),(R Z614 u92 92),(R Z614 u92 92)⟩,⟨(R u93 Z1599 93),Z5283,(R u93 Z1599 93),(R u93 Z1599 93)⟩,⟨(R u109 (R u107 Z2421 107) 109),(R (R Z6490 u64 64) u128 128),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,⟨(R u109 Z3134 109),(R Z7308 u16 16),(R u109 Z3134 109),(R u109 Z3134 109)⟩⟩,⟨⟨(R Z958 u23 23),(R Z4906 u78 78),(R Z958 u23 23),(R Z958 u23 23)⟩,⟨Z1853,(R (R Z5427 u23 23) u87 87),Z1853,Z1853⟩,⟨(R u113 Z2613 113),Z6803,(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3432,(R Z7425 u30 30),Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R Z166 u8 8),Z3773,(R (R Z7631 u64 64) u128 128),(R Z166 u8 8)⟩,⟨Z1143,(R Z5061 u78 78),Z1143,Z1143⟩,⟨(R u45 (R u43 Z2115 43) 45),Z5692,(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,⟨Z2818,(R Z6980 u70 70),Z2818,Z2818⟩⟩,⟨⟨Z463,(R Z4172 u78 78),(R Z7759 u92 92),Z463⟩,⟨(R u26 Z1416 26),(R Z5186 u78 78),(R u26 Z1416 26),(R u26 Z1416 26)⟩,⟨(R u107 Z2275 107),Z6012,(R u107 Z2275 107),(R u107 Z2275 107)⟩,⟨Z2983,(R (R Z7226 u64 64) u128 128),Z2983,Z2983⟩⟩,⟨⟨(R (R Z694 u16 16) u30 30),Z4486,(R (R Z694 u16 16) u30 30),(R (R Z694 u16 16) u30 30)⟩,⟨(R (R Z1650 u16 16) u64 64),Z5312,(R (R Z1650 u16 16) u64 64),(R (R Z1650 u16 16) u64 64)⟩,⟨(R u49 Z2505 49),(R (R (R Z6599 u30 30) u64 64) u128 128),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3191,(R Z7338 u16 16),Z3191,Z3191⟩⟩,⟨⟨Z994,Z4932,Z994,Z994⟩,⟨Z1887,Z5496,Z1887,Z1887⟩,⟨Z2659,(R Z6843 u92 92),Z2659,Z2659⟩,⟨Z3488,(R Z7451 u92 92),Z3488,Z3488⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3570,Z7507,(R u65 Z30 65)⟩,⟨Z1022,(R (R Z4967 u23 23) u87 87),Z1022,Z1022⟩,⟨(R u102 (R Z1995 u70 70) 102),(R (R Z5544 u23 23) u87 87),(R u102 (R Z1995 u70 70) 102),(R u102 (R Z1995 u70 70) 102)⟩,⟨(R u49 Z2687 49),(R Z6905 u70 70),(R u49 Z2687 49),(R u49 Z2687 49)⟩⟩,⟨⟨(R u65 Z233 65),Z3855,(R Z7656 u30 30),(R u65 Z233 65)⟩,⟨Z1242,(R Z5087 u78 78),Z1242,Z1242⟩,⟨Z2205,Z5775,Z2205,Z2205⟩,⟨Z2856,(R (R (R Z7036 u64 64) u70 70) u128 128),Z2856,Z2856⟩⟩,⟨⟨(R u43 Z530 43),Z4246,(R (R Z7814 u64 64) u128 128),(R u43 Z530 43)⟩,⟨(R u93 Z1495 93),(R (R Z5223 u23 23) u87 87),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 Z2321 109),(R Z6284 u16 16),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R u107 Z3035 107),(R (R (R Z7256 u64 64) u92 92) u128 128),(R u107 Z3035 107),(R u107 Z3035 107)⟩⟩,⟨⟨(R u72 Z811 72),Z4586,(R u72 Z811 72),(R u72 Z811 72)⟩,⟨Z1755,Z5373,Z1755,Z1755⟩,⟨(R u49 Z2526 49),(R Z6726 u70 70),(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨(R Z3258 u128 128),(R (R (R (R Z7369 u16 16) u30 30) u64 64) u128 128),(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3658,Z7570,(R u65 Z64 65)⟩,⟨(R Z1067 u29 29),Z5015,(R Z1067 u29 29),(R Z1067 u29 29)⟩,⟨Z2046,(R (R Z5570 u23 23) u87 87),Z2046,Z2046⟩,⟨(R Z2757 u38 38),(R (R (R (R Z6931 u16 16) u64 64) u70 70) u128 128),(R Z2757 u38 38),(R Z2757 u38 38)⟩⟩,⟨⟨(R u72 Z330 72),Z3880,(R (R Z7686 u64 64) u128 128),(R u72 Z330 72)⟩,⟨(R u26 Z1316 26),(R Z5133 u78 78),(R u26 Z1316 26),(R u26 Z1316 26)⟩,⟨(R u107 Z2229 107),Z5810,(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨Z2885,(R Z7176 u16 16),Z2885,Z2885⟩⟩,⟨⟨(R Z587 u16 16),(R (R Z4374 u23 23) u87 87),(R (R Z7848 u64 64) u128 128),(R Z587 u16 16)⟩,⟨(R u93 Z1517 93),Z5257,(R u93 Z1517 93),(R u93 Z1517 93)⟩,⟨(R u109 (R u102 Z2357 102) 109),Z6384,(R u109 (R u102 Z2357 102) 109),(R u109 (R u102 Z2357 102) 109)⟩,⟨Z3092,(R (R Z7292 u64 64) u128 128),Z3092,Z3092⟩⟩,⟨⟨(R u26 Z894 26),Z4696,(R u26 Z894 26),(R u26 Z894 26)⟩,⟨(R u107 Z1827 107),Z5409,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u113 Z2558 113),(R (R (R Z6778 u16 16) u64 64) u128 128),(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3359,Z7408,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3735,(R Z7600 u30 30),(R u65 Z126 65)⟩,⟨Z1114,Z5046,Z1114,Z1114⟩,⟨(R u72 Z2085 72),(R (R Z5586 u23 23) u87 87),(R u72 Z2085 72),(R u72 Z2085 72)⟩,⟨(R u102 Z2777 102),(R (R Z6961 u70 70) u92 92),(R u102 Z2777 102),(R u102 Z2777 102)⟩⟩,⟨⟨(R u72 (R Z401 u70 70) 72),(R Z4124 u78 78),(R (R Z7732 u64 64) u128 128),(R u72 (R Z401 u70 70) 72)⟩,⟨Z1400,(R Z5162 u78 78),Z1400,Z1400⟩,⟨(R u43 Z2247 43),Z5865,(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨(R u26 Z2953 26),Z7198,(R u26 Z2953 26),(R u26 Z2953 26)⟩⟩,⟨⟨Z618,(R (R Z4407 u23 23) u87 87),Z618,Z618⟩,⟨Z1605,Z5297,Z1605,Z1605⟩,⟨(R (R Z2458 u16 16) u64 64),(R (R Z6530 u64 64) u128 128),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨(R u109 Z3143 109),(R Z7316 u16 16),(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩,⟨⟨Z971,(R Z4912 u78 78),Z971,Z971⟩,⟨Z1861,Z5445,Z1861,Z1861⟩,⟨Z2626,(R Z6809 u30 30),Z2626,Z2626⟩,⟨Z3439,Z7432,Z3439,Z3439⟩⟩⟩,⟨⟨⟨Z175,Z3799,Z7636,Z175⟩,⟨(R Z1147 u70 70),(R Z5067 u78 78),(R Z1147 u70 70),(R Z1147 u70 70)⟩,⟨(R u109 (R u107 Z2141 107) 109),Z5701,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨Z2830,(R Z6988 u70 70),Z2830,Z2830⟩⟩,⟨⟨(R u26 Z475 26),(R Z4186 u78 78),(R Z7764 u92 92),(R u26 Z475 26)⟩,⟨Z1420,(R Z5191 u78 78),Z1420,Z1420⟩,⟨(R u45 Z2297 45),(R Z6052 u70 70),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z2993,Z7231,Z2993,Z2993⟩⟩,⟨⟨Z724,Z4502,Z724,Z724⟩,⟨Z1659,(R (R Z5330 u23 23) u87 87),Z1659,Z1659⟩,⟨(R u113 Z2509 113),Z6662,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3203,(R (R (R Z7342 u16 16) u64 64) u128 128),Z3203,Z3203⟩⟩,⟨⟨Z998,Z4936,Z998,Z998⟩,⟨(R Z1913 u38 38),Z5502,(R Z1913 u38 38),(R Z1913 u38 38)⟩,⟨Z2664,(R Z6849 u30 30),Z2664,Z2664⟩,⟨Z3496,(R Z7456 u30 30),Z3496,Z3496⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38285 ok38285)
