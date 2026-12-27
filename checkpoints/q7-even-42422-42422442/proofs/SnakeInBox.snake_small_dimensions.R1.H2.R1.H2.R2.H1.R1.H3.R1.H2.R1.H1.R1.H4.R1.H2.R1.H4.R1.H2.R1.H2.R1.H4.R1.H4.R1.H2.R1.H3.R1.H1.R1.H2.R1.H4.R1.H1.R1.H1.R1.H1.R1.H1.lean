import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H4_R1_H1_R1_H1_R1_H1_R1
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
private def s20922 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 7822284278442500816950) (lf 57349) (lf 57349)) (node (lf 1405189058732695606) (lf 1153049057083326472) (lf 1405189058732695606) (lf 1405189058732695606)) (lf 1007691) (lf 16846315707)) (node (node (lf 113259295359110) (lf 9298113886230101524552) (lf 113259295359110) (lf 113259295359110)) (node (lf 106115288670369) (lf 936849887092932664) (lf 106115288670369) (lf 106115288670369)) (lf 1876069) (lf 3227941)) (node (node (lf 221203) (lf 122607358820400) (lf 221203) (lf 221203)) (node (lf 1679437) (lf 140750240350270) (lf 1679437) (lf 1679437)) (lf 16040943819) (lf 3342697)) (node (node (lf 1450033) (lf 134154579509308) (lf 1450033) (lf 1450033)) (node (lf 1080987069898670280) (lf 8781713129760258621496) (lf 1080987069898670280) (lf 1080987069898670280)) (lf 141303419314353) (lf 116558433779736))) (node (node (node (lf 1409392645) (lf 136351656640566) (lf 1409392645) (lf 1409392645)) (node (lf 33539064422427) (lf 104464342564876) (lf 33539064422427) (lf 33539064422427)) (lf 1663131) (lf 141304224751857)) (node (node (lf 7748434236364146507923) (lf 123158993305676) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 125907840344261) (lf 936836693356052500) (lf 125907840344261) (lf 125907840344261)) (lf 15906676901) (lf 3178809)) (node (node (lf 157234323734550) (lf 1004407181514620964) (lf 157234323734550) (lf 157234323734550)) (node (lf 1062963875027697860) (lf 140748494700580) (lf 1062963875027697860) (lf 1062963875027697860)) (lf 132507057823949) (lf 3252619)) (node (node (lf 16308986035) (lf 78074452475912) (lf 16308986035) (lf 16308986035)) (node (lf 9003002018649834406084) (lf 1153035866567475262) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 2007157) (lf 1490998))) (node (node (node (lf 10134560903) (lf 123157785346106) (lf 10134560903) (lf 10134560903)) (node (lf 173731159187514) (lf 90170692059172) (lf 173731159187514) (lf 173731159187514)) (lf 16980353229) (lf 3187075)) (node (node (lf 1745045) (lf 9298239993616737894484) (lf 1745045) (lf 1745045)) (node (lf 57729796874309) (lf 855777398426681386) (lf 57729796874309) (lf 57729796874309)) (lf 15503777959) (lf 3195205)) (node (node (lf 1368103) (lf 1044951123436044330) (lf 1368103) (lf 1368103)) (node (lf 8191291231262545068174) (lf 1153019372953288752) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 131957436268750) (lf 112160387203096)) (node (node (lf 134152768077972) (lf 936836692550746120) (lf 134152768077972) (lf 134152768077972)) (lf 1728711) (lf 2023543) (lf 1572928))) (node (node (node (lf 109960357789828) (lf 113262583201856) (lf 109960357789828) (lf 109960357789828)) (node (lf 12886466742) (lf 91268995055654) (lf 12886466742) (lf 12886466742)) (lf 8302034753247350751392) (lf 3178773)) (node (node (lf 10330573028832560988168) (lf 1004417075240370184) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 119311039013001) (lf 101165807665208) (lf 119311039013001) (lf 119311039013001)) (lf 1080992019110461640) (lf 3424599)) (node (node (lf 15906250917) (lf 950367285460631602) (lf 15906250917) (lf 15906250917)) (node (lf 62128917192777) (lf 8781587024572645507120) (lf 62128917192777) (lf 62128917192777)) (lf 13577312604388730732592) (lf 102264782405656)) (node (node (lf 135802505322675) (lf 7674674271766769500168) (lf 135802505322675) (lf 135802505322675)) (lf 5973286937) (lf 13872496542763149099064) (lf 136353669906516)))) (node (node (node (node (lf 1161938600137375748) (lf 109963377180726) (lf 1161938600137375748) (lf 1161938600137375748)) (node (lf 16711622839) (lf 96766553096204) (lf 16711622839) (lf 16711622839)) (lf 1827037) (lf 68727329366077)) (node (node (lf 3288440841) (lf 123158724870216) (lf 3288440841) (lf 3288440841)) (node (lf 869299194036617376) (lf 17181032508) (lf 869299194036617376) (lf 869299194036617376)) (lf 7852630117) (lf 3162407)) (node (node (lf 1269899) (lf 116012436537424) (lf 1269899) (lf 1269899)) (node (lf 44535388872717) (lf 1062963872007028816) (lf 44535388872717) (lf 44535388872717)) (lf 1941613) (lf 3260781)) (node (node (lf 7583834161) (lf 140750239719486) (lf 7583834161) (lf 7583834161)) (node (lf 1745107) (lf 1044942872669356092) (lf 1745107) (lf 1745107)) (lf 9445818464107210014896) (lf 9298239960631389061144))) (node (node (node (lf 4630683653) (lf 105565599039546) (lf 4630683653) (lf 4630683653)) (node (lf 105015911276715) (lf 17181179916) (lf 105015911276715) (lf 105015911276715)) (lf 6510321741) (lf 141304224686273)) (node (node (lf 1243039678052057092) (lf 136353133035596) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 954875284611965060) (lf 90170691387428) (lf 954875284611965060) (lf 954875284611965060)) (lf 9003074085041038983332) (lf 3178813)) (node (node (lf 12953329817) (lf 950360687585460262) (lf 12953329817) (lf 12953329817)) (node (lf 1695823) (lf 1153018272770555942) (lf 1695823) (lf 1695823)) (lf 16175177933) (lf 3449251)) (node (node (lf 12416606373) (lf 738668413341433864) (lf 12416606373) (lf 12416606373)) (node (lf 729159) (lf 1153035866970128452) (lf 729159) (lf 729159)) (lf 13724936101522781798484) (lf 116560715481146))) (node (node (node (lf 11208351879) (lf 136351925076026) (lf 11208351879) (lf 11208351879)) (node (lf 4362592315) (lf 130852622286958) (lf 4362592315) (lf 4362592315)) (lf 1827023) (lf 3285391)) (node (node (lf 188435) (lf 138552693194836) (lf 188435) (lf 188435)) (node (lf 99135754527527676485877828) (lf 828759099197292592) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (lf 66528037642313) (lf 3342661)) (node (node (lf 15436529831) (lf 140751649718314) (lf 15436529831) (lf 15436529831)) (node (lf 1712209) (lf 8781478938181588418608) (lf 1712209) (lf 1712209)) (lf 62129856946281) (lf 138548666662936)) (node (node (lf 34638441930803) (lf 140748226887688) (lf 34638441930803) (lf 34638441930803)) (lf 2023623) (lf 16712130803) (lf 123158724870216))) (node (node (node (lf 2885787659) (lf 8855446067257749012544) (lf 2885787659) (lf 2885787659)) (node (lf 35738356260913) (lf 792727002435420202) (lf 35738356260913) (lf 35738356260913)) (lf 843877) (lf 3408153)) (node (node (lf 101715631349909) (lf 116010288283660) (lf 101715631349909) (lf 101715631349909)) (node (lf 8560226109437932765320) (lf 107762877497404) (lf 8560226109437932765320) (lf 8560226109437932765320)) (lf 1925227) (lf 3318163)) (node (node (lf 15839133860) (lf 950367285863284792) (lf 15839133860) (lf 15839133860)) (node (lf 114912858317001) (lf 1153049059767681072) (lf 114912858317001) (lf 114912858317001)) (lf 132507192107185) (lf 7822320290746845429784)) (node (node (lf 135802505322663) (lf 1044909887320457224) (lf 135802505322663) (lf 135802505322663)) (lf 16711885013) (lf 141303956054201) (lf 138553498501216)))) (node (node (node (node (lf 1138823) (lf 113261912113206) (lf 1138823) (lf 1138823)) (node (lf 12953526425) (lf 114358739402764) (lf 12953526425) (lf 12953526425)) (lf 1810587) (lf 141304224768237)) (node (node (lf 149538950479884) (lf 136352864600136) (lf 149538950479884) (lf 149538950479884)) (node (lf 1153027619828400288) (lf 1062963870799069264) (lf 1153027619828400288) (lf 1153027619828400288)) (lf 7852564517) (lf 3260715)) (node (node (lf 10805797013) (lf 950352989795991572) (lf 10805797013) (lf 10805797013)) (node (lf 100344827939109294114947140) (lf 1062977066146562152) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 13429734148749317144652) (lf 3285391)) (node (node (lf 1378133375436873746) (lf 1062965523690389572) (lf 1378133375436873746) (lf 1378133375436873746)) (node (lf 64327672045637) (lf 140753058463804) (lf 64327672045637) (lf 64327672045637)) (lf 9445818463007429755056) (lf 138548666662936))) (node (node (node (lf 13221568645) (lf 9150503897146556252218) (lf 13221568645) (lf 13221568645)) (node (lf 855786745484361882) (lf 855785088431357964) (lf 855786745484361882) (lf 855786745484361882)) (lf 8389369933) (lf 141303956119745)) (node (node (lf 1220755) (lf 9298167932724164952142) (lf 1220755) (lf 1220755)) (node (lf 5302198343) (lf 792724804620124198) (lf 5302198343) (lf 5302198343)) (lf 7449927719) (lf 3350935)) (node (node (lf 123158188531864) (lf 1062965521677123622) (lf 123158188531864) (lf 123158188531864)) (node (lf 114912858300559) (lf 7674638261661448142890) (lf 114912858300559) (lf 114912858300559)) (lf 9298240007368016167116) (lf 3375485)) (node (node (lf 16443138213) (lf 855762003653279752) (lf 16443138213) (lf 16443138213)) (node (lf 974919) (lf 1153049061915164752) (lf 974919) (lf 974919)) (lf 16443662549) (lf 138550948364346))) (node (node (node (lf 7305658333200028598407) (lf 9298059838636526469184) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 4228341815) (lf 90169483427876) (lf 4228341815) (lf 4228341815)) (lf 193520556802136) (lf 3547567)) (node (node (lf 10268893319) (lf 138553498501216) (lf 10268893319) (lf 10268893319)) (node (lf 114912455614661) (lf 1044931881311469616) (lf 114912455614661) (lf 114912455614661)) (lf 132506789404873) (lf 3359055)) (node (node (lf 1342130966965346314) (lf 950367285326413872) (lf 1342130966965346314) (lf 1342130966965346314)) (node (lf 6510223439) (lf 140749300006960) (lf 6510223439) (lf 6510223439)) (lf 62129856913457) (lf 7822239225953552613400)) (node (node (lf 93696104730989123407757334) (lf 7231916385199915925512) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (lf 6510288981) (lf 16577781943) (lf 123158993305676))) (node (node (node (lf 11476885643) (lf 138551351017536) (lf 11476885643) (lf 11476885643)) (node (lf 1441187619047702576) (lf 936845489046421552) (lf 1441187619047702576) (lf 1441187619047702576)) (lf 1594336947366314084) (lf 3359007)) (node (node (lf 101715631349897) (lf 116011630624780) (lf 101715631349897) (lf 101715631349897)) (node (lf 1663051) (lf 130852622024764) (lf 1663051) (lf 1663051)) (lf 7449960491) (lf 3473761)) (node (node (lf 4228259879) (lf 140751649833016) (lf 4228259879) (lf 4228259879)) (node (lf 132505178595529) (lf 7010591508201761865778) (lf 132505178595529) (lf 132505178595529)) (lf 141303419363537) (lf 9298077831044803428376)) (node (node (lf 9076626847213796245654) (lf 8560145008904202862600) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 15101272217) (lf 9187586568371679461560) (lf 2031736)))) (node (node (node (node (lf 1089541) (lf 123157516910646) (lf 1089541) (lf 1089541)) (node (lf 1531963) (lf 91270202834956) (lf 1531963) (lf 1531963)) (lf 1728715) (lf 1153060609606975708)) (node (node (lf 3422740499) (lf 9298113888429124780108) (lf 3422740499) (lf 3422740499)) (node (lf 11953940561512800755716) (lf 1071984264193359976) (lf 11953940561512800755716) (lf 11953940561512800755716)) (lf 15638241477) (lf 3227955)) (node (node (lf 14765260954) (lf 116012436684880) (lf 14765260954) (lf 14765260954)) (node (lf 130306155323589) (lf 140753327358060) (lf 130306155323589) (lf 130306155323589)) (lf 16175177963) (lf 3506545)) (node (node (lf 12550856883) (lf 1062977069569114216) (lf 12550856883) (lf 12550856883)) (node (lf 102762974726248130400632852) (lf 8560172060188781084734) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 16443662515) (lf 116560447045686))) (node (node (node (lf 882795696851320965) (lf 113262180548666) (lf 882795696851320965) (lf 882795696851320965)) (node (lf 1126002723126591642) (lf 140750642249740) (lf 1126002723126591642) (lf 1126002723126591642)) (lf 1843421) (lf 1157563659344150720)) (node (node (lf 14295441557) (lf 136353267253326) (lf 14295441557) (lf 14295441557)) (node (lf 15503843527) (lf 1098969579281874982) (lf 15503843527) (lf 15503843527)) (lf 15638257831) (lf 3506497)) (node (node (lf 160535408844804) (lf 116009885728810) (lf 160535408844804) (lf 160535408844804)) (node (lf 113813078204559) (lf 140748897353770) (lf 113813078204559) (lf 113813078204559)) (lf 132507192090831) (lf 3383707)) (node (node (lf 16443187349) (lf 7674512142180183867400) (lf 16443187349) (lf 16443187349)) (node (lf 1777875) (lf 1153051262549065832) (lf 1777875) (lf 1777875)) (lf 16712114389) (lf 116561118134336))) (node (node (node (lf 110511187370119) (lf 8855355995265201438784) (lf 110511187370119) (lf 110511187370119)) (node (lf 105565935583414) (lf 1071946880798015524) (lf 105565935583414) (lf 105565935583414)) (lf 123709622460577) (lf 3326221)) (node (node (lf 819738705199775878) (lf 138555109113976) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 114912455598217) (lf 97867272781874) (lf 114912455598217) (lf 114912455598217)) (lf 136904835899593) (lf 3539279)) (node (node (lf 128655344099466) (lf 1098994319367241776) (lf 128655344099466) (lf 128655344099466)) (node (lf 5436448841) (lf 8560172052492199690288) (lf 5436448841) (lf 5436448841)) (lf 62129722499121) (lf 7822257240352062128152)) (node (node (lf 101717107859607) (lf 7231925392399170682888) (lf 101717107859607) (lf 101717107859607)) (lf 6510288969) (lf 66528306077753) (lf 1671244))) (node (node (node (lf 5167489029) (lf 112163608428616) (lf 5167489029) (lf 5167489029)) (node (lf 141300197744825) (lf 140749300678704) (lf 141300197744825) (lf 141300197744825)) (lf 1925351) (lf 3490079)) (node (node (lf 7969822186296669536392) (lf 134154579509260) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 13758980235) (lf 1044939577892864062) (lf 13758980235) (lf 13758980235)) (lf 16846266603) (lf 3228003)) (node (node (lf 7449436199) (lf 116012436029500) (lf 7449436199) (lf 7449436199)) (node (lf 132506252353741) (lf 140749836877880) (lf 132506252353741) (lf 132506252353741)) (lf 132507057856689) (lf 8265096191712208519192)) (node (node (lf 35737953558553) (lf 8707800026287440527368) (lf 35737953558553) (lf 35737953558553)) (lf 761931) (lf 8389615675) (lf 8855274924974350483510))))) (node (node (node (node (node (lf 90119) (lf 8855301946572114755638) (lf 90119) (lf 90119)) (node (lf 1405189058262908952) (lf 1153051256106614792) (lf 1405189058262908952) (lf 1405189058262908952)) (lf 614427) (lf 16846250171)) (node (node (lf 13825597578) (lf 116561655005256) (lf 13825597578) (lf 13825597578)) (node (lf 141300197695665) (lf 1044936278150021176) (lf 141300197695665) (lf 141300197695665)) (lf 7315726437) (lf 3260709)) (node (node (lf 221195) (lf 116010423271474) (lf 221195) (lf 221195)) (node (lf 59928551710789) (lf 936856485370658884) (lf 59928551710789) (lf 59928551710789)) (lf 16040943787) (lf 3178861)) (node (node (lf 532529) (lf 17181597756) (lf 532529) (lf 532529)) (node (lf 1080987069898653896) (lf 936853181466918972) (lf 1080987069898653896) (lf 1080987069898653896)) (lf 132506789224625) (lf 9150593950447406153752))) (node (node (node (lf 2483134469) (lf 138550679928886) (lf 2483134469) (lf 2483134469)) (node (lf 67624059232299) (lf 114359947362316) (lf 67624059232299) (lf 67624059232299)) (lf 2056347) (lf 141304224751841)) (node (node (lf 1220629) (lf 9298239989218691383372) (lf 1220629) (lf 1220629)) (node (lf 112713432342661) (lf 140747420958740) (lf 112713432342661) (lf 112713432342661)) (lf 16443547845) (lf 3211577)) (node (node (lf 19193643034) (lf 950352991003951142) (lf 19193643034) (lf 19193643034)) (node (lf 1062970472298815690) (lf 7674701308757696561188) (lf 1062970472298815690) (lf 1062970472298815690)) (lf 16175177957) (lf 3375481)) (node (node (lf 102816619585683) (lf 936823494652559368) (lf 102816619585683) (lf 102816619585683)) (node (lf 8117540287063797563540) (lf 1153049060707205182) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 68727597867093) (lf 105565599039546))) (node (node (node (lf 11208302727) (lf 9150666026733141884986) (lf 11208302727) (lf 11208302727)) (node (lf 173731159212093) (lf 96767761825840) (lf 173731159212093) (lf 173731159212093)) (lf 1810637) (lf 3219847)) (node (node (lf 14295408773) (lf 131955623329876) (lf 14295408773) (lf 14295408773)) (node (lf 44535120437257) (lf 936842191719497770) (lf 44535120437257) (lf 44535120437257)) (lf 9076870068535266164902) (lf 3227973)) (node (node (lf 1324114369164140550) (lf 1062965521945559082) (lf 1324114369164140550) (lf 1324114369164140550)) (node (lf 8781650092566125297806) (lf 7010591507102250238000) (lf 8781650092566125297806) (lf 8781650092566125297806)) (lf 131957436235982) (lf 116558433779736)) (node (node (lf 134152365310100) (lf 1044923083607834632) (lf 134152365310100) (lf 134152365310100)) (lf 2023635) (lf 8121147507) (lf 112163608428616))) (node (node (node (lf 109961364447366) (lf 9150539929242110165056) (lf 109961364447366) (lf 109961364447366)) (node (lf 12819316918) (lf 1044926382545371174) (lf 12819316918) (lf 12819316918)) (lf 9445746397716005191840) (lf 3227925)) (node (node (lf 88520954929289) (lf 14966439948) (lf 88520954929289) (lf 88520954929289)) (node (lf 128107132035209) (lf 855785095008075832) (lf 128107132035209) (lf 128107132035209)) (lf 1117020816129425608) (lf 3359067)) (node (node (lf 11812552868) (lf 1062965522482430002) (lf 11812552868) (lf 11812552868)) (node (lf 6510223433) (lf 1153035865627951152) (lf 6510223433) (lf 6510223433)) (lf 132507192107241) (lf 7600923333064909127704)) (node (node (lf 100617327796375) (lf 1153022668803866632) (lf 100617327796375) (lf 100617327796375)) (lf 8120901657) (lf 141303956283625) (lf 1736788)))) (node (node (node (node (lf 1106053) (lf 8265060179407863906358) (lf 1106053) (lf 1106053)) (node (lf 106115288719513) (lf 101164599672844) (lf 106115288719513) (lf 106115288719513)) (lf 1810643) (lf 14020088513050675347548)) (node (node (lf 5435924489) (lf 9150666034429723279432) (lf 5435924489) (lf 5435924489)) (node (lf 1153027620231119024) (lf 936853185627815998) (lf 1153027620231119024) (lf 1153027620231119024)) (lf 7315693637) (lf 3211559)) (node (node (lf 1532059) (lf 129756533211244) (lf 1532059) (lf 1532059)) (node (lf 59928820162573) (lf 1071971071261786192) (lf 59928820162573) (lf 59928820162573)) (lf 68727060930661) (lf 3309933)) (node (node (lf 16174817457) (lf 140751649882174) (lf 16174817457) (lf 16174817457)) (node (lf 1990867) (lf 140750642249788) (lf 1990867) (lf 1990867)) (lf 8892402629997261095088) (lf 131951596797976))) (node (node (node (lf 4630814725) (lf 7600959380553625829434) (lf 4630814725) (lf 4630814725)) (node (lf 105015911211163) (lf 140748897206284) (lf 105015911211163) (lf 105015911211163)) (lf 8389402717) (lf 141304224555201)) (node (node (lf 1243039678253408260) (lf 138552156323916) (lf 1243039678253408260) (lf 1243039678253408260)) (node (lf 1026932878649892996) (lf 855774099891798052) (lf 1026932878649892996) (lf 1026932878649892996)) (lf 1892455) (lf 3195197)) (node (node (lf 15100813465) (lf 116009617293350) (lf 15100813465) (lf 15100813465)) (node (lf 1504246261309063238) (lf 140748628918310) (lf 1504246261309063238) (lf 1504246261309063238)) (lf 16980484325) (lf 3506553)) (node (node (lf 12416606357) (lf 792711608869978120) (lf 12416606357) (lf 12416606357)) (node (lf 729111) (lf 1153051260133146692) (lf 729111) (lf 729111)) (lf 13724936103172250566740) (lf 123157785346106))) (node (node (node (lf 13355835527) (lf 138550948364346) (lf 13355835527) (lf 13355835527)) (node (lf 4362592311) (lf 17181180046) (lf 4362592311) (lf 4362592311)) (lf 1843297) (lf 3293443)) (node (node (lf 188423) (lf 131956428636256) (lf 188423) (lf 188423)) (node (lf 99135164195684672269221896) (lf 96767761154096) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (lf 13282196226605860044900) (lf 3408201)) (node (node (lf 15436406918) (lf 950357389721616432) (lf 15436406918) (lf 15436406918)) (node (lf 62127843434573) (lf 1153022671488221232) (lf 62127843434573) (lf 62127843434573)) (lf 62129856946257) (lf 1245208)) (node (node (lf 31339772796967) (lf 7674584199774221926408) (lf 31339772796967) (lf 31339772796967)) (lf 1630359) (lf 16712130791) (lf 136352864600136))) (node (node (node (lf 10403045515) (lf 123158187999296) (lf 10403045515) (lf 10403045515)) (node (lf 35738356228145) (lf 828759097989333040) (lf 35738356228145) (lf 35738356228145)) (lf 942181) (lf 3424537)) (node (node (lf 119307817394325) (lf 116010422517772) (lf 119307817394325) (lf 119307817394325)) (node (lf 8560262138234951729288) (lf 114359947362364) (lf 8560262138234951729288) (lf 8560262138234951729288)) (lf 7449976939) (lf 3375457)) (node (node (lf 3288686631) (lf 1062965522885083192) (lf 3288686631) (lf 3288686631)) (node (lf 123709085573325) (lf 8781713125362212110384) (lf 123709085573325) (lf 123709085573325)) (lf 141303419363561) (lf 9150485864056349065240)) (node (node (lf 7010591510958326464662) (lf 140746615652360) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 14564368537) (lf 136904835801273) (lf 1835104)))) (node (node (node (node (lf 1204359) (lf 8265096208204882935862) (lf 1204359) (lf 1204359)) (node (lf 16711688377) (lf 130851414065164) (lf 16711688377) (lf 16711688377)) (lf 1827019) (lf 141304224719085)) (node (node (lf 149538950479880) (lf 138551887888456) (lf 149538950479880) (lf 149538950479880)) (node (lf 1613893) (lf 1071971070053826640) (lf 1613893) (lf 1613893)) (lf 6778560549) (lf 3309867)) (node (node (lf 14832378005) (lf 116009886548010) (lf 14832378005) (lf 14832378005)) (node (lf 114912724082885) (lf 1071984265401319528) (lf 114912724082885) (lf 114912724082885)) (lf 13429788191944845590604) (lf 3375473)) (node (node (lf 1378164162030911539) (lf 1098994320709419076) (lf 1378164162030911539) (lf 1378164162030911539)) (node (lf 64327135043605) (lf 140753326932028) (lf 64327135043605) (lf 64327135043605)) (lf 1990771) (lf 102266795671606))) (node (node (node (lf 11074183301) (lf 112162668904506) (lf 11074183301) (lf 11074183301)) (node (lf 1126004372998078634) (lf 17180360716) (lf 1126004372998078634) (lf 1126004372998078634)) (lf 15101305045) (lf 141303419248833)) (node (node (lf 14295408787) (lf 123159127523406) (lf 14295408787) (lf 14295408787)) (node (lf 13893181639) (lf 801732003874881574) (lf 13893181639) (lf 13893181639)) (lf 16040927463) (lf 3375425)) (node (node (lf 1351717) (lf 950356289807319082) (lf 1351717) (lf 1351717)) (node (lf 114912858267791) (lf 1153018273038991402) (lf 114912858267791) (lf 114912858267791)) (lf 1957999) (lf 3391869)) (node (node (lf 16443138197) (lf 936826796946096136) (lf 16443138197) (lf 16443138197)) (node (lf 581655) (lf 8781713142954398154832) (lf 581655) (lf 581655)) (lf 139104933028053) (lf 1523770))) (node (node (node (lf 1122313) (lf 109964048269376) (lf 1122313) (lf 1122313)) (node (lf 516155) (lf 936838891976654884) (lf 516155) (lf 516155)) (lf 193520556802128) (lf 3178765)) (node (node (lf 12282175639) (lf 9298276037806919712880) (lf 12282175639) (lf 12282175639)) (node (lf 128106595147973) (lf 1062946279820984368) (lf 128106595147973) (lf 128106595147973)) (lf 136904835915977) (lf 3440975)) (node (node (lf 12550758539) (lf 950373882396278832) (lf 12550758539) (lf 12550758539)) (node (lf 7583965263) (lf 7674701315354766327856) (lf 7583965263) (lf 7583965263)) (lf 62129856716849) (lf 8264961083723387158552)) (node (node (lf 105015777091763) (lf 7674638242969750470664) (lf 105015777091763) (lf 105015777091763)) (lf 5973385289) (lf 1117028513516142774) (lf 131955086458956))) (node (node (node (lf 13624500363) (lf 8265060189303468556360) (lf 13624500363) (lf 13624500363)) (node (lf 1441187619047669808) (lf 1044931880103510064) (lf 1441187619047669808) (lf 1441187619047669808)) (lf 1892581) (lf 3408159)) (node (node (lf 119309428072601) (lf 116012436029452) (lf 119309428072601) (lf 119309428072601)) (node (lf 5302231115) (lf 17181179964) (lf 5302231115) (lf 5302231115)) (lf 8255266859) (lf 3490145)) (node (node (lf 7449485351) (lf 116011227922492) (lf 7449485351) (lf 7449485351)) (node (lf 132506252353743) (lf 140749434224690) (lf 132506252353743) (lf 132506252353743)) (lf 141303419363505) (lf 112160387203096)) (node (node (lf 9076653869361651826838) (lf 1153025967338799112) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 16711885001) (lf 9445854497302006923448) (lf 2064508)))) (node (node (node (node (lf 872488965) (lf 9298239977124063477814) (lf 872488965) (lf 872488965)) (node (lf 34638710399027) (lf 97867272699916) (lf 34638710399027) (lf 34638710399027)) (lf 2056403) (lf 1153060609606910172)) (node (node (lf 3422773267) (lf 116561923440716) (lf 3422773267) (lf 3422773267)) (node (lf 11953940565910847266820) (lf 140753058775144) (lf 11953940565910847266820) (lf 11953940565910847266820)) (lf 15638241445) (lf 3277107)) (node (node (lf 14765211796) (lf 17181597856) (lf 14765211796) (lf 14765211796)) (node (lf 130306960629957) (lf 140753461575790) (lf 130306960629957) (lf 130306960629957)) (lf 16980484331) (lf 3178869)) (node (node (lf 12282388627) (lf 1099008065611399276) (lf 12282388627) (lf 12282388627)) (node (lf 134705007239381) (lf 1153029269497610302) (lf 134705007239381) (lf 134705007239381)) (lf 16577880243) (lf 123157516910646))) (node (node (node (lf 1105927) (lf 9150539925943575281722) (lf 1105927) (lf 1105927)) (node (lf 68723839311931) (lf 140751447654412) (lf 68723839311931) (lf 68723839311931)) (lf 14832804045) (lf 1157563658807279808)) (node (node (lf 14295441557) (lf 138552290541646) (lf 14295441557) (lf 14295441557)) (node (lf 13893165191) (lf 140748629737510) (lf 13893165191) (lf 13893165191)) (lf 16577847527) (lf 3522881)) (node (node (lf 160535408844804) (lf 950363986388828202) (lf 160535408844804) (lf 160535408844804)) (node (lf 131405532717199) (lf 7674701312056231444522) (lf 131405532717199) (lf 131405532717199)) (lf 132507192058063) (lf 100065759117336)) (node (node (lf 16443023509) (lf 828750301493657608) (lf 16443023509) (lf 16443023509)) (node (lf 1777863) (lf 1153052362060709992) (lf 1777863) (lf 1777863)) (lf 16980549861) (lf 131954281152576))) (node (node (node (lf 110511187370117) (lf 112163071557696) (lf 110511187370117) (lf 110511187370117)) (node (lf 105565935583414) (lf 140748495372324) (lf 105565935583414) (lf 105565935583414)) (lf 141302345441441) (lf 3375377)) (node (node (lf 1253401) (lf 950352988990685192) (lf 1253401) (lf 1253401)) (node (lf 128107668906181) (lf 855781796473192498) (lf 128107668906181) (lf 128107668906181)) (lf 136905372803273) (lf 3391829)) (node (node (lf 11879669925) (lf 140751649767472) (lf 11879669925) (lf 11879669925)) (node (lf 62128917192781) (lf 1153029268558086192) (lf 62128917192781) (lf 62128917192781)) (lf 62129454063665) (lf 8264979098121896673304)) (node (node (lf 135802102669479) (lf 7674647250169005228040) (lf 135802102669479) (lf 135802102669479)) (lf 8120967257) (lf 13872496543863466164312) (lf 131955220676686))) (node (node (node (lf 1207006482449645572) (lf 9298086864632337252424) (lf 1207006482449645572) (lf 1207006482449645572)) (node (lf 106115691323553) (lf 140749434896434) (lf 106115691323553) (lf 106115691323553)) (lf 1990887) (lf 3522847)) (node (node (lf 7969822190145161576584) (lf 14966587534) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 15772278987) (lf 1062953976402378814) (lf 15772278987) (lf 15772278987)) (lf 15906726091) (lf 3309923)) (node (node (lf 7449600043) (lf 127557509644348) (lf 7449600043) (lf 7449600043)) (node (lf 132506252353737) (lf 7674701319752812838968) (lf 132506252353737) (lf 132506252353737)) (lf 141303419347153) (lf 8855392002071987912728)) (node (node (lf 66524816023607) (lf 8781587002582412951560) (lf 66524816023607) (lf 66524816023607)) (lf 761883) (lf 16980599027) (lf 9297996782744185028662))))) (node (node (node (node (node (lf 155655) (lf 9298023804341949300790) (lf 155655) (lf 155655)) (node (lf 12953526455) (lf 1153055654153191432) (lf 12953526455) (lf 12953526455)) (lf 1007643) (lf 1135045111048913082)) (node (node (lf 13825597574) (lf 8855446071655795523656) (lf 13825597574) (lf 13825597574)) (node (lf 141300197695649) (lf 114358739402812) (lf 141300197695649) (lf 141300197695649)) (lf 7047258181) (lf 3309861)) (node (node (lf 483355) (lf 14161133628) (lf 483355) (lf 483355)) (node (lf 42336231399437) (lf 140750643003460) (lf 42336231399437) (lf 42336231399437)) (lf 15772246187) (lf 3195245)) (node (node (lf 7583834161) (lf 17181696060) (lf 7583834161) (lf 7583834161)) (node (lf 1728595) (lf 140750239547452) (lf 1728595) (lf 1728595)) (lf 141303419117745) (lf 123155503644696))) (node (node (node (lf 4630618117) (lf 7527136375461634375738) (lf 4630618117) (lf 4630618117)) (node (lf 34638576115755) (lf 129753110380556) (lf 34638576115755) (lf 34638576115755)) (lf 9224371956932425629850) (lf 141304224751809)) (node (node (lf 46730922074117) (lf 131955086458956) (lf 46730922074117) (lf 46730922074117)) (node (lf 125908377247941) (lf 747687708834709540) (lf 125908377247941) (lf 125908377247941)) (lf 16443547813) (lf 3277113)) (node (node (lf 19193643030) (lf 950356289538883622) (lf 19193643030) (lf 19193643030)) (node (lf 1062970472097464516) (lf 1153049058962374692) (lf 1062970472097464516) (lf 1062970472097464516)) (lf 139104396091597) (lf 3408249)) (node (node (lf 133603213631667) (lf 140746615259144) (lf 133603213631667) (lf 133603213631667)) (node (lf 9003002018649834406036) (lf 1153051259730493502) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 68727329300565) (lf 109963645616186))) (node (node (node (lf 13355786375) (lf 131953878499386) (lf 13355786375) (lf 13355786375)) (node (lf 1564735) (lf 104464343220286) (lf 1564735) (lf 1564735)) (lf 2072797) (lf 3252619)) (node (node (lf 204823) (lf 9298276022413756923988) (lf 204823) (lf 204823)) (node (lf 57729259970569) (lf 140748898172970) (lf 57729259970569) (lf 57729259970569)) (lf 1908841) (lf 3260741)) (node (node (lf 127005875298439) (lf 1071972721200316458) (lf 127005875298439) (lf 127005875298439)) (node (lf 8781650092566125265038) (lf 7674674293757002055728) (lf 8781650092566125265038) (lf 8781650092566125265038)) (lf 131407344877774) (lf 123155503644696)) (node (node (lf 134152767963284) (lf 1062937482117349384) (lf 134152767963284) (lf 134152767963284)) (lf 1728663) (lf 8121147495) (lf 113263120072776))) (node (node (node (lf 109961364447364) (lf 9298113881832055013440) (lf 109961364447364) (lf 109961364447364)) (node (lf 1581121) (lf 1062940781054885926) (lf 1581121) (lf 1581121)) (lf 9445746397716005126304) (lf 3277077)) (node (node (lf 101715631349911) (lf 116009617113100) (lf 101715631349911) (lf 101715631349911)) (node (lf 8560262142083443769540) (lf 140749837697080) (lf 8560262142083443769540) (lf 8560262142083443769540)) (lf 1117024664621465800) (lf 3391835)) (node (node (lf 15839133866) (lf 1098994319501459506) (lf 15839133866) (lf 15839133866)) (node (lf 7583965257) (lf 8707908134668730171440) (lf 7583965257) (lf 7583965257)) (lf 141303419363565) (lf 9150449835259330035736)) (node (node (lf 135801968418983) (lf 882780298319200264) (lf 135801968418983) (lf 135801968418983)) (lf 15101272277) (lf 141303956185305) (lf 131956428636256)))) (node (node (node (node (lf 1138821) (lf 9298077847537477845046) (lf 1138821) (lf 1138821)) (node (lf 136902151184567) (lf 9529950220) (lf 136902151184567) (lf 136902151184567)) (lf 1810635) (lf 14020088513050675216444)) (node (node (lf 5436219405) (lf 131954818023496) (lf 5436219405) (lf 5436219405)) (node (lf 1153027620231119008) (lf 140750240202814) (lf 1153027620231119008) (lf 1153027620231119008)) (lf 7315693605) (lf 3162411)) (node (node (lf 12550627475) (lf 17181597838) (lf 12550627475) (lf 12550627475)) (node (lf 51132458639373) (lf 1098992669026058320) (lf 51132458639373) (lf 51132458639373)) (lf 68727060930637) (lf 3342701)) (node (node (lf 16107700401) (lf 950373883738456132) (lf 16107700401) (lf 16107700401)) (node (lf 1728659) (lf 1044949469739221052) (lf 1728659) (lf 1728659)) (lf 9445818464107209818288) (lf 9298275989428408090648))) (node (node (node (lf 10000343173) (lf 9150485882748046737466) (lf 10000343173) (lf 10000343173)) (node (lf 138001528610987) (lf 936845484885409804) (lf 138001528610987) (lf 138001528610987)) (lf 6241820749) (lf 141303956250849)) (node (node (lf 10268876947) (lf 9298113889528636407886) (lf 10268876947) (lf 10268876947)) (node (lf 1026937276696404100) (lf 936838893184614436) (lf 1026937276696404100) (lf 1026937276696404100)) (lf 7449944167) (lf 3244349)) (node (node (lf 15101075617) (lf 950367284655325222) (lf 15101075617) (lf 15101075617)) (node (lf 1504262754050629706) (lf 1153025969352065062) (lf 1504262754050629706) (lf 1504262754050629706)) (lf 15906676941) (lf 3187075)) (node (node (lf 16443187379) (lf 828740405889007624) (lf 16443187379) (lf 16443187379)) (node (lf 680007) (lf 8707908152260916215888) (lf 680007) (lf 680007)) (lf 16712114419) (lf 131953878499386))) (node (node (node (lf 11208417415) (lf 8265042170506912530496) (lf 11208417415) (lf 11208417415)) (node (lf 532543) (lf 792723703900536868) (lf 532543) (lf 532543)) (lf 1585320401323098192) (lf 3350935)) (node (node (lf 450583) (lf 9298276029010826690656) (lf 450583) (lf 450583)) (node (lf 99135754527527676485877768) (lf 855780696961564720) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (lf 13282160193960349040712) (lf 3424585)) (node (node (lf 126456052375686) (lf 950360688256548912) (lf 126456052375686) (lf 126456052375686)) (node (lf 5436465229) (lf 855780690384879664) (lf 5436465229) (lf 5436465229)) (lf 62129856946225) (lf 6863008534118911098904)) (node (node (lf 34638441930791) (lf 7674593206973476683784) (lf 34638441930791) (lf 34638441930791)) (lf 2023575) (lf 16712130743) (lf 138551887888456))) (node (node (node (lf 11476787339) (lf 131954281152576) (lf 11476787339) (lf 11476787339)) (node (lf 35738222010417) (lf 96766553194544) (lf 35738222010417) (lf 35738222010417)) (lf 942183) (lf 3490073)) (node (node (lf 101715094446217) (lf 116010825220108) (lf 101715094446217) (lf 101715094446217)) (node (lf 8560262142083443769480) (lf 127554087092284) (lf 8560262142083443769480) (lf 8560262142083443769480)) (lf 7315742795) (lf 3408225)) (node (node (lf 4228259883) (lf 1071972722139840568) (lf 4228259883) (lf 4228259883)) (node (lf 132505178595533) (lf 1153051258790969392) (lf 132505178595533) (lf 132505178595533)) (lf 132507192074449) (lf 109961363914776)) (node (node (lf 9076653869361651925158) (lf 7231979435594699227144) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 15101272265) (lf 9445854497302812360888) (lf 1966192)))) (node (node (node (node (lf 1204363) (lf 116560447045686) (lf 1204363) (lf 1204363)) (node (lf 16711622809) (lf 17181032460) (lf 16711622809) (lf 16711622809)) (lf 2056415) (lf 141304224653533)) (node (node (lf 1204243) (lf 113263388508236) (lf 1204243) (lf 1204243)) (node (lf 46734412161093) (lf 140751448162384) (lf 46734412161093) (lf 46734412161093)) (lf 15906709733) (lf 3359023)) (node (node (lf 10738679956) (lf 116010826072120) (lf 10738679956) (lf 10738679956)) (node (lf 130305886871749) (lf 140753058922600) (lf 130305886871749) (lf 130305886871749)) (lf 13429788193594314358860) (lf 3457393)) (node (node (lf 1378164161762451474) (lf 1062965524495695952) (lf 1378164161762451474) (lf 1378164161762451474)) (node (lf 102762974726248130400632900) (lf 140753461166140) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 7852679219) (lf 105565330604086))) (node (node (node (lf 13221666949) (lf 7822347331036307374138) (lf 13221666949) (lf 13221666949)) (node (lf 1126004372998078618) (lf 936853181466918924) (lf 1126004372998078618) (lf 1126004372998078618)) (lf 15101305037) (lf 1157563659344281824)) (node (node (lf 10268876933) (lf 9150666037728258162766) (lf 10268876933) (lf 10268876933)) (node (lf 15503794375) (lf 855775199403425830) (lf 15503794375) (lf 15503794375)) (lf 16577798375) (lf 3408193)) (node (node (lf 19596091396) (lf 950357389318963242) (lf 19596091396) (lf 19596091396)) (node (lf 131405666967695) (lf 1153019372550635562) (lf 131405666967695) (lf 131405666967695)) (lf 7584211023) (lf 3416479)) (node (node (lf 12416491669) (lf 1044913188003184648) (lf 12416491669) (lf 12416491669)) (node (lf 974871) (lf 1153051260938453072) (lf 974871) (lf 974871)) (lf 16980582645) (lf 109964048269376))) (node (node (node (lf 1677795335) (lf 7822338327135587500096) (lf 1677795335) (lf 1677795335)) (node (lf 516151) (lf 1044925283033743396) (lf 516151) (lf 516151)) (lf 193520556769360) (lf 3244301)) (node (node (lf 12282159251) (lf 136355548954736) (lf 12282159251) (lf 12282159251)) (node (lf 119311039013061) (lf 1071953479075741744) (lf 119311039013061) (lf 119311039013061)) (lf 136905372803301) (lf 3457359)) (node (node (lf 15772115115) (lf 1004417077924724784) (lf 15772115115) (lf 15772115115)) (node (lf 53331750395977) (lf 1153025970023153712) (lf 53331750395977) (lf 53331750395977)) (lf 62129722695761) (lf 100065759117336)) (node (node (lf 101717107957927) (lf 8560081958509419560968) (lf 101717107957927) (lf 101717107957927)) (lf 8120901717) (lf 2039929) (lf 136353133035596))) (node (node (node (lf 909820593553129611) (lf 8855355999663247949896) (lf 909820593553129611) (lf 909820593553129611)) (node (lf 106115691389105) (lf 1062946278613024816) (lf 106115691389105) (lf 106115691389105)) (lf 1925349) (lf 3440927)) (node (node (lf 6789122479188201341064) (lf 127557509644300) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 13893214411) (lf 882809991307231294) (lf 13893214411) (lf 13893214411)) (lf 7181262891) (lf 3514795)) (node (node (lf 7449600049) (lf 122608297689148) (lf 7449600049) (lf 7449600049)) (node (lf 123709085556937) (lf 7674701316454277955634) (lf 123709085556937) (lf 123709085556937)) (lf 132507191877809) (lf 9150512885654113337368)) (node (node (lf 9076653868811560468630) (lf 7674728314962298044424) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 14564270233) (lf 9445854496202495295672) (lf 7084387493895012302902)))) (node (node (node (node (lf 1409359877) (lf 131953610063926) (lf 1409359877) (lf 1409359877)) (node (lf 34638710399019) (lf 101165807632396) (lf 34638710399019) (lf 34638710399019)) (lf 1728667) (lf 1139548161054703836)) (node (node (lf 12013707411) (lf 8855446073854818779212) (lf 12013707411) (lf 12013707411)) (node (lf 11953940565911115702276) (lf 140753327210604) (lf 11953940565911115702276) (lf 11953940565911115702276)) (lf 16443613413) (lf 3424567)) (node (node (lf 14765260948) (lf 17181696160) (lf 14765260948) (lf 14765260948)) (node (lf 8707854109071898132676) (lf 140753864228980) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 15906726093) (lf 3228021)) (node (node (lf 16308953267) (lf 140753327775852) (lf 16308953267) (lf 16308953267)) (node (lf 134704738771141) (lf 8560226103384309628990) (lf 134704738771141) (lf 134704738771141)) (lf 16846315699) (lf 136351656640566))) (node (node (node (lf 2617319431) (lf 116560715481146) (lf 2617319431) (lf 2617319431)) (node (lf 173727132655674) (lf 140753058463756) (lf 173727132655674) (lf 173727132655674)) (lf 16980353237) (lf 1157561459784024256)) (node (node (lf 1220741) (lf 9150593983432754987092) (lf 1220741) (lf 1220741)) (node (lf 1035941177416278150) (lf 801734202898137130) (lf 1035941177416278150) (lf 1035941177416278150)) (lf 16040911015) (lf 3547567)) (node (node (lf 1351813) (lf 950367284923760682) (lf 1351813) (lf 1351813)) (node (lf 131405532684431) (lf 1153025969620500522) (lf 131405532684431) (lf 131405532684431)) (lf 131957436268774) (lf 102264782405656)) (node (node (lf 101167016476820) (lf 87970057519112) (lf 101167016476820) (lf 101167016476820)) (node (lf 2023641) (lf 1153055660595642472) (lf 2023641) (lf 2023641)) (lf 16980549845) (lf 136352327729216))) (node (node (node (lf 83572078723204) (lf 8265069192104676802624) (lf 83572078723204) (lf 83572078723204)) (node (lf 105565935583414) (lf 792724803412164646) (lf 105565935583414) (lf 105565935583414)) (lf 141302345375905) (lf 3457297)) (node (node (lf 10330573011789929414664) (lf 950357387037261832) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 119310502109321) (lf 936846589766008882) (lf 119310502109321) (lf 119310502109321)) (lf 9150666052579048063176) (lf 3490133)) (node (node (lf 15906250923) (lf 950360688390766642) (lf 15906250923) (lf 15906250923)) (node (lf 6510223437) (lf 8560226095687728234544) (lf 6510223437) (lf 6510223437)) (lf 111225344864161882050265136) (lf 9150422813661565763608)) (node (node (lf 105015642841255) (lf 8560090965708674318344) (lf 105015642841255) (lf 105015642841255)) (lf 6510288921) (lf 13872496543863466033208) (lf 136353267253326))) (node (node (node (lf 9597698182) (lf 113263120072776) (lf 9597698182) (lf 9597698182)) (node (lf 141300197744817) (lf 101164599705656) (lf 141300197744817) (lf 141300197744817)) (lf 1990891) (lf 3178789)) (node (node (lf 7969822190145161560200) (lf 116009886400554) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 13893197963) (lf 1071961175657136190) (lf 13893197963) (lf 13893197963)) (lf 15906726059) (lf 3211625)) (node (node (lf 7449600039) (lf 129756532932668) (lf 7449600039) (lf 7449600039)) (node (lf 1008921229322191048) (lf 8707800052675719594040) (lf 1008921229322191048) (lf 1008921229322191048)) (lf 141303419347121) (lf 9150539907251877609496)) (node (node (lf 66524279136281) (lf 9002947931467330224136) (lf 66524279136281) (lf 66524279136281)) (lf 680011) (lf 16980599019) (lf 102266795671606))))) (node (node (node (node (node (lf 155659) (lf 105565330604086) (lf 155659) (lf 155659)) (node (lf 12416639129) (lf 10738581516) (lf 12416639129) (lf 12416639129)) (lf 12765696388744587329562) (lf 2072701)) (node (node (lf 113259295359110) (lf 9298167929425630068808) (lf 113259295359110) (lf 113259295359110)) (node (lf 141300197630113) (lf 127552879132732) (lf 141300197630113) (lf 141300197630113)) (lf 7047258149) (lf 3326245)) (node (node (lf 1269907) (lf 122608298344510) (lf 1269907) (lf 1269907)) (node (lf 59928820162629) (lf 1044949473497514064) (lf 59928820162629) (lf 59928820162629)) (lf 9224444023324234301610) (lf 3244397)) (node (node (lf 925745) (lf 950373883335802942) (lf 925745) (lf 925745)) (node (lf 696403) (lf 936856480001851452) (lf 696403) (lf 696403)) (lf 9445818464107210014928) (lf 9150666008041444212760))) (node (node (node (lf 2483200005) (lf 9298023806540972556346) (lf 2483200005) (lf 2483200005)) (node (lf 94905178124558541550665754) (lf 134151156957196) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 6510321749) (lf 141304224686305)) (node (node (lf 1243006692703223812) (lf 9298276018015710412876) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 1026937276964864197) (lf 828752502127525924) (lf 1026937276964864197) (lf 1026937276964864197)) (lf 15369543845) (lf 3359035)) (node (node (lf 157234323734550) (lf 950357389050527782) (lf 157234323734550) (lf 157234323734550)) (node (lf 1062970472298815684) (lf 7674638259462424887334) (lf 1062970472298815684) (lf 1062970472298815684)) (lf 16980517101) (lf 3424633)) (node (node (lf 1089973376620322962) (lf 87970460794888) (lf 1089973376620322962) (lf 1089973376620322962)) (node (lf 9003002017000365523092) (lf 1153052359242137662) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 13724936103172250681444) (lf 113262180548666))) (node (node (node (lf 10134610055) (lf 9298276008120105762874) (lf 10134610055) (lf 10134610055)) (node (lf 4362592315) (lf 114359947870288) (lf 4362592315) (lf 4362592315)) (lf 1843423) (lf 3260675)) (node (node (lf 3691192343) (lf 136353669906516) (lf 3691192343) (lf 3691192343)) (node (lf 57729796874249) (lf 801737501433020464) (lf 57729796874249) (lf 57729796874249)) (lf 62129454227529) (lf 3293509)) (node (node (lf 12215181446) (lf 1098994318964588586) (lf 12215181446) (lf 12215181446)) (node (lf 8781650092016033906830) (lf 8707691961886615994416) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 1974385) (lf 136349643374616)) (node (node (lf 1499191) (lf 1098966279136378888) (lf 1499191) (lf 1499191)) (lf 2023647) (lf 8121147447) (lf 116561655005256))) (node (node (node (lf 1138699) (lf 116561118134336) (lf 1138699) (lf 1138699)) (node (lf 35738356260921) (lf 1098969578073915430) (lf 35738356260921) (lf 35738356260921)) (lf 9445746397715736690848) (lf 3375385)) (node (node (lf 88520954912905) (lf 116009885581324) (lf 88520954912905) (lf 88520954912905)) (node (lf 7969930299079227113608) (lf 104464342564924) (lf 7969930299079227113608) (lf 7969930299079227113608)) (lf 1117024664621449416) (lf 3440987)) (node (node (lf 15839084708) (lf 116010825252920) (lf 15839084708) (lf 15839084708)) (node (lf 7584096337) (lf 8781695110963702595632) (lf 7584096337) (lf 7584096337)) (lf 132507192107217) (lf 105563317338136)) (node (node (lf 105015642742935) (lf 936823494652952584) (lf 105015642742935) (lf 105015642742935)) (lf 14564368585) (lf 141303956185273) (lf 136354475212896)))) (node (node (node (node (lf 1204357) (lf 112162400469046) (lf 1204357) (lf 1204357)) (node (lf 136901614297241) (lf 104463134605324) (lf 136901614297241) (lf 136901614297241)) (lf 2056413) (lf 14020088513050138345532)) (node (node (lf 5436219401) (lf 9298276015816687157320) (lf 5436219401) (lf 5436219401)) (node (lf 1153027620231053472) (lf 1044949472289554512) (lf 1153027620231053472) (lf 1153027620231053472)) (lf 7852564549) (lf 3244331)) (node (node (lf 12550627467) (lf 17181696142) (lf 12550627467) (lf 12550627467)) (node (lf 59928551661581) (lf 140751448309840) (lf 59928551661581) (lf 59928551661581)) (lf 13429788193594314408036) (lf 3162479)) (node (node (lf 1466419) (lf 1044951125180874820) (lf 1466419) (lf 1466419)) (node (lf 1744981) (lf 140751447654460) (lf 1744981) (lf 1744981)) (lf 9445818464106941382832) (lf 136349643374616))) (node (node (node (lf 11074084997) (lf 109963645616186) (lf 11074084997) (lf 11074084997)) (node (lf 138001260109995) (lf 140749299908620) (lf 138001260109995) (lf 138001260109995)) (lf 8389369941) (lf 141303956250817)) (node (node (lf 10268876947) (lf 116562057658446) (lf 10268876947) (lf 10268876947)) (node (lf 1026937276964839556) (lf 140748495519780) (lf 1026937276964839556) (lf 1026937276964839556)) (lf 7047274535) (lf 3277117)) (node (node (lf 123708011454617) (lf 950373881725190182) (lf 123708011454617) (lf 123708011454617)) (node (lf 1504262754050629702) (lf 1153052357631524902) (lf 1504262754050629702) (lf 1504262754050629702)) (lf 16980484301) (lf 3219847)) (node (node (lf 12013838485) (lf 78074452869128) (lf 12013838485) (lf 12013838485)) (node (lf 679959) (lf 8781695128555888640080) (lf 679959) (lf 679959)) (lf 16980549875) (lf 136351925076026))) (node (node (node (lf 13356032135) (lf 8855337980866691924032) (lf 13356032135) (lf 13356032135)) (node (lf 4228341815) (lf 828752500919566372) (lf 4228341815) (lf 4228341815)) (lf 1585320401323098192) (lf 3514795)) (node (node (lf 10268893331) (lf 136354475212896) (lf 10268893331) (lf 10268893331)) (node (lf 99135754527527676485861384) (lf 936845490254381104) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (lf 13282196222757368004680) (lf 3391821)) (node (node (lf 1400875) (lf 116010288382000) (lf 1400875) (lf 1400875)) (node (lf 5436465225) (lf 936845484885508144) (lf 5436465225) (lf 5436465225)) (lf 62129856913489) (lf 7600878297068635340824)) (node (node (lf 93696104730989123407855638) (lf 7674611221371986198536) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (lf 9076798002143725928598) (lf 16577880247) (lf 1638472))) (node (node (node (lf 13624270987) (lf 136352327729216) (lf 13624270987) (lf 13624270987)) (node (lf 1441187619047702584) (lf 882802293517877296) (lf 1441187619047702584) (lf 1441187619047702584)) (lf 942187) (lf 3522841)) (node (node (lf 119307280490633) (lf 14160461836) (lf 119307280490633) (lf 119307280490633)) (node (lf 8560262142083443753096) (lf 129753110380604) (lf 8560262142083443753096) (lf 8560262142083443753096)) (lf 7315742763) (lf 3440993)) (node (node (lf 7449485355) (lf 1098994319904112696) (lf 7449485355) (lf 7449485355)) (node (lf 123709085573321) (lf 1153052358302613552) (lf 123709085573321) (lf 123709085573321)) (lf 132507192074417) (lf 8855355973274968883224)) (node (node (lf 9076653869361651925142) (lf 7674701293364533772296) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 16711950553) (lf 9445854497302812229816) (lf 138555109113976)))) (node (node (node (node (lf 80273610948740) (lf 9298167919530025418806) (lf 80273610948740) (lf 80273610948740)) (node (lf 1116998273120780440) (lf 90170691190796) (lf 1116998273120780440) (lf 1116998273120780440)) (lf 1826971) (lf 1153060609606975724)) (node (node (lf 3422724115) (lf 8265096220299510841420) (lf 3422724115) (lf 3422724115)) (node (lf 46734412128261) (lf 1062977064938602600) (lf 46734412128261) (lf 46734412128261)) (lf 16443580645) (lf 3162419)) (node (node (lf 120957017735316) (lf 14161281084) (lf 120957017735316) (lf 120957017735316)) (node (lf 121510062301381) (lf 1071986464424575084) (lf 121510062301381) (lf 121510062301381)) (lf 132507057873101) (lf 3482023)) (node (node (lf 1378164162030886930) (lf 140751650029648) (lf 1378164162030886930) (lf 1378164162030886930)) (node (lf 102762089264516544363790356) (lf 7674728344649111994430) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 16577896691) (lf 112162400469046))) (node (node (node (lf 13221798021) (lf 9298086856935755857978) (lf 13221798021) (lf 13221798021)) (node (lf 1126004372998013082) (lf 140750239547404) (lf 1126004372998013082) (lf 1126004372998013082)) (lf 16980386013) (lf 1157563659344281792)) (node (node (lf 1253525) (lf 9298276019115222040654) (lf 1253525) (lf 1253525)) (node (lf 13490512007) (lf 1062940782262845478) (lf 13490512007) (lf 13490512007)) (lf 15638257863) (lf 3440961)) (node (node (lf 19596607525) (lf 950360687853895722) (lf 19596607525) (lf 19596607525)) (node (lf 131405532717255) (lf 7010591503803715354666) (lf 131405532717255) (lf 131405532717255)) (lf 13503521126143666995278) (lf 3506557)) (node (node (lf 16443187365) (lf 140747018928136) (lf 16443187365) (lf 16443187365)) (node (lf 12618104419557378146326) (lf 8781713156148537688168) (lf 12618104419557378146326) (lf 12618104419557378146326)) (lf 16712114405) (lf 112163071557696))) (node (node (node (lf 4899151881) (lf 8265060184905422045248) (lf 4899151881) (lf 4899151881)) (node (lf 106115691405495) (lf 1062939681543258148) (lf 106115691405495) (lf 106115691405495)) (lf 141302345441489) (lf 3293453)) (node (node (lf 12282159239) (lf 138554572243056) (lf 12282159239) (lf 12282159239)) (node (lf 128107132035269) (lf 140749300826160) (lf 128107132035269) (lf 128107132035269)) (lf 132506789388489) (lf 3490127)) (node (node (lf 15771984011) (lf 1062965522348212272) (lf 15771984011) (lf 15771984011)) (node (lf 62127843418185) (lf 7674728336952530599984) (lf 62127843418185) (lf 62127843418185)) (lf 62129722695729) (lf 7600896311467144855576)) (node (node (lf 135802505339063) (lf 1153018270757289992) (lf 135802505339063) (lf 135802505339063)) (lf 5973385241) (lf 66528440295481) (lf 138552156323916))) (node (node (node (lf 5167489035) (lf 9298077857433082495048) (lf 5167489035) (lf 5167489035)) (node (lf 106115691389089) (lf 1071953477867782192) (lf 106115691389089) (lf 106115691389089)) (lf 1990885) (lf 3473695)) (node (node (lf 7969822190145161576596) (lf 129756532932620) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 15772262603) (lf 936853186835775550) (lf 15772262603) (lf 15772262603)) (lf 16040960235) (lf 3539297)) (node (node (lf 4228210727) (lf 116011630624828) (lf 4228210727) (lf 4228210727)) (node (lf 132505178579145) (lf 1153025970157371442) (lf 132505178579145) (lf 132505178579145)) (lf 141303419347177) (lf 9298086838244058185752)) (node (node (lf 1515577) (lf 8560226073697495678984) (lf 1515577) (lf 1515577)) (lf 16711884953) (lf 2056315) (lf 7822257256844736544822)))) (node (node (node (node (lf 2483101701) (lf 9298276005921082507318) (lf 2483101701) (lf 2483101701)) (node (lf 33539064487979) (lf 10737909772) (lf 33539064487979) (lf 33539064487979)) (lf 2056395) (lf 1153060609204256988)) (node (node (lf 12013723795) (lf 9298167931624653324364) (lf 12013723795) (lf 12013723795)) (node (lf 117111747322053) (lf 140753461428334) (lf 117111747322053) (lf 117111747322053)) (lf 15906676933) (lf 3506487)) (node (node (lf 19193348118) (lf 950352990869733412) (lf 19193348118) (lf 19193348118)) (node (lf 990906280989769924) (lf 7674638258362913259556) (lf 990906280989769924) (lf 990906280989769924)) (lf 139104396091621) (lf 3277173)) (node (node (lf 12550824083) (lf 140753864646772) (lf 12550824083) (lf 12550824083)) (node (lf 134704470204565) (lf 8781587032269226901566) (lf 134704470204565) (lf 134704470204565)) (lf 9224480056519836713138) (lf 138550679928886))) (node (node (node (lf 9597689991) (lf 9150593969139103825978) (lf 9597689991) (lf 9597689991)) (node (lf 1423205656265465914) (lf 140753326931980) (lf 1423205656265465914) (lf 1423205656265465914)) (lf 1810645) (lf 9482761497348356702400)) (node (node (lf 14295408773) (lf 123159530176596) (lf 14295408773) (lf 14295408773)) (node (lf 1646665) (lf 93469226270762) (lf 1646665) (lf 1646665)) (lf 16577781927) (lf 3178821)) (node (node (lf 1876133) (lf 950373881993625642) (lf 1876133) (lf 1876133)) (node (lf 8781650092566125297862) (lf 7674647272159237783600) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 1080995317913796814) (lf 105563317338136)) (node (node (lf 134152768077988) (lf 855771899257929736) (lf 134152768077988) (lf 134152768077988)) (node (lf 1777815) (lf 1153052362329145452) (lf 1777815) (lf 1777815)) (lf 9298276040563618513108) (lf 138551351017536))) (node (node (node (lf 900803497552822404) (lf 8855365002464456196160) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 12886466746) (lf 828753600431194150) (lf 12886466746) (lf 12886466746)) (lf 9445746397716005191888) (lf 3522833)) (node (node (lf 10330573028832560988180) (lf 950373879711924232) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 128106595131529) (lf 140749435043890) (lf 128106595131529) (lf 128106595131529)) (lf 1117024664621465828) (lf 3539285)) (node (node (lf 15906201765) (lf 950363986925699122) (lf 15906201765) (lf 15906201765)) (node (lf 7583965261) (lf 8707800048277673082928) (lf 7583965261) (lf 7583965261)) (lf 13577312605488510795824) (lf 9297996766251510611992)) (node (node (lf 105015642841239) (lf 7010591485112017682440) (lf 105015642841239) (lf 105015642841239)) (lf 8120901705) (lf 13872496543862660726840) (lf 1687630))) (node (node (node (lf 113259295359110) (lf 9150539933640156676168) (lf 113259295359110) (lf 113259295359110)) (node (lf 141300197744801) (lf 855785093800116280) (lf 141300197744801) (lf 141300197744801)) (lf 133056612319460) (lf 3195173)) (node (node (lf 1269787) (lf 116010289053744) (lf 1269787) (lf 1269787)) (node (lf 1053955576194228362) (lf 1098982773421408318) (lf 1053955576194228362) (lf 1053955576194228362)) (lf 16846282987) (lf 3228009)) (node (node (lf 1360147563826987046) (lf 130856044576828) (lf 1360147563826987046) (lf 1360147563826987046)) (node (lf 1080987069898670284) (lf 8781587028970692018232) (lf 1080987069898670284) (lf 1080987069898670284)) (lf 132507057660081) (lf 9298113859841822457880)) (node (node (lf 66524816023577) (lf 1153035862943596552) (lf 66524816023577) (lf 66524816023577)) (lf 679963) (lf 16980598971) (lf 7379562420672666271798))))))
set_option maxRecDepth 524288 in
private def p20922 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x4ec33e872d0d1230dc34187110e3e1a043908707013a06cc4fe8609187230ec4f7814d139a12440e386430a8627ec00b84b10076050a321c1570c85124604e88df11c2069c5f485930b3a01cc03885a7084a17544ff84450872124413e863e829b07740d38be908f600440a64c3b8c12096c4e5848d004607544f0813b0d021c843568267048530e612d89cb091a003401a89f5061e144c2748158986f096c4e5848d004607544f0813b0d021c843568219045227bc133823c8d8f1ba43634c35985219f2619c6810e421ab41204c2d82ee05f44e7854313f51c6e2a4871a8923096c4e58491185907560ea81ab1372279c0d689fd04b6272c248802702761a04390870713fe30cc616c5470ae615f46164c3383aa27fc141818c98630adc00b4c2d93f627e4304871a83ab05c40ea8c2b9856051a346c9fb02f627ba0b8c9d3139a139c0b98171136627ec4f7806d0d192f0e12d89cb0046268a38dc4eb0a1d1c3634087210d5a08f2384c5470a611c0e2a384de8dff158c27046c3804617d6243813a8a0300d428045ed8bda0ef42fa46978e421bfa337c10f021a005a330c9b3097a1946024814c8c8b12cc27b85630a79190623e853c8c3f1c84356446b86360c54212425b827a096a1c9c661053b1cb434b427981c21944337425b93fe11ac4fe829d13c2096c2ca827884b70a744f0825b04f306a44ed425b93ce187c4dc829d13c2025c1c986410d2e065c0ca82190436071c4f7827904b5122620f8322872711ac4fe89e70c8a27e430484890c3e26e4381871b0b520e3c1c989f5094e0abc18086c28d8b0c04362461f853a06d44f046178c2e103c30f46c5871e0e4c329c2af13e9192602583ce853b0a74322c15f0e19145602783ce853b0a7401b865313a6279c136846b13fa27e4304813f0912145418082af181e0e3c1f38645035e276c2ca8c2d0b51191646f8c0a8a2b194c4e989e704da11ac4fe89f90c1204fc24482430d5a1abc32286490e3a1c24289851508de30c2361c46b13fa279c4fc86090912194c4e985130a2a13a42a38557178627dc259853c853b194c4e989e704da11ac4fe89f90c1204fc24489a313ea0094187829d137206bc4ed85950d860a6415f86c50c921c2428a85470aae2f0c4fb84b309c11b164fa89a313f20c3c23589fd0ca6274c4f3826d0c120a744dc81af13b60c84357823f043627bc4e089ff04fe1eda361c46b13fa279c4fc86090912194c4e986c30d8a191432487070e3e1454618c5a70a8e155c5e185d513ee30be25984de853b0c3c012860909120e4c121829d180e1ab2616c71d0c8a1ab4121446b88d6279a331c049029511ae386846b043230b44e686631856052a616c65313a605cc613c9fb1366305e03685428cc711e4321c15900da26ca265c1470292004423c815888d71c344d18653094a057c61389d3037606dc0d889b913c2276c010826d012e08f435486ab0d5a190432186450d2e1bf43318c17032e029c0e381cb08d611b40fe89cd0996052425c89f68e1b194c273870d185701244d9470d939e194c4e984e702de052c25e89fa8c9b19343864c298e5a1a225fec069061e2ff40a84c2793f2274c2a38557178627dc4ff84b30bc6137a612c5470a79308e2988c2189f213ec2124c1f89ee14f260ec9cf13a6139c0b681dd13dd306e23f8017028a11fc00b85d101ae07ca60cc6a90479305e04b81908d37192434d4c15821608d2609c3270d511a8634b872d0d41303e01b84a705552ffe01b84a705591a361148542864f1cb43464321864e1034190468f97c6046a329cbff13ea129c0b089f913ce268c0ad89cf027a01a4277868f1372194c4ed81b113fa12244fe86091372008403484ef11be303c2898c1180f61c2c32bc6e90cad303e18082ab055e30361f38c0b887e0e92329c02100d2087c04b81510d1a1904329866100f602a4180838f055d1a3e27781b5035e06ec4f089db13fa087c24486090b2a0544346868f0c821914354871b0d3208fc2d381fb03252ffe4d1815b139e01a40b089f909de279c245830f004a302c4ed821f02a22ffc3464c0b804a06bc0d889b913fa0e4c03d829d18131954603c7210d852ffe3208bfe980b01a403d4c038e0e3006390868097ff194c03d46f98c8a1be42384bfd8a221a34396870297f710cc1f2846097f3196c042c7390ce1020e041801101092fde0fd81ff0e752fd60368bf389fa05625f8c2730e4e1ca435b44e7939a274c0b589ce89cb139c23984e497df16140c64bed888e0e241f283ce97d7111c1b582f506812f662248bd885b70b6c16983ce8a7f140c29f4be98452069c23e815897cf08e4177c6030c0211fa174c2ef07760ba2280c39f09460aba27fc50109fe10925f2c3f501f12f8e0838109002d03ee1fa80fa97c31bb45efc7350db51b5e17e83468c9f193c36b4bdd88920acc17a836906812f6e223836f17b30acc1a24bd7888e0dd421a845e97ab17fc30e4bd385ea0c722a1c50302b115062a184790a812f46222811c979f0f8c06281ff024a0384119c6710e72199a07ec20f07ee03ea07ac0fd077e03d2118c233084608c25a1c1831685146e28d852b08fd2f361f181fd0bb92f2e1258bc497930f442138450978f10a41ae8452978b03340904bc393f627e42a689d297830d9c1ee8454889b10a41ae83dd0899) (ReplayFast.packedGroup 6 0x1c1232ec7170cb90ede39483b68dcb1ca439346478e6a191a367c7350d9d1b8639c86e08d4f1ce435346958e721a52358c6b10e011b2635886c88d4b1c4435246658e221992371c72d0e1d11c637d8470880f1b9c20346e18dc6101a323c6e5080d0ede37083b68013191c0044c8d895e050a1d0c3e708760e825e6c5c7179931b60958c6c8c3f0e2430f4c59888e316236bc4490dad167e1c5859e81430e340504465888e1192231c44708c51186223846088bf111c22f43a787120e9a1d1c38907450d06224834088cf111c233434388920d0a19fc449067d0d162248344868f11241a349db801e276a07ec0d301f91cde1f6873697af0fb45eb4c8b801a01fa1d2c3e9087e0e2406083a499130ad41e74c87852a0b2a642c11f1907100c19543a58b720e92640c2f5064509e613c86f698df10fc1c480c118dd1cde223843506ea118235ec6bd0e6d31262238c4898ff126c2704c7d81a603e262fc0c502412fa62fe85fb08fd1c8620884230c391b3639486cc8d331c8434c4bc38b9a16d45e145df8b8e177a374c3eb17d10e5e1c383968b670fa42d941d18d3a0742325c0090dd2192a5f4c5bd17d11bd606280de8dbb0e2421e8c5e8d7b1bd436e465f8d7a197a368c7390da11c562ff85b50c311ade33586b68b670e242d943a187120e822f1c3890bc51bce38b87148bdf0efc1e685ee8b6716cc3794be9871210f45f446bb8d7609ca5ecc37117b1198612480c504de19843624c278306309c1384c7b8d961ad20f6c3e303d9030e39285dc8167030c05941ef87960f240f74c7985ea109263bc5ff13c131861c4843f18c107b606f81750bb907ae0f583cd03d9313e62785da98eb02e406983eb01ed31ce2078411046931c61c385a3073131be2de83a498db0fc4626c0d3040e3132635c12118d319841394c67866a020a632c199040e0702392cbdf0e4930361c48c0c98571c942ee4671849619c46154c0b8712302a631c38918c302e462fc3eb07491c7e223837b07da117a338c67104761c7a35dc6bd0d751b5638b86d498bb015c0704c5b8b7a10f430c4c598c5610dc2314c5784ae0a2262ac38b0849314e25c84e098a317ec30c4c4f87620b32626c0b701ed312e2e685ee989310d41bc845e988f015c06e49fb87b20d8c22746f3887a0e9235cc6b30d721ce437a86710de627ec0904c458e660314621c6f7024219ee35e867a8d3b1ca434e4c418dde19ae394866a987f172c2e4847e816702cc00b4c3d888a30ee2ff861898730fec228471d8e421c724dcc0c704a226e24e6c105089e1bac39c80c504a627324e7c9cf0ce126e61ee810500cb019409046798cf226e41384c37871210ec1d24c2d87120e921d0c29f074130ae06686c4984f1ae43408122983b2b8c1368acc97f70e241d04bed8dea1bca5f4c0b907492f0e10485ee80cb08cc06f406380c6002c03249fd886e186237fc4b3092a1bfa4fdc3ab08a127e62d685b708fd27de0cc823093eb17e411d860c93c3066411a49cf8e721baa4e6c6710241272e0958439022d1a361eb83870d1926e637a86b893470fcc26d85f28c63111c1f7863091c31104292861a91bf066410481ee8c6304b4318473387ba114238fc7390d6609ba056c0b5015a005a36dc2b305d91b2e39a87328d8b092408281208c6310e431884628d5f1b6c39a86ca8d1b0e6406f86db0e6a19a2344c19903dd1a0637a86788cdb1bcc37a872a8cc319c439c86b28ca7111c5fd4643805604e230fc3e7087e0e8a2f1c43b053e0e8a2d4c1ff07c6038225fc4c1097e0f3a273c5030a7905d639586f50cd905c624a84de801f003c0b8817513de077461541d58092051a0bac00f13a605d40b689ce82ef012403e417582ee003c4e98175184d05de0ea89e1001e274c10c84e713de09ac4f3870d02ed139e00789d30452273c273816f13f5139e00784e7183a1982038c0710849124630f8680873b0fcc1e7415789ee059a007c00f139e055c4e689b30092052c0a384bd03ba1a3216dc4b90cc505de12d82db1395055e00789cf02ae05dc4f742db978604d20abc00f139e05e44fd809513fd053603e8047079d02a638886ae812b15cc13e818c80cf07740a4400f83aa096c4e5815d13ce27e44d1848d004604ec34086830e421c443838665186e05344dc806702ae069c00a800f012a07140ac8543015211d427489fb071e0b6c28985110c0e15242df89ff0bc627da16dc301061e194a033c25b13961234011813b0d061c4438f86810e42195423b847d0b2616640ac89fd001a019c30485a90d8a01ea0abc9a304b6272c0ae89f9091a008c0ea813b0d021c8432a88df11c20b6c006806702ae01ec0e28301061e27d425182af055611fc1ce85d1056a0bb41e784b90966077c4e689fb02fa27ba16dc1c71346279c0ea89e104b6272c0ae89f9091a008c09d867d0e5a1a2433f872f0d4605642a1847508f213a44fd82db0c0e18244fe89ff092227bc1338c2d139a078c0f281d513c208042ea89c10b7e0a1c31c8bed0b57013c0a54491838e07744e684b1028600ec03e89b285b7096c4e5848d004607544f089e702761a0c388871f0d021c84356870711be238412185130a1e1c6c13389ff06020c3c2a389f713de27d40ef81e105b60a9c26e838f0baa178c2d589fc829b096c4e5815d13f212344d1802313ce)) (q (ReplayFast.packedGroup 6 0x32561ed8c949b7b1ef43dc85a30f7d36ee0d782349b73141c23f4db7897205226dac261046936ce0828c5e9b6306641304daf8d5a1a640c94da9849a36966d2824d100d369e021805c9b1f09344144d8589d614424f0c417082a27824bac4b908fd2486021814a920f010c0a348fb8972052a471cda911c611240418d8f04fe23ea471c415082e241c11a81991b2a25d410c8da904ca238c204823d0d5a30046be8da71241241e6c98d85120d36b63868d7c9b5336a420b84090236111c6d5c0b7026136a620484170231369e0d7811a828b05140f84da584a220a26d1c47502b136860218d9f897a052a6cec03d0285366e16384cc810f01b40434d8f8892363a6ccc5511b2f12b42664d9584aa1e826c9c2530f6536460c586349b1f020c4874d718a8e35c26c6c51d08fd361e2818d8691c7112404188e28fb70d441b387da9b1706ec08d4d0387a2340a6c4c35108a9361e25e85449b0b11240414d83889236062a385409aff12f43314d7d804604d26bdc3f108c535e600f81389aef013c02483409aeb12346b98c030a21353e25684871a9e35ce01181389adf0b646074bfd82520452443c35117fa048a1abcd6f113e0d6c1ab88869ae313dc2984d6f86b60d8443b431d8a760ae419f42a588760bd41b68521054a0c72621c2df093200c41564b1787b211521efc3a90766310c22742c987be13241644b138062126416f82aa95ab2c5c56a8557162535b60c5853c9ad702e41d144dd857e13726b4c1c5013a069a6b3c0e700b9359610f8b3c99270f446494d1987a234626b1c36b08bd04be0978c589ac310cc1f284628edf0d741b3876e9abf0f741b1805708aa31046564d5d8dd62f022f1c43f17f507b61f383a10bc6168405181ec87fb19dc36a867505620edc1fe832a9ab70f8c06f417587c605d26acc10b023107b62e381ec9aaf103c20882369aab09dc56b4d5385fa005a08ec3e70bc5045608a8411023935465b180891475353e2668cff8d621a1a5e2ccff1789353631488e09a9714bc30d4d49866a0dfa196c2f30659351e293861a8ed30f541ef87689a4f10d46934d458a1a17e43074d4387da0dec2334b05852a2c126a0c10b022d33161588cc49a7f171c0614d3d9802195269dc16317ea05a269cc52702d134d61ed8d3480cb03140324d37806a0aba662c057198934d61ea83e30ef134ce21683989a6312dc25a83ce917b1df41ee88bc9a1f125c6874d2f826e124624882429a5b0a541cb4d2b86e61192694c15508fd030e1ea85a3085e030a0f6c0c703d9349e1bc84649a4b0fb42314d23858a2c124d3ca07134e02245214d2185660dc41764d1f8776117a647cc8f05c9347612b819918e5346e10685cd134534664e78d029a2f168c2ee4d15801a017a625c20d1895344e03680169a23095c1454d0f892a185a686c57f08bd342e206845e9a0f18a42da828b1a0e185a684c1b30235341e2bc85ec991f00c4157466d991e19b45e44d0585260c7a4d1c62f1345340e213844e9a030eec19f4cff939e2f2267ec10b023533ee22287158c4a1c5267cc187012533de0428ccc82eb015c264817499eb110c08d4cf384aa0492678cbc919df094408286eb010a2f12344c3bf077a095c3444ced84a6048a63bc10b04ae31da675c1ad046933a627b847e99cf056c118447188e21b1c14c4ce5801a110c3474ccb99960cb2671c11f01fe046a670c13b0d921a1a392c49f05550af615e83ce8bb71c942ed4cdf85260c92667cccf023d3376042812299b703440304cd985660cfa164c6e50d9a0b22200c50d08020c4266bc4210645335625182ac99a70ab424f832297a70db45e94cd1894e0aba667c3b306553336128810517890cbe197832d0766332e201811e9993107c30e40c381860e62663c5a107311af635e860a998b031406e8cc38cd61b4a660c439023132c61b88cb0859b0ac436986cd05991006200860a859f06e408b42cb847a0026054800881c30f842d083a705260b3c07082ca997f107c1924cbd8b6a17b265dc03f00bd32160628c8499731b5433b43b5876a177265bc031064132d6292848911c106762e7819d0b3d1c461f28710996711fc373c2fb0a720cfa2efc4eb0906133428886e70df905d665681750bbd1abe23d85be83370b3c357839481ab03540cd46d38cea1b4c642450b8a16182a070c3b30bb2038219dc4ff06760bfa2efc1fd0bbd32c6159834098df0f9c6374caf85f20c7a656c0c703fa0382655c2b10655313e2648c4e99530bdc212470f81ae1c3a653c3ef0c5a117a652c0850dd61142651c4270b462f245f0cbe1072932863758085023d1c661cb8bdf0dda113a327c64f0e31327e06085be993b14342af419b8336028264dc4a3055530ae17a833e8d1b0f5c2d1842f07321a345ef83b5185532661f78c978872118264ac4270b46324e2278be1073132461d38c0f0389003e007825b037d0b2616485da991f168c5e643b181c219ac64742c987620b222f0c4c90bc1323e377845497fb02143758454939b06640f54739806a0aaa39ac50906451cbe24c82a68e5b17342f8472985660b92393c5a10c151c6e06b8717808a0f3a388c43308bd1c3e06a80168e0b122c5fe470187ba2732321c4930c851bee241871a87330e1c1cc4395870e0e52360c72f0d811aae39786aa8cff1cbc33f46e78e5e) (q (ReplayFast.packedGroup 6 0x177217fc2370a0a0bfa733c1830121399617784249bef37dc3a54cab86b20bcc6554e5582163952731c8230b462052730c10b1cb9397e3138d4694932a7c549845d1491395e0858e569cbb030408d4e5b82a6059272cc0a30235395e0608e558872046a642c2b11909323e1b782b307da323c6fd4df79c9a1f022d4c0570562330c2d443ad85e60d346fb811f075a191c3394e538bf220a2728c5c703f61772727c75303f619c43ad4e15881e38526fac5a31be937360e2849d1b9918362d1860c9c9b07fc6f8c0c518d136c611c8db1046d32e6210811a8ccf092c6f8866698d3060c634432d8696049c65c832c9c97150c0398e298212109238dc4731c5102b6084841d0e3602b235ece030d79392601f807c8d7b1af472487ea99a300dc6684e498e9604b43f98c590c560fb403187cf00ae2722675c063139130ee08584450bfe373c142827719d630ea6b4cd69037d391e21f811a9c8b051c0a4804d097d390e06081149c8303046634b7f8a9a2dfa039c07302b1068e0d18c1a9c7b0ef41df81f09c2713ec24f84250c0614c235ece131c7a1af43f54e1f8872383e0968d588d7b387c21c812d0146356428687e31c1e1af25c0c3d518e12df62a38634968f2d1c5c0855316f938fe0c3809089f7127c27d85309c7b03047094e3789fa14c2714c4790a61387e71b80c11c5207dc05182051c3d1f1e02b87c69c531c040968633018238a458e85a30fc538de380812d1c6e1fb271dc609177138a62ea8607018206ec7148701087204b41808e3b03c2326c6ac8e3c9c3f387c06188c29c7b05640b34e3b83721c0471cc12d1c6f18cc71ac18b052138ce01f805c9c5311d423e85be9c3f171c40e4e13998e1faa707c5f90f65078623b869c83bf07840ef83ce874f10fc0db83a688ef11dc23e8530998f04b408a4c958b42324a380cc951c521c0464a8785019a028c0fe8d5b1c46199a64ac7010fda1fac66387550fda1c043f58cc71c1e325463b8790992b028c1ae8c9501821e02707ce1f198f0f6c21480a3089a1bb45ef8e131c6638d40608823102a331c7074e3598ee1fca719c44d0dda2f7c1ed84291c63028c63880c10fc538be0a982369c2738bc22686eb010a0f6c05186ef0cd61bd406281f70316385c214828b0c520d747094e2f889a1bb45ef83db0852028c63886eb010a0304710883c9c5b094c42043a7981a0e9a34ec49d0b7d07060fe85c70dca1a745e681cf0b42063c0e04e2b887e1092380c7eb0e0238a61ed8e278852389667984509c4702146e84cf3819a1bac0428cf29c43094c6d9488180ae2202380c7010fd9387e1ed842906ba38762278e1b8dd6021470c4e058a3211fa380ce051c360f6c21484510dd602143808e198ec2094c70c40d5820e0352380ce1b0f6610a43804e059c0a10fc67e84290eaa1ff4380c35d0e0138163d081151c0a0d7470d84290f021c0441e4e0586ba381270dc2571c213856211811a9c0b10a41ed84510dd6021470a8e05048a095c70cce010ec138160c582051c220a2c31487611c0a1e4270ac18b018a10a41ed84510dd602141028e151c32385c1454e1984fe18a47088e129c2b031421483db08a21bac0428e051c2a385e12281249c2b38443d94e138e02212a708c10b033231cc08d4e0f8c5230f2706c0c50249382e1fa8c4c9c13127c69b4de180860182181c6cb17be10c41ea85a3072a0c0c6f04be186aa0a545f0844e81c3015c0704e078146030463888c29c0b10c41ed8451070e328c2d18e0499cf081412b81990516339c0de4e058dda1b2c3758431020a17e437083038606182a1d3cc0f074d380e05b8bfc9c0304140914c91888a03042de8c909bff1bd46208732993b092c12487fc984f041411d8c268cc308ec330464f86be14d4196864f19390cb629a832c98f731ec1384dfd8016003403e4dfb87da0dbc36d4df995ce11745c14c69849a31a40924df785e6047c195ccb9065537be6f78b6c9bd337a45644df5849603145e68df38e4637c6042812498d704141248c6a9bdf2b4c22e8b5e9bdb2b2c6f5cb5108ba2d3a6f4cb4508ba2d2a1d1c43907ca0e8a6f3c30f16ad377605e81149937042408c419f97f60fac64d8ddc8143067c06780a09bcb03440284de388460462173c2ed05ce12641574de1870e10b432346bd87aa1af26efc1c5037a16640d34ddd8172302a6edcc951bb3028c08a4dd7887e042c08bc0c1022d37561f6836f08c130b621c8c2c9a5b0eec2304c2d87ca030461645e1885a34b219dc40d06750f661ec85e0984f09346134d67805a359a649c4271925374e2438136917b34d445e4d078426341a6e8c0cd19e5328e1e88ca2995b0f8c6564dbf894636fa6b1c4351ac5373e2228d588ed30f8c3b44689840a1a22657c443195d1c661e884270e3135ee0958d7a825f0fc40974d53868a0d0c15d8d52875f02142fc86c5020a0ebc370433b80de0cea6e6c1c5037a16642df4d4580ae33e21d1c0c10745307611d8d4484d3307413382691591372e3158d609b9318946e3c5b50c2d371631782909b870ef40f84d6b888a04625fdc43f1ad510ce1f2843317f51af62d186bc975f02dc08a4bad975a2d742a68bae845708ac2124dc1821617fc2124d6b87d635aa68ccd1902411af621786bd073132761af8c9c8e530dc43944dbf873e0ab26bdc4391af5) (ReplayFast.packedGroup 6 0x1b9437e8bcd0f41025e04b80c101c2042c7234097812e0d5c07083db0dea2f0437686ef17be1b945e68823101e205469980a31cd51bd61ab80e102160f6c2d0836717821bbc378866b0de6176c22285ff187630f45ea827f0a1208dc0af81c501461bd42ec81870ac1025e1ab80e10886025c73083db1cf21bbc372810b0dfa2f3470e88148dfb0f6c73c86070dd602146e88e62812f038466580968bef042c67a409786ce0d5c07083db08aa1bbc37285f7179a042c40a8097192517de1ed845506ae03842ed85ff0df9176e37580851ba2208a1abc0e1021604a41ed85d50896095c63b8d1d03321a241028635046a08c40f78ce7051617dc20f860102b6028c06081bf0b4216fc24e84a3092e0c941ab842b1cf21bb45ef86cb18e2182c286889a86af031422585db0dde19ac06e805305d60d5c649888081c304a40708ce30ede1cd2086c2930219338e5e08c4f8dd602146274cdf99da20ca627cced0f6520de676884a81c304a407083670e690386070883707b639e467186ea906f0f6c73c86ed17be1bac042842b014603046388cde81c303841b381290e6b0f6c70d845481c30f6c0708bc10dde1b341b386e5189e1bac0428735106e16f466f8c930146338e04280c50886338a73bc0851c19393e67a871988861c6241bcbc10dd602141b38e4f19be324c0518d048e6b2f0437586d1010a0d9c062889319da1cd441b4e658b7a393a38cc42106491bf62d083a188861bf2070c5a108861c6406083a11c9e0d9c5e086ef0d9a19ac07088929c9f0304682c4430dfa108c67a471997821bac0428d050fe61c6466fcced10791c66211841f06ce14bc67a84430146337c38c405187920142682c5a108861fcc37ec52f0c390e5e22180a31a0a0e5a360c4cd05321b0437e4e1d87b639e43768bdf0856025c6384dff887e3982665c4431cc1035605880d4989f015c627432f8a6a0cba39ac2f507b60d9c22a86f10de6110c1b48d470a66061c39a855e906f20dc29a8cca9adb110c2968169094e0c92676c10519d9351e17a836919b1343e17a84450a5e186c30b832306d237fa44cc4450a4a225617a836d064517f6224831d18a9147e22285ff1a8d113e44c85fd083e113c1a4835d06c6225443c831d19b22fa428f8d0f1ada1642227c10507b6113c3b984291c39113e1ed80c5089e047a44cc4451a8d113e04286eb089e340c21488989c9b107c19183771bff108c20f8c45023537d61ed81051bea0d443b980c5023e02143758d031133226444d4df586a210a422786eb010a1b441794dbf854a39926adc36d05ea0c7422482b30dce315429082a117a5315623f82ef18a9333e1fd844e85e70bcc6674cb9888632e26a0c44306920d441b188bb11260bd465cc29f063d316e65c831e9133030462d84231c8d176e22a835b0ee2226421387328733176c1cc4d1785720f3a66ecd3109bd334e24f82ae988b0c94613c0351b7d2f2e1b08454963b09243d947d18d7a1f42050c0af01412b9605180649597099c1358aca912f09a4573481384a21d42405c42102311de623f87538b6206723a8c42b18891d362158dfe88030f5468b410d88621002050c10d014119c6669831e8ccf374c61a8c8c8b5303fc08c42cf97f2024a014c0290fe506b60828249179233743754029975e00a208bc3db1cf21bac042824b019a0492053c183012500a601482cf022e06b42d48753014e375c3bc45a9818a07fc35e85a90ce2028c3338d5a8ce31af46eb8d41088637d444b45a99bae204c405868d088616a20d6c117005206b43aa80a70ea106b61ed8e790dde19ac3758085022e00a416782650baa07fc37a80a30ce218e45728dd71a82398c58e81ad04c231ca338c0c50496049208bc029059e045c7268e4e822f393408b8b810e99045e1ed8e790dd602140538bcb0ce203fc21f8116805339340144097814633d2014c029059e025c39e8b8187b639e43adc6eb010a04141248122812f309c3ad4029838e0b3c10c81991cee2b7c3c283db085639e43768bdf0ea2328c5c08029012d39de16782650baa18e23a8cdd70f01177605d8114859f2ebc1674393886a0de423040a78b46177204bc09703220e4c053466182a608e2167c2cf0ea20de43298e771d0607fc33087b29d071e043b0842f0b46041412489f519ba1cc273bc2cf086a35623a8c2cf086a09942ea863708ca0dac0418a4a8ce31d4433887588b53028c6a042cf84ca175473b877303fe198441982cf0c6e16a444d868d014610e46a045a98ca60d241b9837b0b510b3e6b08ae51136168c58e843902160b3a33cc67902413a0658481e1161939461ed8e789a5b10bc5c04c39853e2fea5f6cbc111ad16a643c85a911292c5e1e084248ce307ec338472b886a0dac6968c2a8d3f0fc4230468186c62c5a0e7c5c7019a073c34f8bed0d0230e2391ce510e461cac0428bed187330e45e54e7f821639f622181189cf714a41914e79885611422d4c0c50b510ed61d583b49cef112c35ec6bd0fd639d60958bae9ce707ec3cc46df852a37ca2eec24b03f6177235dc6bb0dbd37ce1ea842d0729177606685c707aa37cc2ee4e71887e02e408d4c65816e3192644c5d1191139be2808c3c933f18fc4cf4e6d893e0a9a735c44519f937de069820701f11af635e8df69cbf17fc72f4e6987da0dbc22f4bf197e2)))) (q (q (ReplayFast.packedGroup 6 0xf743a6417f872e17cc04b844f0e961bdc32f86eb0da21a54042844b0262095c0cc8231029e08140f58141021608d420d81ef13c21a2404b817f0b9a0e941e780d70bee052c05180bd097212f438785f100da1b5c2d0874f0fc505fe46a8367030e0cbc6a2817f117222442998d468e9f1f6c64945f3812e0e5c22786eb010a37443d0444f9792113c26a83a50eea0d9c3bd44d58ff20d9c3c3444f87ba2f0473c87fd074a234a1cbc4d5089604c412b8689040a06640f5810b046a180c30085f3012e0e5c22745f3840a18bc2e68c4b0be616dc4ba439784ae06640858235083e025c66585f70f1e028c377866b0dda2f7c04b80c507ba037402b87ef0fc21f2c2158377072d135604b844b0262042c221874f1792113c3178213074a1dd41a48351115e0bd426a47759792115422983dd08561dfa227cbc90216110c3fc835106c61dd46ad844f10fd1d3e22581310216110c04b86eb100618bc109874f05ea0db426ac4d5100b180c29c81fe89ab0c742fe89f909aa17b23a7c44b02621d3c1a88e2310211d3e0428dd10e9e09141dac18b07691d3e04283b31c1a1d3a1d9c6d1010a049409183b31905200e71188208eeb22dc3ba87ff87ba39e23fcc45508a60f74215878c876b18bc109828a83ff112417a836d162e30aa090c1ff0e81025e3fc8097012204841da86e907b61ffc21484510dd6021412688048fff226c5e486eb010a337a2e9c2491065135e25d85d2812f1fe404b812110b610a41ed845110061baa268c4d709a11fe604887ff0769024604b8091089636aa1cdc3bf03e902460908097089604c404887f286af10a41ab8450822f10a46528cec81231f043fc87c1022e034c1ed8e790dd61bdc32f86ed0d962f7c042842b040e319470885a1048a060c09184050c161f641ae809101260c3c0298cfd1be603e41cd87e2822f1f0408b87a090070214676882889a3134423f410d8b420432400c2f900e91c662978166859303140ff8c6a82431c6416483b50242025c2ea844b0ffe200431e83db100609345e486eb010a201670087b2900720f40828249110e343c45748018e320ed405b88010b423412400c3db02421c641da80b70ffe0b24292880117921bb45ef87230526393a400c443107a04141248887112a22ba3ffc0b71cd51ff65e4845506ce23023fccb810f651cd673c8bc911911c6609083b510ca1ecc5c087f286c302dc67e42c9876a048438c86e907b61cd41648e791796235a164cc610b422fec14986ef0592235c5c08ccb10890b261b082c88e6b30e42218893170239844174719876a1ba409083b518c22fec251844319961cd438c82f506da0c7419185170feb16c423f47358172110c1ed811b01fe2c74443471990722e0445d46fd86c60d9c42741fb8e32046a090c3db02421cd412583b5016e110c04b8cfd1051048609083b5040e034c05b80d50886025c08d810903f6214c02d8be483f7214c5f28059002d063e17a834282430484066818f03f631a20c7c121031e025c1ed83b510da1bf43b7c36708a91bf63758085199a219441443b5812e112c09841cf86420c8c1cf8cc88243112c04b8131016e21940e786e90dfa110c1ed852f1a0a33d438c85a101fe108414983230692115437586ed0dde02145ef86e5193a04841da8e730e47109c1ca46fd839e112c04b81310dd221943fa86fd1001073e04b818f089604c443280b707b6073c391836708aa1bac0428cf501fe327409147238ff22e0440d41cf816e201440187f506ce17e467a81cf0b42168c6308800839f0f6c73c86ed0d961bbc215860b0a121c6414982c919461ffc08e8800831f110c04b83db0896063c29281cf0ede1c8c2d0861d084620dc098476f831e025c225813111021ba440a87fd0dfb2f24125c6eb010a33b20e7c1cf031e025c22581310dd21bf443341cf812e201a0c7c44b012e04c405b844307b62234440876f104607ec1258723039e16840c78c61038614a467a813f027a108438c832306ee0ab23b7c805104e1dbc666811d010a21443758734911b025c440888d022e2e043fe488d87b639e43758085111a3334414488d87b639e4375808519da1fd2440c097089604c4432c10b106f02dc67a476f900a219467888268e6b0d8c22a470186ee162a28fc5bd0c2d113e1c4844905ea0db418e8dbe83db112463c4097889604a404b85470e0207b431487350a3e18a44198df5089d1cd60f68445012e18a429286171c9a2382290c44905ea0db418e8bd30a42145c62a41ed889604a404b85470e021f641ed844303da1fcc2158e790dda2f7c7188cfc83db0f6c0f68c4f1cf107b61ed81ed06af273c41b41ed979211546a088c8812f04a404b878b089604a404b870106ae229440e8d5f03fa22340f688c30dfb33cc5e44357812e0d5c1ed8e790dda2f7c37580850baa112c3038635085633b44228e0719cd0d5e04b835711ad1bd617a836919710ec61b1805707610d5e2258129012e1c0445280c518ee21140828e6501c3230c6508bc8812f04a41ed85d50896038404b83570c0e10ac73c86350dd61bb40428bdf0dea339c05180c118e21e021abc5d501c204a404b835707b60d9c22a86eb010a1bd66e8875486af112c12b8c770332081431a823119ce0a2c1b3815b014603040df8c950efd025e0708357012e37fc1ed8e790dde) (q (ReplayFast.packedGroup 6 0x1a8624986a095ab2c241878b0295a712346bc4ad195aa2b442a6855116212b46569854915a12f361a78cc497970d840984bc9886e397a290c3ed0a412ef64e78452859306241644b9f8a5e37225c0c3d117c1209e573882715b52c7607f875095bf2bcc562821f15bd0eb606283ac962f0fbc3168c48962b348c58a4acb8c2614c220ac41b082a0f3a287c4eb091a143c6018d78957f09244224a11886a117a166c0c5059927ee2918e0493c310dc22f46b78b9a18f228bc62706f2145a2d7c2730d6e1f82151c2ed05d20a8c618432f8b5e0cba1ffc45d16a50ff644b8b1a81e702ec07943b787fa0edc1ff811e93470f846234515869e0ac40628cc30fc1049e06289a3024d0b361f0805705990af628a82bc93472fe42d94975806a0aa224bc37119b110b624b85bf08f6138a0cdc42d033501ae03589258be6020a470c3410a89237e018872491a706ec08a48c5857e017a461cdf9170900a63038028833f067c15440918256024245bc3ed06de342c66c48b5929a252c0e589248bf7253c3048958865f17ec0ce40f38b720cba064c0c901e50d361fb821501f10bce1a682f2915f22b45fc8e66915b093409148998182302a44bc3350a81224e221880b0649223624d8cdc9117355c6ac4195800e000c0e5819508db11b40a14887812e1af2441c4950a6122065ca8b3902f22caa270cc0900f50e7627084df0b9a0e72401ce3b17791a866708298840719bc717419b86b20a540cd40f384061a8440140e581e603941e7487b81da21ea43ec01f1b3a30d409c487b805a38ca434c48d1ae5219e0a9801690cb18cc6a148538c66349a310c5270c42371a428c5cd11bd02461f88c9680530244014484f87de188c5e140fb81a2016407d40df818e07f406f484d8b6e12542f64269912e09a45658ae090730e2c20c841b1b711f1e3e38742906f12641564835860e0b0c14c446787e2119a415c82715ce086c1128abe904f086c10f8ac0903713bc0a848058a963612401c59503291fe65cf8afd08ba2e9a3fbc3ed08bd1f861f08c5c8ef3015c675476b8c6634aa07bc0bd023503d607b8cdb01e91d6e1f983ef07050bee17d83468eb315442ab8bbe8e370c3c6ba41718e3605c23abce451bc90db622182f506da39ea3a6c0f100b91cd6036815888ab0f6c22a420b8252082c63a472987de1bf621c845e8deb13f427c82368be70cfc1a182bb00f90af625f82bc8bc311142ff861a8b670d946a24521887204b423143b38036120c18782c505310cae37e884d06ca21a2070c32b01c204a43408bc910a630e4433432b8dd60214676817f01c204a441442a586562f2429080e1054a0d441d987e10b6622ba1d9cbc906a210ac3a68c39115d0cae15280e106a20cac3ad817f054a0d4441c432b82522182152c0e10a420cac1d98d03115e16cc61c88bb054a21f21d9c17f01c204a419583b30dd617840428e008bc305fc1958838876720e412488608657038409485210766340c2f0832b04920e9443345e18766340c290817f074a20f2292c12502460eac66743b38dd60214676817f01c204a43758d8f0765114e21584528a4303840bf8097109214941a885208a4b025c45c4521812e04a429085250dd60caa292c3b30a430924437451f81b6038219dc421067513ee18a84fa87a70f4c2f040738a0a01ca28bc44519690ff61a783fc83370f4c0cd43fb88623072152c42b13f503860bf82a501c20e943c08e1b1791083617b850681c30a9410683fb020a03141d280e119422f021fdc17f0f650836152820d0dd62f241fd85170a3e0f743c0451f979211541a88735113222ba1fdc20d0dd61a045e482a5074a220a106c08519da147c152817f07f6136c1f9820d17ba1ca469082a31c6508361068bc90eb220d41ee8d88841b0ddc22581310c5e08343ab835109ab020c54a420d810a37441ee86ed17be1354106879289ab0fcc26d862f134617b41e485cd0b420b942f987f687f705fc3b0817f089604c415283fb06da18bc417836300ae018c4ff43fb87f6135228fc3a50549145e1f4837709b60a7c08e82e905ca01146b344d58da202143b0882f190a20e21fdc35106c620aa152c097054a145c3758bc9118d0a9604b82a50a2e1bac34083fb0dea1e3c1ee8bc108aa0d4445a43fb91162f043b542a5889604c415285250c52147a152c097054a0fec22785170dd61ccc26a43fb812e05fc15283fb11721bd428b86eb09aa1a045e0888a8a2f025c0bf8516854b05fc04b82a5089e145c3758bc90e661df228bc08519da2122152c09702fe148437a87f9054a110c2118e5c854b0a9417a836d063a110c19185170ef11fe642487db010a1bac34088908fb73334410452182fe025c45c83fb86a21fe437580851092041408f80c50f1d0fe6297832287530bd42ff852506da2014290861d094617f2195c3510fb611541fd83f907520cac09147fd80da05da2d9c0b90b651f863f08c3911591f86340887a8fb70d4422983b30dd505fe432817e8eeb14a41bb83228e9f2f24375835107651d364fd835110f91c8e04b878e8e2b37444e7845281bb310406e41a3834a068a36bca11011229c234ac0570f951a2615c83408be70a4c391444f8856109c462439787f6317a0bfc17f0bfe110c04b844b026231dc6a6871510421e3c46a8e231ab90cbe1f48c3683df) (ReplayFast.packedGroup 6 0x59a0cac94111b6007c09a86870d62121c0028933032a000449b8533127e0ea44a284ad099a133c2a385d512920a0c31e453391b6022c47343a991fa00144998575032a04cc1e083b9066a35241c083a905d5065629988db126618b40ca453391b6000449b85330ce20632316c62d129119fe1c482bf058a24f418c8e6c8ce3102c1dc82810506118a299c01f0a8e14cc4a1848d0ce2250409a86870d6225242b98585128a24fc2568d9a8ce3102c1dc85810b06117a127c4b3049d18b622e89128b8300041fc89368a67102c1dc857d1a190fe6140891287a71074205811a849f0e2c24a8ce880030004075c13302c500060758001128a25242b9818c8003252429985c1078210641a383f907a624e420e841b127608dc1338829049e00022f9c547031917064a481330fbe14d43f6846d8afa059a000c001124610641e08347067e0b6c2c28941090e04dc34186a504021754489845d0c7911a66b3891287f30a1c48940eb81d6244a0a1c933000b239c04488da800300041c480050926121c49e89411886050c47343d380d6244a002c00511cd0656047893e807b15bc0c64005800a1a0c3528001026624e41fc8947007a071c48983d3040217644a0894904fe058c0b38579031900f600080050d0a19f4614829d0d0600f449e802b127204cc1fc838d0716195c0ca8935034e08644a380a9047a0904132826d0c1224cc4a489430afa06321fcc1330002001433e8c29053a1a1432b803d127a00ac0ca8935083a102c68443d384da24cc03588fc832b065403d8309061e24fc4a1841d081604640b1827b0afe06320ffc41d0816396201ec6870d62000409988e703fe050c1c583891886250425783d3127e00f415f84cd099e15542ea85d91292250c4a386130d3900f620c8389081600f21e9c38905b20aa41d4c31902cd07fe00080310287236c095c08911fa244c0358932807b19c4154400180021a2c33f80059afa239a000c93b039a0e24002829d0cfa00046468143128211a409c802b003e24f462188da80030e24000803d027217d446d84931282310c49e4005927224ec0e683c303ee0f140a081f3083a106c1c5838d046e069c49a821b0322064c002846c81d70a1c4a440e5858e353a04ac13f037d01ae04180eb00d637f413d8095026238cc6fd4095810603ac072806b04f62fbc1fa80950db50486187898c81d703ac072808304f60484095825f0c7a18e408583a88257020c17a85f301ca09ec1b5812b0afa0c8a095c3f90c6d048613d8121162e0632090c27b04be09ec09883f717ca039403583d3041e17c409085ff0c7615f4382412181ca025413d810b01060bd42f980e503fe18ec2978c450bed03ae13d826101ca020c43e86bb08ba116c095862d1cae30242be8121083e08b418e80eb05dd0486072810b181215cc0cc85f31bfa020c224827b0302091442a8db1067e01b40ad84190e1e0f3c2e081d7037e1684090878f1c1a19dc32e87cb17961f52090c76910c62fc4443812090c7221c3db462d81ca09ec316818c8d77039413d813110c618e41fb820f016e034c2f986ba90c721f4735827b1b551f1e18589908be7039413d8439088a18ec13d8411081e103407280830b0a15cc2f9806d18390f4e13d826086672fe467c433186c60d9c43a40e584f6039413040eb827e059a072c0eb010609ec0728373031903a61c48e2a81cb0cc413d813101d6020c199844903ae03a4072840b10c50cc613d80eb10fe04c4069825f0216020c198844907a610941dc87c690ff020c075827b081e06341b98131016e218a43ec27b04bd21ce1e88e2687a706641e9486384f633f412f46db99b21b6c17e8e48877f110c33841d386be0d9c43940eb84f6020c12f826103a603ac098843908be0eec1de83bf033207c40bb806f1afe0cfa3bec77d14722ea41858baa81d709ec130825f033203aa42ac44907820ce421240eb84f6097c13081d301d60f4c06987c7816e1aea3bec77d176a0c2451f477d860e0c3c51d46bb9bfa03e443e8e4881d70f4c0698dfd077a03ac0f8887d02ed0f4e08580d3081e044c11c806d17a605dc6e180f883a709ec130825f010611240e981d707a604c408580e919fa102c20780e50472012c2d7c06d00f90f4e13d818d0e52020c1b687f1110e1f62035c08304f630242bc85830b0215bc60582db030209140358711116e10e4095872904be098422f810b077a0efc0cc81f103ee046c05183d30f8e16bc431888710a916be35d887f0b5e1df235dcbcf0f010f4e3ec87c107a637c43b643d38d760f4a5e5c3590126015c3a345af818a16ba035c27b00d610345e5825e80d709ec098806b06c2097a035c083181215bc2c185f300da09ec035840f183b36c412f4c0b85ea139e22183228027004c00a807c82af14f42738156981309ec0c6487d80221a3a258c4b110f9300e15f872497cb1734130422b845a08aa5f0c3730872329a36fc5a30dbd270e26489c28923124409d43e18aea35221d4c44107510ec61f083b08c9f061c3274bdd80561a8206fc3e301bd2f4e0368e48979b0f845e64835891620d25c0cc6f192110f62148b808677106419d41c1818e0702056c41701590f562818e4a839f10f40e7439987aa0e62382c40f1c991bc62778704874f03041d345258cb6197404286f10a492c46221843f055d))) (q (ReplayFast.packedGroup 6 0x89e46a83651121032606482268f5b11242e88d168f2b223c08e88a68cf3092433c476984ba09345c2470580ae1f3a2ddc5cb187e0bbc65445ab886a1c120a2c15502a611fc00b85d1028902562dd809483e716ac0f9472f8b5607c2337c36b185516ae1e784c1897e16aa050c66f01a6066405081f1002e24840a984c1082a08e2330c0d70e1e19bc330472b8a5a363238ac43506d63202382c3791cf5024e02b834f01251b6e20f8421046917b6206841f0c3109fe13f8b5104f62e1213fc27f0bd91aee677876e8d5f0d9c38a46a5881e107c18f45ef81122b222f6c2871699150e10286250b6a17bc10286250b9a2f0c68385b51b9217b40f983f3109a314a289c12915e507a60f381e90579132e29a88ba898704b4429447d882208e223bc3bb077a130a04fc09f01b11156281854488a7084c65e43fd9aa227fa13ec181011e1b5a13ac4730d5d08fe00982888393042c11b41a784a6115204ece270fa9004e13a8013051a027412b81c9034e1ecc11f87eb0fe633b4121c367177908fe0e481a7047e0d9c3f5423f8c0e09d4009828d013a062c1328af3161e08fc58c861704862abc0ad81b115bd090e2468d2e847f05745628adf03ba2aec0bc83fd1495069e00981a68393062c3f6409d802602740d3cd6103161fb43f181a71496020c6fe8897116e1cac15487cf160a1f620d3c465161e10d40abc35f0fb1027613a8013051a062c3f687a10fd60d9c1318dd1010a1bac6e78e031782114c3a44013813a004c13e888b1b250276009815704a602720abc0131b2a287c0ad8aa91afa1a1c32686830d4a0574577848d04ea2b84009872f04fa062c13281c70fda08042ea86db0c0e069c5788157139a364a0d3c4eb0a92152c2898aed15d60c3c27282d715d102760ad827504ca02745538dad143902760ad815d00261cbc0c5809d034e045204eca25142e123409b8683013a071c6ca41a78f66056c0ae80130e5e09f413a818b04ca069c4e682431afa1a0c054809d047e1c140e481cd0c122acc0d98ab884872a940e687a0834f054c0ad80130e5e062c6ca81c702ee02743418d7d1481027613286a50152080411f86070db5004e397827d031609945738013043202740ae815b15f62aac35d8a20813b036c56082310332288404e89bf034e38cc52241a7805a045204ec08b148a2bdc0ea8897156a05e457e401384fa288413e809d15f62b9c132801302ce2b0403488d315fe18241218114802709940c5827d0e5e027457d827515c62b9c0ad8aab091a21a401184910d06181c35284770a86056457e847d0db608040e384cb034e004c52246db81b61b6a23bc06d1489090e57d8ae702ce2b040d784cf047e304c40d409d84fa09d4397818b02c205745558a211afa008c34186850d4a02a432b811504fa2b040348ae315ce036c132823d048601ec26786070602027423b81a7038e080436dc5d50db618d2265c1c715b6072c55a8db709962be426785490f591cbe701874a8e0b2bec0e68ab68db71cbc3f686db07da316439b87f30fc61f6438285a306be193c3ef836f1d011cbe3f68dcb0ca61fcc36d873706de1f6432787de8db7018c27286da8e1b39f4320c4230822352a23dc47b0c811c163ec87ed0a1a1fca0abc4bd02ad133e413882b099e087455e4455820a048c4e7845484eb09d414182051b2a2c0236dc7cf00ae270a35dc70d10d11ae62bd8aca8d3b06842cf43ef88c211941f78636838311340628ca081bf19ac0e080a301bd09be08282490d7209ba345c44517a9021e01f8335010d19fe2a48d848ce3122c01282988bbf15242ef41f983f21cfc5fb874683f307e43ca81fd0f7907e60fc8bf70f3918b6127833e8be7110419145c1947e28ec2aa8a3c87d30fa4156453387d20f3a21dc43b1901141e56a8a2287af22f469a83d107ae1e0a267c82b15b108965c28b73044a2ce2234c4a717fe322423f4135820a204a090c135024226521fcc21917e906564cc899b0bb225aa0a1c4190712102c6688bff05ae0c8a09ac3090f8d04ae22e863880eb02344bc400581ce245a000c001123e001401783d31226039c71988fc800b00140a1402783961e52002c001123e05844a1893911ce001446d841d0836102c01389470c3a18241e981af126a08e43d8821b025624ea013c001123e10742058d8a800b0f4c002803f08d10016000891f07a606ec4a38027005e107420d841907120e34205816100ea24e430e8943002e182402180051246250c47389370002247c20c83c3078a102c49e8325061e06bc0f8893503962032013c001123e06d41e9400599a22ffc16c83228003000449b8005004e244443d88fc81d715ec29840279226009c0ca8941090e0014000893701e203ac1408063057e0fe449184af026a1a1c35885f309990fe60028001126e03c40318281032a0f041dc8da700620b940c6837b02610ea60188cd283ff121c25784cc832b06540ff8910832b00141c48c43127a124c0158001126e03b403182bf05c604ec49f86850d8e0a6418488e682670afc031400591b604cc00289330752007c09a86870c9a1a143638195127e106c20c838b071206342bc856f12862514283848d106a2014268893d06021cba1d4c0050b8224ca0cac0051266000449b83f9026600144998583031904ce46d813312820654163893f0cfe) (q (ReplayFast.packedGroup 6 0xbc4c1898500862a243318e3300c2241c06983f5097d076e0b98b9500420c0433f870b0cae021c010830102b62ce45198069003601ea0b9c173172905f60118c0482e70084180867f0e0e300459086c3146504ee5ca8363010e05f454485131709021e3638087172a319c5444087810e04ec5a8816f02be2ce209dc087004228cc18c8b8b004a0ca4180813b0d0a195c371408796a2174c5a8832902e62e546d08b2b02d62ce40438a8882e72e4c19481691466076c5a881e702e62caa0f3c02f1bc1076e1948b510ace091a0eac2e30ada12320cfc1db079d05ee1ae833081cb15246cb40219466067c0bd8b8b0042075416c8b8f01ca05841be40e5964205ec5c581d516262e44519819f05b22e3c01080e506fa121c51980230f92079c32a8c010271079e1ae807a83ab28cc4f580210cb228cc27089ea804305ec5c5819f057e28cc5c981e705ba0b640188b130de22e3c5c8855509060754668837d02b62ce4060806909de2a8c2888021182107565c88b93171e15545198b2107662cac4c189851512198c0ea8e3301a612fa1d9c1ff19fe21a20f3cb93146627ac32c817b171628cc0cf81e7094e00dc5888cd101ca112c1d98b8f15120f845ca815b167205e4595804901821a3a1d9c7bb1465079e4f5865916420afc072844b0f762e3c16b8b9115120f845ca85491a9d05ee0cf83b302f614dc5198b510ace2e4c36380e50896057c59c8a8903ce05bc5ca46c78ba62d422b3c2bf0de2122c33886c7011a0d1c3858b8f00d22a243648b388a6f05ec29b8161172514de0bd83b3033e0afc51986f1091614dc1a3417b876628cc0cf82bf01ca112c59084930e0a2e4c0bd8b51011a2e3c1718b910d861a1c3588d9915122e540f3c5671a9105ee519819f07661c145c987c91642124c15f80e508960d1c1848b8f05c2057459c871b172a2a244c1898502f22cac0bd866303aa2e140f384be8e370f845444347804a0d1a382cb210926009415f8ce10ce11b261718087172219fc5ca43b3946627ac1d9865981122d421d9c3b302c20ecc5198025033e0afc5c9830f0ce21b2432c807b0a6f01a40ad8b38876727ac519819f057e0ecc5c984e181162e3c072844b15120f840ae8af3172a2ce4035817b17090ece590830f17b90d8e59582db1511067e1d984e114660d8c0cf8b51011a2e3c2b38b95151205bc29b46e3951201ec034853797a62ce209dcb210926009409d44e186c61384544802f007e0182270c19f02d10ece1d98b8f01ca112c1c1448d896631fa1d9ca33033e0df60468b5086c7067c194c48d16a1067e194819f11be2e2c1948a330766067c2bf8b8f0e0a15e45c887c9004a0b04242834789c20a620cfc3b30a8e0ca451980e508962e4c1b18b8f0aea0df45ca84eb068e2c8429b8b8b0062067c0314347805e018c0308045007e0d1c20684210232039c08d45378e3628ca076c0f101da04521b1c70501ca0d8c43c43b3865228cc072844b07062e3c3828330865328cc4f5876906522e4c2bf85b68653151c4f580e50896022c5c785830aea2e541d9832906f90ece2758b91095a27ac1d98b8b181e2c8456985370cf90ece27584ad07661afc29bc6e30a6d1f26034815d16711eee04589ea8ed327ac51980e508960e0c2db470586160c245c988df17151bc6185830f171e091e16c8b8a81cb1fac6bd8439048e1c1438f806313d603943b48b50891b1da44f540e59af610e438f806313d6151c246857f0ad215e40b08b8f172a2e4451980e5164116de0458b8e891b2e4c6bd84390e3e018c4f585470432123459c8167181e28cc3788b8a891b2e4c21c871f0216056c5908a330236123456986850d0e1b1c32685b717220ecc5c58e5712e916de5c985830ade16dc5c7877d100a2e52382c70516a2060c5798187025a1eea3b4c08914651c1621c8e0f0319174e519808d171d16de24c87390235144e0358af284bb16dc1574247848e097441584391af61c7c03189eb0e0a018c4f5880d0ed909fe45086bd119d0976123827f0c6238b45c282631a362bcc094825c84ff218c57985d3119d097603189eb0e8a015c3e44247848e144c13f88530fca1da4427825d1b4a2e123b4c84f0ed11f96289827f0e621f9441488d5018a06244248679820a19e2414c78f0fcb1af43ec473190de1af442d427f90c62bcc71687e504fd174e44388a080e313f4039807102b1144e6bd85131055091e41a82471af620aa123c835031a2d4443a886d0312091c43a85d310e2394c218860f0e6202144148e210ecd091e123887510db2afc436424784be2e142e9850d048e21c22e9c5d310b521d612f8b84906b20d4431c12d15e520d64158af3106a2d444658a33011a02245c78a8913d60e0c6a482e3172a15445c84835830220d2429c13115e520ae12f882a906b38b413f47e5830e1f92146cd91051920ae7168b848f6b015c3da462f831618bc14548278316371240dc4e30b151c0629487008e4b1c940b446d58daa19da409cba3173a117457c480d80ae1d2a33fc4830cfd1f8e13281f8803f007c2fa4671861e19c234ec6010d391de60088ce48677104c19d40ef857e1de2056c0ef0159177e25685de859b0d3c16647bd8ba21ef23e5cc3105d91d4e30087528f8f09243b04247848e212a3dec3c90b9e32ca087c10f05f2315236ac6d51955) (ReplayFast.packedGroup 6 0x76052801d0c52062c29382ca840b10a4213889a803b084c00e407b8a5e224c73e8bd1073e1c8200ec211014a00740968c590c560fb403d85671391007600e82770f6609fc3f883db0fda1aec10287a084ef02942978277050a0a041654277814a14bc3868e7d17a20a0c39081bb02d1066e05a8bfc814b084c3f980a5031600740fb8211040a066c225812d08721dac432863309863584147824504ed066e3f587b30bb6066c12887a084ef183413b85f9020a0e1c3ea8747075a1f721c3c1050bf2183433e80c51b6619d433587e10f860eb43e242778e7a1e9c28a87a48337041472887510dd633dc39d41358d7a22aa086c5a30335029610982050149030e35e889e814b030c41080a51c82007410880c304ee033405281f7021a233442389b9199a028c33a80850cd61bac3f0844d0f29043600e8211018609dc06680a503ee043409a87e6821b0e3c41f8843070e0f741b380a31cf20ec43768659105a1b3c36588310c3e043460642778f1a1d743c3878304863332061c0a51c820074061881d04ee205c3fd8367034d09de00e821101861cec3c9879b020a094c3a840c3818604b472180a48187100406180a50182007408a82770f55100605283d9812e390a061c0a50422030408a80970e8902963f880c3014a084439d83d901461e7c0fb868d0f310f6608a8303825a1e6a061c0a50422030c0fb810504a20c0c1f1827715ca045213bc251050a09dc1408ccd146e19b433a866b011232b2181c1f70606045405187431a7e1d22181c12d0e89030e2e3801d03ee1ea43d880c30146045409687aa814b084400e80a506050e1e3ae81ef108d0c0e227844b07ae114437580850fb61eba052c211003a07dc22583d70dfe20743c9879f020a17e473c86ed0dde1b943cc86cb0856168c39d84010d1a328c181850b070e182c1ec85c30b8a029427684708dff171c37f8707012e1c12383c10504a21aec5e288c08e0b04d438286bb0ef51c166ec8d3e8dff1ec473c86ef0dca10043d446859aca2dda336cd5516a916962108411063d167e01a8684803b30ec00e42cb8c2e06dc0b4401d9c3e007213cc31902d1040e54e8549153500763f58205020600740e0c17f07ba169421488aa820700741088790803b084c37f866d085608640fb82650f3a05fc72880970f2e07bc13c86ed1bae070400e80550d961e64202810302020b2c2cf466d8dfe0f7433680970a3e0272336c7f11bae39fc1ee866d1c4e226a37fc2110e95080e008800d04051bc635e880e82ff05fc73f45718ae2361c6bb8d9e8dc71abc3c546d3937a271c30489c484f30f7406282790e6503761ee80c501ba1cca2edc78f026a20822d2c5db08a1142e2d2850a8d932ffc61381be86a30d4442f46c78c5238d2361c4e507ea223234bc54916c11a5656b808914511a16607872481cb120c07244538c4a114a2ddc3c30b7503be06d80ee8c8f12f42c745ad8b5a06721c3c387085e191a2ebca2f16da0c3c5ad43b78b9a034c10781f0869f023454a42cd93fe269404689d685630ac41a783e3018a145416686d30bae0eda33fc04517d51836217860c8cfb1af43b946799baa020a338cacd144202244df45ef937617bc50e466f841e31f232cc82d023a20ea32bc6bd1145195606286788c930be42d5460d8862226a2e9c08d134116de0458a088b3f10bc306456d8d2a1d1a2b3c80d0f9d13061e584c086c7284c0458a9283b30d8c2b3419f83b2067a2b3cb8d13ce0b145c3453f808a0b9229bc44318b514ce0088d148a4311146e0451382620452288c49b073b36dc25c88fb009e0e72043c08714d90e0e15f838289df010438b44e1891a186a244c40f091112362078cbe8877104466b439d809a0e721f0cc731ab1074e1b281d286fb1f0c02b874086c70d8c5c482c713c90d8e16082c313d10d1e1c4853286630c3c1a341a98352167a194c49b185d0aae3bc85f702b1091e1d28cd083b712ec2a241cd8966126c271417d982e140c03988e0827700bc6d341398e1e07c203fc66f0776358a030c07f00c21922043c9af0112283203dcd7b0a42018a030c04700fd00863da873e80370afc1554003810e000c0b08b21000604ec010830100c227ac00d8b391466008c0be8655180204e4321848717162e4416f86fe80c301845c7808b14650186590800300420c0418c8b8b1466124c00d8b3902fa34f46bc401b80060574043400380060084043813b1726006c5c88483060201ec4f58da1005e2cac25781cd171e15540ad8b3909de14445448707007e1a5c03081d5857e13320e6c1d5151101ee51985b71512021c0ea813a80072c84010808702762e4c00d8b911466008c18088690cfa1a14614865700f6000c54481d5171e022c4f58af31b4200fc65b806b16561d345c28c8d039a2de20eac575112d006e0108087027628cc259856f1726076c5908c7f02b62ce400d89eb03aa0b7c190401b80420c0400d82470caa3012123c2bf180e19c40458b8b05ae2e3a0edc021010e04ec51984b30ade2e4c18088690d0a195c0be8b390a7e2a2419a843b171e0c840458c4313d504ee043813b02c2076a0f3c17d1a7a35ca0edcb210276021c010830102ba28cc59c817d0caa30044408a8905b61b0c5c84173888607b209dcb951726021c09d8b9102e6076c4f581e71656056c0bc8b3883cf))))) (q (q (q (ReplayFast.packedGroup 6 0x21c5ae8b650a962d9a043c0870aaa153c5b540878d2e2d7a03dcbad0aa615645db40658aa2156c5d9405595020234505405185ee0c8a00ec40d1015004e24583308013002402a862500a200740328445002609ec2da85431b92058403d401380aa18c40048625003a0a2c04385b5173e18846e48453178617b43ad864507760fcc19f801309a9021e1318065801233ec02ac051025a021c467808700ca002463b8051003a099402a80e101be2e0410240878fd6025c028407b98a235a2032c07b00ca0c0c028407b80f60194028812d119d01ee0328e0300a20074096828c80cb014404b882100a2025c13280e100aa0f7404e405180120144312828280a300246e78051088a007436388d510920194467812f0c5634943c780ef112101961b38ced010a1bac5e38d03115201ec463405180ca002402887ea80cb0f6c0048dcf003a1b1c3f6876f1c061bac0428e19018a385c11f40518c560a0a009c17b010d002603280090c62112c009813511b1004e004812d00260142056c2cf1c190196004812d002602b4004812d00ca007471c84390c62315c1448051048a030c42488d5038204146ea81271121030e21c844b0d7a22944198105030e049c521867910f102b6004812d002600240328c6d0c62112c4148051801204b400e82910512019462b8ddd18da10e464d84470e6e39f408a841d0842108c5f180c10e1e35b415683bf1126115c1b58071010607a40b181af00c6014439740a59cb61c3a043c1d3110a0d6444e40098fd6021c00480ad014a212c1ee801d02ea33b428f8085104e1bac5f640ad8186002446c40878186002403288d9014a09943c8820b015a23241e881748013033404380a5074a10ac39986eb010a031c00e826501ea10ac39986eb010a337c710835d08561ccc37b865f0dda1b2c36786eb010a0314422883d1c7e33e4004811e819b021c05283a5003a099470180cd104e03843b987810ec20f4408b40f58c5e091470640c784ca03d40bf80c681eb038473e40dd86ce149410940ad8b9a038473e8115015a03f2066ce1904861e2a052c06501aa095c08588511a3a27dc06b80f710cd021e21580c3019a037c066842b018601940e3801d04ca086412b8e11139a27dc05280a30ffa07bc06e805304021a8c355823d00060a1c04340df8e661bac0428e21109103360618e030f1d01560948722801301dc02a8403080a040400440c78a3e08fa061c0c3019a2342061c0cd0fa2031c060811d1bfe033406180df06da03d206fc0c51c5a049433b865d119616cc44440c3819a037c06140f591660ac444440c7819a030c09485d501ea17541eb8e2d0f0a03140928673117e21042fc80c681eb019406a8443003a095c08589f7033203dc0aa8153046a1b6c30080f5031635b460d40f580ca095c0858199046a18044fb815302aa110c07b80d5003a18d41088c1b02ba056c24681bf05423352063c5a3085e110c5ef86cb018d033604b80c2818f34b41ca860b01460a4c28481fa8187019400e80f5018e033406183db0fda062c62b817586ae22aa066c0c70baa09fc0ba80c700ca00742ea80a5048a095c0cd8c750199066e1ed8e790dd61bb40428bdf19be0d740d3882f0dbe20f20bac0c70baa09fc03285d5014a095c1228175019b0f6c73c86eb010a383470c40c7822a031c066818b0a5205a444980c117fd031e2ea8e7d0842110c3ba80c682eb382c03240f58a8e03362ea80c78c6a0a0a032c0cd00ca18c441080651046033403280c7089603d4378812d022a028c40480c50562268c408866906d62f7c3298d2d102903d60668065025a112c39b86f0818f0a3c032c0c7019a18c446c80f5018e00740668e39025a112c0cd80650cae1af40ba887680cb0f8c0fe8e7f1cfa045407f80a300ca0944425419b825a112c39b813481eb031c7018790818f033407a80c70336007471c863111222354113805706663742063c0cd01ea031c00e8e39087218c40968dd50336070645488b90c9e23520cdc0f503fa0334063844b198e028c69f80c10d7a226a063c12d022a028c73f87370c6209dc06388491122333407dc233134503d606681c10c62112c41480b7003a0334096819b01f60fc407a40fb803a066c09680fb016e2f8c4e541c1819a04b408a8737003a38e43188e0301461db43c7878b0992171c0608781085e168c1cc417f848a2c72066c7a1019a1faa06fc1290f09033606f80cd02fe070413183b504a907060bf81c1019905fe21580cd19e61cca066c0df1c060e9414b80cd02fe0a1214bc0df0856007414b882702521d2a14bce030dc50026213835b0a1a183c188823d052e002212ac3dd10961aec46b423f803a08fa066c0cd020a1d7a066c255019a1dfc142874f1a321ddc1b3836d0f110b2e53c89b701122852142c77f10e61dc206fc0df119e380c06f88d90f1e20841ee828485030a0467a40df81be20641658277803a09da165c0df1c061e12147ce030ea9037e1ec80df119e037c40c801d01be380c146c78504ef095413b8dd081bf1fc404b828d1c060f5c00e80df050618d40c582891046091473c8e770dd5037e00e80a5048a037c33a86ef072e1142146ce030eaa380c1eb8791050b10ac71240a5803a0292141c01d00260a42140c529087509de06f867484270d9c67c4211803a3442052c28d0511) (q (ReplayFast.packedGroup 6 0x106c1e183c50816056c0b0800104721874100803d03e2004c4be896b12c624c410f81cb0f2500f625c803d1071004e1038977002623ba103c3c3078a07c4103820b0c1208ac00988eb04222392115c961125a084610f81cb0ff5082e4c9801311f1081e476801312d108061e981bb0836102c0b0861d083a06bc0ad8239000206d40ed82bf0416081c100420b87820ee417282eb07a600240218d6717de246a103c3c3077217c4103820b002623e447588ed11ea07a410f85d9108d082e1e183c503e20ee42f8899312d22584496898f0c12072c2ec881e840f0f0c1dc85f112ee26044b3897b11de0c3c2ec87d484030f4c0da896b035e258c49881cb07860f140f881bb077217c40ca879c83fb09b43d141f580121cfa0f7c1e9061e264c304897683d323bc30488f8802701a400941db83ae0dd41bb841d08320e2c1e083c3078a102c1dc8009064a14bc3958cf5016e06d40dd81af03d20bac2f8813b03b507a61e183c50972134c0edc1f10c7e07e44b841d78832102c18f41d586820d0c15c85730a79070605b8dcc837313bc02e403380660452094c02b025106762218be3023103be07781628153015c05441298a9e04a20c5c3490315066e2cc847e8143081c0504141878e16ea07ac6d51c1902b60858db081530d64056409188da058a01dc40f08f9007e1bc8091003e0fb41f283790076116c1b685ab0a520a0417b8321006a20dc156858708e61512027c4b90c8d00ee00e85aa803f130c58b8379088e31241b685ab0a5219241408419083e108417b8321003e06bc0dd81b5018202c41098bff009e0504041803b054613bc0ed870102b608e412f81eb03f236a453f404f86f214a4190801f050203045ff8649042602c40da81bb0b560bdc210841f08320db462484c3162e111c041803b0546010c0208a5f03f20674234403b8b0213440b2819d02b209846dd401f86f20a042948321006a16ac17b864906da31242618b170602151c0b481670b0215cc0418159033603d400f8211042e013c00b81c7007629445308667150d007e05481b914be26b454184af090e007c34381c10d6207520e0c7cf058e2a020dcc03503f2030405881990f961b2207ac419088e391407a81e90e1e1b6c0f282bc815329544d48a5914a60b1c0eb404f8432020c01a8419088e084410b81b9002e1f2c0e380c10076013c15684810f9e07040f78667010604dc34180a90482299c3048a6483df020c4d482c714a5075e2ef8a568383298c4da8a99096229520cdc5ab05ee1924294816702d205641b683790726020c624858105020c8401a841909862c5c28b8547088e018c6b3804309de0afc15081a7033606ac10b81d70db5066e0cd81be834f165c64f419b82ce056411481a303f2293c5418a5f03fe33fc6e9417d93d628143048a0280ab01545354177807e344a09aca47140e0234521412d825e069c4d540a5814a0dcc036813500e637f4724833906da04b41f68dff05cd04b609a807306e60294036817d1c920db45f0812d0122112c0fe82cc825b007403e80471c920ce41b6833b08322f841328373088e116c0a6817704c21eb43de85cf13f604b40b44177812205da0bec0a506e601b409a80731c922f84048801d00d605de36d8265040206640f74135888e0dcc052806d08720db45f08091026a249460b817d021608ac0ad81770ae6109408d8e491bfa1c44734845f045e0aa40cd81c1037207be3f1824d03dd05f61b980a50872140c60b810b0bfa148c11f413586e60c7421c83b907820e2c22f86e7067e27ec23f8573047d029605282bb07760dcc21c845f026a15cc0be413586e602941dd843908be0aec09a856502fb0d0c21082fd0426046a09ac17d014a04d421c82b306e60eec22f856b17c20ae41058168826b0dcc1dd843908be2f8404883c107920f2c13284470b160cdc2b88135021608ac212822f03ea1f8c10b8d95168504d604882b300c6140c21c83c107920f2c132844704be0f5409a81f51b521f8c10b81ee814b0dcc5f58341068a1034119845f0ae61594206842101ee0dcc6538091089620a403984191be20dcc048844703ee1f8c0cc80a50e5e1ef411fc13f02d108ce1b98341081a01cc119845b1ab108d60c18a4284670dcc5f58341068a10341f683e50842089c2b4811b12ea1df43ec4227830629e20bec3730c4e27840e983bb0a762f240be4213817a02c400b421181aa085a105c12d02be206a100c199042d07f61be86bd0ad907ee05880bd1a2507be51889df01162dea096c4a10259074e1a283430776342a0e0c37302aa31cc36d85fd0a4612a40b485810ade340422f41918a5e0c82003c327053a06440c9800708de05420d3c18b04fa096a0cdc3bd0735062e13e85d2821f12cc087417f8332081c0de417b807e19fa0bace4901060bf424b8532826b1674302412f8dae023c2db4087825e021c195412f86ba0d7c4654087825e021c6a3836710b1021e0438350825f232c42b8d47010f0d9c1a9885c80f717fc0e44065810e01942ab807a825b126c2c54129890a0b0425686c0823f042c2fe411d93ee054c3874117987e17c2087c50308fd03f6221810e81eb130417640ef8afe059a070c0090c71037e2b98164819b0b044f840c786aa321a061c23b0ca90276215823b04dd01960c0806500f5013e027819e810f) (ReplayFast.packedGroup 6 0xd0a043cdfb0f9e007c21c8373088e106421082fd003a046c22d859f01ee084c05882bb1aa605343de827680bf00bc00f8dfb1cea1f3c1b9856704b60d643ec402f86e6007c28c8523005e1c44647805f00c60dcc1f8846708be03c4073840d038a06f418e819a80bf007c1b9802f0e220ea473a8086805f148c1b9801f0aca0a240178e750872017c5ec8c8f092e00fc17e80b30d1d017e02f8cbb05760d12144c57d02c6159428c8289001a00b472a81588517002442d428997a60dcc5ec8345057639d402f42878a52007c221828106460074142c0091b550a0e2e6819904121c3c397427d87e60fa213dc389000a2ffa13bc00904c23654066426f80121024098811884cb0ba43e74263881a107c30d423588ba08d212cc7370f9d095e1ff8acc84ab0bd4128ccd90f9d093e26381e6848712842984241849a3832116c11d0332082411685ad0cc2051208ec11d10a1081e1e084191232261c1038952847f14bc2f9423d816e004a119c41f013508be00480c10a2508ae22e89ea842f002410b421180e60592067c1e9183e063a057c0cf015e03e2105c00904b1081e03583408403103c6f141f180da24920f7c2f91c5107a617a868883b709141188da883a307e44f1419d9b5e08f20c6c0090319065e15f8c2682fb034427780f8801f185c007817d0fae0d643e64195857e1ce20c9c19317762ee42a68b6883271d645b685490aae2dba0b7c5e102ba01ea0b5c69d08fd0336066816b13dd05b6066825b02d72e5c1628b9c819b03344f682c71731033616180cc82871adc0f8413b89f21812038c16300e205a2090c2531b1d03ee17f8424817f02fc08a40eb833a02d408a40a18262272204dc4450c3902663ec83590f9d021e017806300ba0dec1f6853e80eb025c46c4069818a03ec706403d818233d2009c3f70b9a034c1a6819902fe0edc01780430141001e09088f111ee0c1c4794005800e01a40024007800e181c0028037071233441c583c3078a0ee4004801301320c640af85290e56000401e82df00ea06ec0d785f1010e08040f88206810f10741c68043097a005c4008e330816039c34f863f1306265c4ad897104da021a01ec0050132057c000838919a20e2c3958319002610741e083b905da093c25c8cf507860f140d781f1007902660028009000e181c1c48cd1094e10641e1840b0772050c191877506ea01d40dd85f10c7e026c04c800280eb01d40024013800a00241c48cd10832102c009409b87160e242df899e813318244ce4027883a102c08c4007800e00141c481bb004d01d61c48026800f001400380698712334420e81b519e9001e0028007071206bc013ccd1083a33d2003c389000a334420d83a10012001c0c187be800f0014003838919a2107420d83a1004e253c4a5895702be01a2013c38919a2106c1d0841d07860ee40b0815b12fa258c0a18001047217c40ca821f108d001e004840b0a1200141c48cd10832001c009c7750319001e004841b081618741c4800519a210641e183b912b6050c19187750be20dd431f400583b60f4c0dd8013000e001401389510bf61f5c18788e880d3000411c821f0f61009e0138007000a00241e981bb03b601a40f787b680d3009c0ed83d3036a06ec003800500d209b40f781e9011a06244bc890501060dc43e9402783b60f4c0da81bb000e001403480090f7e09b44bb802711dd01a64b3896912de18244768027861e1f5a003c01307a606bc0dd81b5057e106c1c583850816181c30e851b02be12ac000802712ce25344b4896f12ba23b42478595043e009412086ad0d521a64603871d0df2001c0cb829b0b4e13d4279809901360e442e3840702da05ac0e8402788360f4c0d781bb081618741c5851b036a009c1e183c503e2002403484d3040d01a600483c3077217c4103402788360f4c0dd840b0c3a0e2c28d83c1077212e4105400580260014000815f12ae0f4c0da896b12fa09b40dd899b00120e246de80050002057c1e981b5035e009c1e183c503e206ec1dc85f105b6242a002c3c3078a0f4c0da81af004e07c40e38013027e06ec0ed82bf00d200144b58211049e05ba034c95912a2253c4a589570b2a123c10f8007032623a435f869b00d2009414c8691061205444ad895309d203aa002c3d3035e0f0c1e281b5004e07c40dd83c1077201d411582eb000a04ea115c3c3078a07c425c8663120901d61e181c700120e241dc826d00ea259411585f11b7908ae1e183c503e212e4331890280eb09b410f80071831009e01380750001009e009800907a606bc0da815f12fa255c4b5896304da08ac013893084570f041dc8db7120e0baa108c3c107720bac0218d67122901d60ed83d3036a06ec0d7801300ea0f041dc8db704170bac05b813a80eb00241e183b900ea17c41008207816e07e2100c3c3077217c420d841d029e08e41c4896712de257410f87a90f62168c3d74075829e0594004824f007a0b8c03a894d02df05bc4b6407580ea081c0b5820111c9081e20d841d029e08e44a588b5043e1e4a100c41b083a053c11c826d02d6249c496892f043e0c244124075929e01d4477403d840200f4495817912fd0806494817912d900f60048201007a23aa100c41b083a053c11c821f0f4609b445a8792807b252c04488dc802704fc00483d3035e06ec0da82bf083a))) (q (ReplayFast.packedGroup 6 0x2ea20a1c36f0f9d04d612b8b5481eb26dc22e89b2819b08ac4f340939956145407a86d904d6197c04940bd84fe025c3ea40b187ea1f3a050c9f9187e05aa04dcb1513910226085823880c708a40e14047819a0992022cb57058a2d72021c43f0876073c08d404185d61f3a013cc0f18de3342008c3770f9d002673487ce800b0454013802d016e38cc00481f1149604d4019811503e2002400880b7004e018c525813505c200b402e804302d205940d78005027e011c0208c3f01c101060aa81fc8023009c08a802d016206d40b1817701120044022804102d213f40d588e301da00240f881591ab20f84205809b042e06941e785e91495026e08a802d016206d40b18177041203845254089804e045401680ed00b9011e0dc841704dd009e01385ef008e00240f88115016e01a410480e10d2a0282023c9a7022a06d40d5816902c60f845fa40338af602b2013c09b004e04540fb8033134e002410c8147045207ec024804702d206ec05e8089143e286c50c8a2704da072c2ca819c817b1b4c3f9404782be011a013c1f7022a02f401388e30066269c00481f10136050c558814700da08a456381cb0f4238f414180e115ad051e08a8163035e00ea0a1c1150092051c0fd81dd0075026e0fb8087006500ee01d8d58808f045405e80b7016200cc4d3800902c601b40fd804917ea08a40df849d008e069c09c81cd0bdd011e0b189a717ea08a40df849d045a01a2019c269021900260f881151b9e35ac2228423046e00cc0dd81af17c6186404d815f0a4e06d40e889a70092011c0a1820b001219c20e8c115046e00cc6b584230376026c0da852702be111430c8be31b9e06bc0f880430082050c1058009099e2b8c57381d1159908de6b58423082e10742228dcf00e107c6660841d021610e4223842300e206f6660810b022a06bc0da823703e2269c3fe80870ce207ac0de4237998200cc5f1803f008604540da810b035e07f604381eb037a29120f8c115006633045f1810b134e012404381f10ce107e62b5832883e306bc0da81eb0011076e471842483b3151c0c641d59866190a0e9cc6f0f9d071e0b48e3702c505f605b85f719ea1de46ef841d027a05f400b41a382c20c820bac0ad000503c615987ce81bf0fb43e740a58fee1f3a027c15502a6068a010c71501050076294852f0165003e007802102ce029400e8be100bd007600f844b0baa071a007c4390042003c00e8e7501e2013c6fd803f02ea16bc06f40f19cea007400783730042007c38884651cd216446688dfd00d61f3c65d815b01e239540d78230801300240ed41438012050a0e8c00903f9028600480a0839b00240fc41c98012144a0e3c0090e61071600483ee837b00246d4412b801204aa0d2c00917c904c6004813083430024403419b801221820b6c0090ec50536004863e824300243dc410d80121f02059c0090c6d02b6004863a8133002431e40878012097a034c00904c1017e004886e805f0024435401d8012003c0108373005e162c29d8539003a007c02782b307da32c41728cd1094e11fc3a981a104c21b6a027c04f06e6007c73a85670132096a027ce7500c500be00e8373005e056c00480ac805f107c301834103aa347a00ec01f003a013c607800f06e6013c01787ce809f1c7c2b98bda803b003c01083730b1614ec29c801f003a303c3e78373005f39d403180f0803b0acc1f682e519a2129c3fa8898801f0dcc653802f001e126c27181cd096e0d12007c00f06e6329c01781cc801f0dcc00784610776007419f400f8012003c036849b00420dcc223807d124a056c15d80470832107c210850500e6163422d83cf1a621ef423f859b1b69003e0178373004205942c0845f07e2018c1b98ca70e2200bc010849b09c60c74131842d0842117c1f8801f0236159c0da800e805f1c7c2b5837305660cfc1a284210e3e15ac1f6801f1cea046c0ba8dfd037630b417340218a4e0024027802f06e600842bb856304c2097c12288b70f9e007c38884c50332017c19f840d083e108422f823907e202940af842d0386028c2b387bf00d2021c3dc4069801201a43b24087821a0a2a02fc373004215dc1dd86fc809f0024017837304be329c206840f082236c4010856306e60cfc1e4831d0aee074c24a84fd13f2013a017c439005d013e27e87350d3a34a2017c373004215dc2b188b708be0fc403180090042158c1b9857708be0eec19f8421083e1b9c1f88ca7116e074c0178735023630540cc81ab0ace0742017c0090042158c1b9857708be0eec19f841f03920fc445b87cf005e015c02787c70ecd013e1b980210aee158c45b87cf003e1c447368b9b05862e82017c009024227ca010c087083e0dcc02f801f005e37ec3888e6d0f9e03c401081c90db605742c7853b034227ea010c009003e0dcc0178dfb0f9e017c3888e6d01e208640438421083e39d40ec8261038e013c2c980b3034a02940ce802113b2277416089da809f021c20f8421003e0dcc0178dfb0f9e017c3888e6d01e210e422f811f13f6057429d804f08ed047e0048db081e3002412f8121019902ce0048239046e0694130408786e6017c21c845f07761b9c00f802f1bf61c4473687cf067e0d042b4808702c6128408f800904be04840b64087982e148c08f405f805e0dcc2be856500be058c291808703e2) (q (ReplayFast.packedGroup 6 0x3341e780d7039a05ac00787ec819b238c1e6888d001f003c0d740c3829e2cda055c4ff097611fa032c017045e334200bc0ab019a005c0ce852f086a08fc21d8d8b0465005e05580cd0456005c032810d0fe6007c3f68189086a06743d9823b018603cc6c982708187030c3a140f38d6a1b2c359823b0bf210bc307850906460bc41d740cd8156007c253803704da03341d28268819b129c01b826d01e616e42de80ab003e1fb400b80650f6604cc1b28107019a04ac02b874903ea06f40c4823b1bd504ae00f87ed030e2752066c01f0fda0d9409984c90e8e1fbc02f81bd00ae08ec0664107803e0632079c4a7006e09b461680ab802e02ac0b081c9094e00dc58880f3087603e6098811881e7129c01b80c104da0aa2055c0170262001200bc0370886005c0558059015f02dc34740ab9cea005c22184a7006e019413686e918c603cc05d81b10d1e00fc055814d0f66021c14f40ab81762ebc07986e90f660c042948281112a02ac15287e904760a9a055cbaf0dd204ac54440178156005c22184a7006e0ab403288e304f602dc6fb868f020e03440dc86c304c2096c041818a8157110c25380370155005e22184a7006e005c055c26d017600f607c868e802f02ac29480650022005c2b980ae802f004401e80ab006e14a422184a7055a05940ad85810646083417c801682cb004401e85290886019421d88e304f60844212403d806e14a42538423007a09b40088488815f059460b812c815714a42218065112a038a00bc26103ce0f240dc847f002e02ac05740e381060a6a055c1b7035101960328037094e2c441b040658156019407188e3006e129c13d8b11021605cc2128313035f020c09640ab81c6056c044c0890bed01960718133045a01940b0815b087608e40d785f680cb04cc116803700ba00fc114827b11c6072c0ee80ab036a038c471827b021611ac2a08064836b14a42c584bb08aa059207cc037094e0ab40688c63017606dc07c418b806e129c13d82ad0ead050661f80b281c70b5414e82d5094e0bbc16781b50bfe108c20788e3006e09ec169825901be0294059814103f602ac1e780e303150b4e20782d285ab0b3c207819d05a735641b0813085a3063416542cf884600dc25382cd807a09b20a7c14f04621ecc10f821d16e10b1e2c287ec858714843d942c18182382215fc1a50fd90a7e5448a7b04362a32112c7b3053e089215dc1530f650a7e15d829e857b2cfc10d8b52828f051c13242bb8d0a087410d8b34856f28bc04589d6856b037c1f2826c82d72d1c0b58b7f16890ace5498a8f0a922a42156c0b107d609b2154c0110319038e1e580e304c10a8e00787ec83170174130401380261eca012c025142602340c68a76804b1fb42a9854b0a9e009454e8a9701d629d2012c7ed0a9e154c1b282a303160d7c0c68a7311fe240424a839d14ba28240ee8a6f004a1a84526815f02f229a2151c349031a04ba0c5c18b031a26aa0b6c36300ae05b411d85350eed05b629a816c82ef05dc545429b9b26021c54641e7836a09820a3c365028d064e10c8d3a8123064c2c487ec805b15d42b9802b804628a408a8a4b01162724016803f175e0172011cb0f00462b3c048818c804702440c1802b1932008c056402b83060244059802385462ab40118b03092600ac57586070921008e15182a90046058c0758b0e80470a8c1548167093e008c7218d370229008e15182a902ce2c1c04880230e320c6c14d80ad161d02ae0dc84ef04c1008e1518aad090e0aa41518aad1586059c511849f1ae61a0c33280230602079a011c2a3155a008c00d826f006a00c41c78aa11382015c055409185520a8c0488b0e85470aa45758115035e0a8c01dc03b0f650aa6154815d00090aa615482ad056307640b442ad82b60012154c7ed14462bac1548acf02ba2c240ad8aad055a2c2c2758b0f0b022c1c4348d75022a1a1c18085070c9a140437d860916190ab62b98b0e8553060400242a78516007c01742a39586087c56e42a189de2312032c0650b161fb214fc2310f65082610487ec851b07ec146429d8a521222052c19d01490a6e06f819d08c108a617a82288533007c3f640eb8b020632073c0e701d50a5e2d488ac85270634002428f8fda0824147429187ee19ba0bec5290fd9041e05b8cf5020e110c47183a507ee08540be8ddf079a17242e5813d027e0d34395868f1c9e09b402c428f84ae03c412f428d836a097a144c1a7050703c4130422981e20d02027c229009d010e297804283df110c0f741458c82051213bc2bf070109be15f82a684db0afc156426b857e0aa2134c2bf09c9098617687ce84bf0b943e7425b86d21f3a12bc3710f9d08de16b87ce845b0b643e7422b853e1f3a10bc2d30f9d082e16887ce8413136c3e741fd85421f3a0fdc4d30f9d07c626c87ce83bb0b7c3e741d185c61f3a0e7c2d50f9d072e16e87ce80b301643e7405b80b61f3a0dfc3e70f9d06e615b87ce836b0ad43e741a787e61f3a0a2c4450a5e13845eb8cf5184e185a04ac32f033202540a240e781ce1a3a0a3c14713fd06961bd87ce833b0dd43e741779362022c50740d781ae1a3a0b5c5590a962d2202ac0550ba20732044c1af0111011617487cf02d605dc02289d282ef0b0416389d082d70ba43e78b5d13aa0b0c5ac41558632334a0a3cbb1058a) (ReplayFast.packedGroup 6 0x1260cc87b2807f151c05940398a8e0262000c9730002087c4af401f828213ba008c011033a39d4099801e806700fc64588c4803f00441b58083002200cc00f82d08067004422e8011003e0a4a008c019006600444498161000900460088130806700cc0088131088600644498d5919362fca019c16300660aa2008c011006600f400c80b5027a00e2008c033007a02c400c8011009206e406880410032238c05b834d1c9e0f4c2968cdc8093110c057403d8886016402d80e68067021c221801904ee0bd419280330a5e05d405b852f19ea17dc07f87b31b26048c04286eb0d02019a019c1310066292c0438033088604c46ac8e7d1936006413b82f5064a0cd4002815d1b2601f4024803c8067110c00c808704ee0bd4192852f0065021e00c85291c9e02dc00c85290262224a040cb5b13ae0b145b4404f809e04e201ec0cd007901fe294802680e3003c0d1406d8bd6179c508401d8bce0072013c0270641010e13e804280cf1fa411d802e80cb30fc25a84de80c7069c1464043829a00aa010c7ed00ce0d9473a80190042010c388807f028a09b40418031006a2a144d98e5500e1008624f849900420aca021c7ed00ce0d94223801900a2012c021845b1bba0ad2025c443031e30ac17a83c100960ae403e847f00da04240f780fd0b3a01943d98d9300c50146221851d00a1010e04180190fda019c1b28a851cea003c0218031006a26cc1558e550e3201c60b687b28087020c3f68365150a242473a844704da010c0a082a1136605b46ff87b280cf1fb400c825904aa020c012818d025e29c454980f50aa20774547406598aa021a031cb751706087c59d404d8462089201ecba7165a05e459e4037809a078c04f4019807a0064031845d006e050c0d2823700c900f603380370032050c031808308ba10e40d2819d088e2434038803d010d01c624f80cd1845019e01b80190286018c041845d087206940ce8447046e08b4032890d151a0b2c6c9816f0216384a032c0830fda15040818083153d018e0388037003206943f68143046e018c2a08ad080c700dc00c81a50319006601b822d039e0064115822f018237dc3d083a50bba09fc05e805d99e62f1a02ac5470159006600c800f00aa05a402e8037046e082c11681cf08e601942a38257017615d42c280ab0106243c52d8a9d121a02040a5806700c6052402681e503e5006600780550031035e73e828519e9017600780550946006600c805c8187086404340bb80aa00dc11b822d001e095c00c80830902128c05d80c302d2161452d40c3818605a40e185750b0a04dc05b868702621ac40728b1a818705a42c28a9c817705a4055c5470aea16145928b9110062ee4500850f1775020650a83b31a9e2cba00cc03704ae00442a38055046e003c15781690016003400c85750b0a020454d8a5b0bea1a1c35881ff0156121c26684ad177d02ae24184cd01ca12ac0a58b2e80cb0154007805d831a05a202ac0ab006e015412b805d00e204c418c80b900ca02b408486130dba01f40058154817302e47044071863201c202ec31900ba04c4038c2c102290176055849f006e015412b8319041602ec29886150c221ae402e8449001e31847048e6b031a01c205dc4f705f502ae055803700aa095c0c640ab806e015412b8319093e08b400782cb1a7600f40e34055806e08b418c837f0afe15ec02a4065823611140564063833e391202ec3891a6e0f4a01ec4451cde33f201bc05d015600dc031843f007a003c0b48cfd093e0652031c00f04de148c0b4403d806e02ac02e800f02d203bc24f85190af6006c0188735059500de055805d0afe16140318037007a128c00d800b001a019201bc00f006e059a01ec06300ba00f42bf80ab001e31840b380bb003600d40e440bb887e11d40ac81311935018e02e80630b0a15fc055803d001e059c0a980c304de128c05d40c3821602fe21f8e7101f102ee135800b006a070c0cc807d1b2a2a32031c05d0afe02ac00780bb087e09ac1378167001a00d423a84a300c6056205dc0cd0156046c01a80c104d502ae02e803d001e0c5c13c858506da02ac08c8285023502ae08580e280bb00f40078383031a09e201ec439007a127c18c801b04de002c0068035017e33f422e8064807b10e401e819719fa00f40cb811508ba10e408d81091c2a0f4c0078167088e0f546c9808702b211e402e800b00cb01f414d405d89460d24136801b003e1fb42dc84dd174a1fe42a48812807b003c6168167087200f464d8d591bba056423a826c807b003c616816708ba00f404380371b260084546403d985a009c21c810b01ee041c135403784d609bc0068da2804f003c0b4401784ae1fb2007c00f002e334425380370036009c00b8cd1001e02ec2538037162200f2013c05917c639c2007c017048e005c66884a7006e006c0df8027162201940078d6f0286069402e80b308c5017622e818d00ab020c165400f80ca005c66884a7006e006c0df83a701822c44013827b001e015413081b90d1d015622f88990b6206c44718da700ba38cc27780b3015601540ad8dff010e364c0f581cd018629f202ac0550b1502ae26b80ab03d60336085808680ab01544fd400f80ca129c01b8b11002e334400d81bf08be0e9c060802704f6077410b80cd01d6003a066c57702e1003e22f81f911c6)))) (q (q (ReplayFast.packedGroup 6 0x1ffc012c6eb010a0902010c44501ed000e001801f802a1faa00bc01511a1000e00f8017002a00840018607085600a4012824d01c200745e386eb0dda021435386cb006600c4082802e806700a4410403180b202dc00b80cd027a0124252800f03062fec13a80ab02be056c2eb40258002007c0108017074a009444d81ad029e203a012c01f002e000c014842b00422f1c37586ed010a1a9c3658025020a0924017c09d0d8a08ec2fc80c913e90096010814f0f41000e0108017016e007401280f5074a000c0a78822800703d45e386ef0d9a1bac368808506ba10a408282490d8a0bcc1ef8823117623241d582910006014c0634025803a00945e380278dd6021467680b701a1009603a8bae8043017400e4017802a00bc00b802500422f1a00bc017004a2f1c375808519da053c02f402580020a2a00bc0010516000404b83db002e081422886eb010a33b40128121019a168421e80b11899009600083db002e081422880218dd602146e881a0802f025c2ee400387ee005c001401f83ea00543c2801f06ba009200fc015026200840c1801f15ad008600a8131030200941ae80230042005c1638087003204cc04d402580021dca010c0150262020c52182c71495007e01182c70009005600e844b0d7a10e400a80af0fe1005600a82a30fbd005615f80151cea0074049874a803b00043ec401580020a2c151819b057e32ac15f8e750db219ec0fa8e21179a028c0a240038002034c07884490412000c14485cd041e1cb4018834704b900460008c028007069c147400180e20044000800306ca0092001c011030e076453881d90022061c0008955004e1474296804b0105000601c800100aa004400181d9030e2d8a001c36500060004008803c8007005400f8003134a02340ec82b68007007c008801d002a051c0108003011e022c01582b70b8228540ae831b00d628ac51b821d01c50086008801d0042099401a80011b02004400e826503fa00e40788261016204c4021402186ca007e008801503b20ff200ac0730003360421a801105ea1c5418f852d001e007c01882b508c20054010819300d60002010c011086a0bd418f803102f608a473a88c48003004421a82f5063e007c01887150a5a0ad4230817b002a1d341fc845f00fa1de4084851d0a5a360c00e8039020600fc0a4813b022e11ac0d98000802b10d400882f5063e1c54296801f00620ad4230845f02f6003c28e803900420cf473a805900fa005415d814102c6039401f806b082a047406c40218022033a00fc021003e004421a82f5063e1c5429680e700b200d4166401f886a00e40088033020e0bd418f800f03d21c540c983f900d6052400f40338e2a14746124021803a004406f8282803f004421a82f5063e003c00e8177003e0cf406f8260803f0074008830106ca2e7451a8b3b049e2c8a00ec07101ae05f4221801f00220074010806d02c20292010c01f003a0764027401f803e076402d401f80b6007c01080510022110c22f83bb014a0d943948e75004e12540b284b3185600cc1fe4051803e016c027c18700222d8c1b282b7007b00f4098802a8043007c50a8a7900220d3a00fc065092a110c02d8039002201440a0802102c6003c2d28caf03ae1a9418f85371cfa07b42098063003e0184096402180ca110c02d8011009e0c7c03f8645004101fe02d807380720152027c073009d018e22d85e516f9007e01c801f0425016e027805b00c50196008802680b7004402d806502ce01cc273404f809e01c6008815280cb00440384063802201fa027c04f096600440288c24809f013c1b28011004b09540418024809f076406b8065009e110c0718059092a00440b180630d4a027c0568035021e07ec01080bf04d9018e06b8065009e0164008844301122424097851d092a05c418a80a101d6018c0c3813313a505c602c844303b50226221801101060bd40f688550c590196008815f001e1a94044404f83b2013c0c3816100220c0458f8bdd16ad013e22180e301ae07640b182bb006a147424a80390022061c381816100ca2d1425c822b009e07040e640d78022076401340398a5e004421d80390532035a01cc0110a5e11046408191007236040104039888200442978323046616d401c826282df037c12f401f8a8e007a027c04f0f6501fe03f87ec8087151c02140658a8e0192010c547004105b62a38d488283151c0a0408981121eca0b5c547070505a62a3837e804b151c0124095812a1eca0b2c54709b905862a38268805b00b43f640a181421eca0acc547038d05562a3817482a70a1c3f6414f847a1eca08ec11d0f6505362a38242819f151c067414b82de1eca0a4c2191b2503ee07d87b28277086409d41459caa1eca09ec17f0f6504e669c87ec80f701ec3d941378a4e1fb2095c5470d85048e10187b2823f151c288411b8cc21eca085cd590f65041e2a381c48207151c23d40ff8d161eca07ec547184503e62a3888281eb18843f640f38dea1eca077c54702e103ae1b087b281cf17dc3d940e5823e1eca071ccfd0f65034673587b2819b31943d940c18a8e13ea039c21900e502f63d985471c2502ee2a381e0816b373c3d940b39aae1eca057cca70fd902b617787b281572f9c3d9409f8c021eca04cc5ff0f65021e2c187ec80cf16043f6405b8af21fb202cc10b0f65) (q (ReplayFast.packedGroup 5 0x34005807c801b0034084806f01d201ca005c00b00e600440e98060802700740868183007e025c538400f821a007430380510026111c0178097007e10e40148059001e00645af895300cd003e00e810d005201640098439007e025c017844700a2181c0158b5f12a62d5c6108087007602f414a824d00da003a01dc01d021a025c015802f007e020c538402b8056020c0868097002608d4113402b803a04340148059002610e473a803f012e00bc22380510c0e050c015845d1bde256c610808702660202007ce7507461e02001c00f000500ae0098439021600a600e810d030608ec031814918f5004e00986070149004e3038025003a043411d802900b200ac10a8013003a0434028860700d209345d280f30085004e086802b030608ec303801280570074086823b00b2060c0148051026200ac58c811912362b5c48e805f015e057405981a70076077c034408d978e0072044c02516c501b6054801c80cb00746f38b5e80bf02bc05c404184c200640204013816e238c0698013019a04f404b800f027e256c5fd85bf013a01940468090809f04141298088808721340274029808600a446740438d7a00a6014824b178d00a630380e10052017c028860700b2221c021891d00562c6400c8121087e01b406040438086376a02fc05f005300a45e386ed0d961bac042843100a2024c4108241115a1e3c20287270199024e21880928183178c21980af037d02fe0888113011502f6078814302dd01b624e80650712022a030c49f00da018412840b981e202b2001c2b10005000600080b8817700040b680028037000400d40af800205ac00140ad800600040b440ab800600040ac40a582aa000a051c00300020532050c00101f5027e06e8002813b04ac001409b823e000a04bc1d90005024e3578002811f132c001408d8206000a045c003000203f2044c1270005021e00080f9000501fe001800101dd01d667c800280e700046694071865a000a036c0c10005019e00080bd0005019600080bb0005018e1fd800280c3000c0008d7080bb000419d405b8002140202acd81000501462868002809f0004384800280970d2c001404386b6000a01fc35f000500f61b380028073157400140338abe000a018c365000500be0c28002805b061c001402580aa000a00fc5610005005e1648002802b000c00081568007043400180db002a04c400b844502160454000801f002e04dc6b587210a0206ec09c802d058e019c061814900462aac57d8af515fa2be4510830b0251007e00b8445026e080430d4017802e005400180db045d005e000801700060f74102802508a1005e00b801f0006) (ReplayFast.packedGroup 4 0x432003c0070039003e007808e80570934086402980e20072011c30f00390086182801c803f0c3400e401b84ce0432009c04b0039004600788b0801b003c3c8400b84e60432004c01d174a28dc1878b9a800b0014000814301e2009404b810d001e060c56b8b51026202c4020805301da2d2c133809f0fd100160008143004a002404b8004801300740868001028604c400481f103f6074411b81830892025c16585d70156256c05d815f017e2dbc59982910ca205e45944009821a00740008237030601fc04b85d68007035402c809900920394010811b0129000600e810d007e060c224824d040e000400980030012025c00e810d001e00fc0c18b4f16ae075458f4009812e0074086803f030628b400e810d007e060c001824d00ee01e4032815f1662002433b88ad024a0404065864b0d26054427484f101462d8402e82c280130074086803f030601940af8b3116ae0c3c32e86f3014e014c02284c5013600e40bc8b268007043400e824d007e008c0c1810519da22bc33b865d0de6029c0298003008a064c5ab8065098a026c0af830f00722c9c0bc8b3080070074086803f030601ac0238b97098a0c3c00f40018026043400e8183007e093410380230892002c20784230006385424f808b006a000400d8611001204c2005c0030892))) (q (ReplayFast.packedGroup 3 0x402d8007014100ae0158026805300440a280970292009e008802d002a04d2006c149001e00440628105009e00a400688b8804b004421b8004802300740988011016a0012008c01d026200b406181490021007606d800e8023025c566400f800a0044007808d0dd60214222801d026200ba00ec005004e0232008c7eb001f39d43a5400d82860002002c0050062003405780010106009454a400d800a00c4006805700ea196c042801c800b004400a8005001e01540418a48801b39d4006401384460884370871302f200ca008c097000a004401680ad0111004601e80130021005e00b810c805f0a5c086401d8482) (q (ReplayFast.packedGroup 2 0x11745634007802200744718005000200a40168015000e00344618ba1160226244c5801908b22e6c0048a370046007c010852b02ba013459e801303662cb44fe8037097e2fa2006c1490001001e002800f0022188c000801700190006008800511c60094014809900b2048c03d802b016a052c0ae845d01fe) (ReplayFast.packedGroup 1 0x78007000209140168003001639dc359400383ee01a40018004800f030c000c011005a00540148001000e37b4013801b043637a40d58b41057a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok20922 : (runProg 6 (evenMask 217) (s20922,get4 s20922 0) p20922).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H4_R1_H1_R1_H1_R1_H1_R1.H1 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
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
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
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
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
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
  have Z883 := (m.sepC 17 (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1078 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1150 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1153 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1157 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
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
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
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
  have Z1413 := (m.sepC 27 (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1474 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1475 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1540 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1541 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1544 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1545 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1583 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1584 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1586 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1589 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1626 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1636 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1656 := (m.upC 31 1 [30, 27, 23] (by decide))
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
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1749 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1769 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1770 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1874 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1878 := (m.upC 35 1 [33, 43, 3] (by decide))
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
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1961 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1980 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1986 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1992 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2029 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2034 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2035 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2038 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2041 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
  have Z2052 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2053 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2056 := (m.upC 39 0 [38, 35, 7] (by decide))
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
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2102 := (m.sepC 40 (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2172 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2193 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2195 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2218 := (m.upC 42 0 [40, 10] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
  have Z2224 := (m.upC 42 0 [58, 10] (by decide))
  have Z2225 := (m.lowC 42 0 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [43, 40] (by decide))
  have Z2228 := (m.upC 42 1 [43, 34] (by decide))
  have Z2229 := (m.upC 42 1 [43, 58] (by decide))
  have Z2230 := (m.upC 42 1 [43, 10] (by decide))
  have Z2232 := (m.upC 42 1 [40, 34] (by decide))
  have Z2233 := (m.upC 42 1 [40, 58] (by decide))
  have Z2234 := (m.upC 42 1 [40, 10] (by decide))
  have Z2236 := (m.upC 42 1 [46, 58] (by decide))
  have Z2238 := (m.upC 42 1 [34, 58] (by decide))
  have Z2239 := (m.upC 42 1 [34, 10] (by decide))
  have Z2240 := (m.upC 42 1 [58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [43, 40, 46, 34, 58, 10] (by decide))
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
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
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
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2640 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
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
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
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
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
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
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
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
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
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
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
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
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z4309 := (m.poolC true [19, 62] [16] 0 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4311 := (m.poolC true [19, 62] [32] 0 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 24] [40] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [46] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 18] [40] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 24] [40] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [40] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 33] [40] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 39] [40] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 51] [40] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 15] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [40] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [46] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 24] [40] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 30] [46] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 39] [40] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 53] [40] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [40] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6254 := (m.poolC false [15, 27] [40] 1 0 (by decide))
  have Z6258 := (m.poolC false [15, 29] [40] 1 0 (by decide))
  have Z6270 := (m.poolC false [15, 39] [40] 1 0 (by decide))
  have Z6290 := (m.poolC false [15, 63] [40] 1 0 (by decide))
  have Z6292 := (m.poolC false [15, 63] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6354 := (m.poolC false [18, 23] [40] 1 0 (by decide))
  have Z6358 := (m.poolC false [18, 24] [40] 1 0 (by decide))
  have Z6362 := (m.poolC false [18, 27] [40] 1 0 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6374 := (m.poolC false [18, 33] [40] 1 0 (by decide))
  have Z6378 := (m.poolC false [18, 39] [40] 1 0 (by decide))
  have Z6386 := (m.poolC false [18, 53] [40] 1 0 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6418 := (m.poolC false [20, 30] [40] 1 0 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 24] [40] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [40] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6494 := (m.poolC false [24, 27] [40] 1 0 (by decide))
  have Z6502 := (m.poolC false [24, 30] [40] 1 0 (by decide))
  have Z6506 := (m.poolC false [24, 33] [40] 1 0 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6526 := (m.poolC false [24, 57] [40] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 33] [40] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 54] [40] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 57] [40] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 63] [40] 1 0 (by decide))
  have Z6570 := (m.poolC false [29, 30] [40] 1 0 (by decide))
  have Z6572 := (m.poolC false [29, 30] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6590 := (m.poolC false [29, 54] [40] 1 0 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6606 := (m.poolC false [30, 39] [40] 1 0 (by decide))
  have Z6625 := (m.poolC false [30, 63] [40] 0 0 (by decide))
  have Z6626 := (m.poolC false [30, 63] [40] 1 0 (by decide))
  have Z6630 := (m.poolC false [33, 39] [40] 1 0 (by decide))
  have Z6634 := (m.poolC false [33, 51] [40] 1 0 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6646 := (m.poolC false [33, 57] [40] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 53] [40] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [40] 1 0 (by decide))
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6698 := (m.poolC false [53, 63] [40] 1 0 (by decide))
  have Z6710 := (m.poolC false [57, 63] [40] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 30] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 15, 24] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 20, 23] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [15, 18, 24] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [15, 23, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [15, 24, 30] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [15, 24, 39] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [15, 30, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [15, 30, 57] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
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
  have Z7396 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [20, 30, 39] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 24, 63] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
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
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 27, 30] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 30, 39] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [30, 53, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [30, 54, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h8 h16 h20 h22 h63 h64 h70 h78 h79 h84 h87 h90 h94 h127
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u72 := (R u8 Z353 8)
  have u14 := (R u78 Z671 78)
  have u26 := (R u90 Z1307 90)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u17 := (R (R (R (R Z4309 u20 20) u63 63) u84 84) u127 127)
  have u81 := (R (R (R (R Z4310 u20 20) u63 63) u84 84) u127 127)
  have u33 := (R (R (R (R Z4311 u20 20) u63 63) u84 84) u127 127)
  have u97 := (R (R (R (R Z4312 u20 20) u63 63) u84 84) u127 127)
  have u15 := (R (R (R (R (R Z5207 u20 20) u63 63) u79 79) u84 84) u127 127)
  have u86 := (R (R (R (R (R Z5326 u20 20) u22 22) u63 63) u84 84) u127 127)
  have u23 := (R (R (R (R (R Z5339 u20 20) u63 63) u84 84) u87 87) u127 127)
  have u7 := (R u23 (R u15 (R u8 Z308 8) 15) 23)
  have u47 := (R u45 (R u43 (R u15 Z2395 15) 43) 45)
  have good : Claims4 f s20922 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z5666,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R (R Z1435 u20 20) u26 26),(R Z6877 u64 64),(R (R Z1435 u20 20) u26 26),(R (R Z1435 u20 20) u26 26)⟩,(R u45 Z2309 45),(R u109 Z3150 109)⟩,⟨⟨(R (R Z349 u72 72) u87 87),Z5805,(R (R Z349 u72 72) u87 87),(R (R Z349 u72 72) u87 87)⟩,⟨Z1668,(R Z7131 u7 7),Z1668,Z1668⟩,Z2522,Z3491⟩,⟨⟨(R u45 (R u15 Z631 15) 45),(R Z6124 u7 7),(R u45 (R u15 Z631 15) 45),(R u45 (R u15 Z631 15) 45)⟩,⟨Z1943,(R (R Z7376 u16 16) u64 64),Z1943,Z1943⟩,(R u113 Z2719 113),Z3800⟩,⟨⟨Z1201,(R Z6594 u94 94),Z1201,Z1201⟩,⟨(R Z2100 u72 72),Z7763,(R Z2100 u72 72),(R Z2100 u72 72)⟩,Z2884,(R (R Z5046 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z5706 u63 63) u127 127),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1474,(R (R Z6924 u16 16) u70 70),Z1474,Z1474⟩,(R u109 Z2326 109),Z3301⟩,⟨⟨Z455,(R (R Z5831 u63 63) u127 127),Z455,Z455⟩,⟨Z1769,(R Z7182 u16 16),Z1769,Z1769⟩,(R u113 Z2555 113),Z3581⟩,⟨⟨(R (R (R u15 Z747 15) u16 16) u47 47),Z6320,(R (R (R u15 Z747 15) u16 16) u47 47),(R (R (R u15 Z747 15) u16 16) u47 47)⟩,⟨(R Z1992 u70 70),(R (R Z7460 u64 64) u94 94),(R Z1992 u70 70),(R Z1992 u70 70)⟩,Z2772,Z3854⟩,⟨⟨(R u90 Z1287 90),(R (R Z6713 u7 7) u70 70),(R u90 Z1287 90),(R u90 Z1287 90)⟩,⟨Z2202,(R Z7807 u64 64),Z2202,Z2202⟩,Z2946,(R (R (R (R Z5362 u20 20) u63 63) u84 84) u127 127)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z5746 u63 63) u127 127),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R (R (R Z1544 u14 14) u22 22) u26 26),(R (R Z7053 u7 7) u16 16),(R (R (R Z1544 u14 14) u22 22) u26 26),(R (R (R Z1544 u14 14) u22 22) u26 26)⟩,(R u109 Z2363 109),Z3318⟩,⟨⟨(R u90 (R u78 Z504 78) 90),Z5858,(R u90 (R u78 Z504 78) 90),(R u90 (R u78 Z504 78) 90)⟩,⟨Z1849,(R Z7324 u16 16),Z1849,Z1849⟩,(R u113 Z2617 113),Z3633⟩,⟨⟨Z936,Z6430,Z936,Z936⟩,⟨Z2044,(R Z7642 u64 64),Z2044,Z2044⟩,(R (R Z2837 u87 87) u127 127),(R (R Z4944 u20 20) u84 84)⟩,⟨⟨(R (R u90 Z1356 90) u94 94),(R Z6773 u16 16),(R (R u90 Z1356 90) u94 94),(R (R u90 Z1356 90) u94 94)⟩,(R u107 Z2232 107),Z2999,(R (R (R (R Z5381 u20 20) u63 63) u84 84) u127 127)⟩⟩,⟨⟨⟨(R (R Z190 u72 72) u84 84),(R (R Z5773 u63 63) u127 127),(R (R Z190 u72 72) u84 84),(R (R Z190 u72 72) u84 84)⟩,⟨(R (R (R Z1623 u79 79) u87 87) u127 127),(R (R Z7086 u7 7) u94 94),(R (R (R Z1623 u79 79) u87 87) u127 127),(R (R (R Z1623 u79 79) u87 87) u127 127)⟩,Z2483,Z3412⟩,⟨⟨(R Z590 u16 16),Z6008,(R Z590 u16 16),(R Z590 u16 16)⟩,⟨Z1881,(R (R Z7353 u16 16) u94 94),Z1881,Z1881⟩,(R Z2677 u84 84),Z3719⟩,⟨⟨(R u86 Z1134 86),Z6506,(R u86 Z1134 86),(R u86 Z1134 86)⟩,⟨Z2066,Z7675,Z2066,Z2066⟩,(R Z2866 u64 64),(R (R Z5011 u63 63) u127 127)⟩,⟨⟨Z1399,Z6842,Z1399,Z1399⟩,(R u43 Z2251 43),(R Z3078 u64 64),(R (R Z5405 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),(R (R Z5679 u63 63) u127 127),(R (R (R u1 Z18 1) u17 17) u33 33),(R (R (R u1 Z18 1) u17 17) u33 33)⟩,⟨(R u90 Z1443 90),(R (R Z6889 u7 7) u70 70),(R u90 Z1443 90),(R u90 Z1443 90)⟩,(R u109 Z2313 109),Z3176⟩,⟨⟨(R u8 Z365 8),(R (R Z5810 u63 63) u127 127),(R u8 Z365 8),(R u8 Z365 8)⟩,⟨(R Z1672 u94 94),(R (R (R Z7144 u7 7) u64 64) u94 94),(R Z1672 u94 94),(R Z1672 u94 94)⟩,(R u49 Z2527 49),Z3498⟩,⟨⟨(R u109 (R u78 Z653 78) 109),(R Z6146 u7 7),(R u109 (R u78 Z653 78) 109),(R u109 (R u78 Z653 78) 109)⟩,⟨Z1956,(R Z7384 u16 16),Z1956,Z1956⟩,Z2734,Z3814⟩,⟨⟨(R u8 Z1221 8),(R Z6625 u64 64),(R u8 Z1221 8),(R u8 Z1221 8)⟩,⟨(R u109 (R u107 Z2129 107) 109),(R Z7777 u94 94),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,Z2888,Z5052⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z5716 u63 63) u127 127),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1503,(R (R (R Z6931 u16 16) u64 64) u70 70),Z1503,Z1503⟩,(R u45 Z2331 45),Z3305⟩,⟨⟨(R (R Z484 u14 14) u26 26),(R (R Z5836 u63 63) u127 127),(R (R Z484 u14 14) u26 26),(R (R Z484 u14 14) u26 26)⟩,⟨(R Z1779 u97 97),(R (R Z7298 u16 16) u94 94),(R Z1779 u97 97),(R Z1779 u97 97)⟩,Z2574,Z3598⟩,⟨⟨(R u78 Z815 78),Z6362,(R u78 Z815 78),(R u78 Z815 78)⟩,⟨Z1996,(R Z7511 u64 64),Z1996,Z1996⟩,(R u86 Z2776 86),Z3861⟩,⟨⟨(R u90 Z1335 90),(R Z6733 u7 7),(R u90 Z1335 90),(R u90 Z1335 90)⟩,⟨(R u43 Z2212 43),(R Z7822 u64 64),(R u43 Z2212 43),(R u43 Z2212 43)⟩,(R Z2971 u26 26),(R (R Z5367 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z5751 u63 63) u127 127),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u15 Z1575 15),(R (R Z7065 u7 7) u16 16),(R u15 Z1575 15),(R u15 Z1575 15)⟩,(R u109 (R u107 Z2419 107) 109),Z3324⟩,⟨⟨(R u43 (R u15 Z525 15) 43),(R (R Z5862 u63 63) u127 127),(R u43 (R u15 Z525 15) 43),(R u43 (R u15 Z525 15) 43)⟩,⟨Z1858,(R Z7333 u16 16),Z1858,Z1858⟩,Z2645,Z3641⟩,⟨⟨(R (R (R Z984 u81 81) u84 84) u87 87),(R Z6446 u64 64),(R (R (R Z984 u81 81) u84 84) u87 87),(R (R (R Z984 u81 81) u84 84) u87 87)⟩,⟨Z2049,Z7649,Z2049,Z2049⟩,Z2841,(R (R Z4950 u20 20) u84 84)⟩,⟨⟨Z1361,(R (R Z6778 u16 16) u64 64),Z1361,Z1361⟩,(R u107 Z2238 107),(R u107 Z3028 107),(R (R Z5385 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u1 Z200 1),Z5779,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1627,(R Z7095 u7 7),Z1627,Z1627⟩,(R u49 Z2490 49),Z3433⟩,⟨⟨Z603,(R Z6054 u70 70),Z603,Z603⟩,⟨Z1886,(R (R Z7363 u16 16) u94 94),Z1886,Z1886⟩,Z2681,Z3756⟩,⟨⟨(R (R u86 (R Z1147 u70 70) 86) u94 94),Z6542,(R (R u86 (R Z1147 u70 70) 86) u94 94),(R (R u86 (R Z1147 u70 70) 86) u94 94)⟩,⟨Z2076,(R Z7681 u64 64),Z2076,Z2076⟩,Z2870,Z5023⟩,⟨⟨Z1404,(R Z6851 u94 94),Z1404,Z1404⟩,(R u107 Z2271 107),Z3097,(R (R Z5410 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z5692 u63 63) u127 127),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u90 Z1451 90),(R (R Z6895 u7 7) u70 70),(R u90 Z1451 90),(R u90 Z1451 90)⟩,(R u109 Z2317 109),Z3186⟩,⟨⟨(R (R u8 (R Z377 u7 7) 8) u16 16),(R (R Z5815 u63 63) u127 127),(R (R u8 (R Z377 u7 7) 8) u16 16),(R (R u8 (R Z377 u7 7) 8) u16 16)⟩,⟨(R Z1677 u94 94),(R Z7159 u7 7),(R Z1677 u94 94),(R Z1677 u94 94)⟩,(R u49 Z2531 49),Z3522⟩,⟨⟨(R u78 Z698 78),Z6182,(R u78 Z698 78),(R u78 Z698 78)⟩,⟨Z1964,(R Z7388 u16 16),Z1964,Z1964⟩,(R Z2757 u22 22),Z3823⟩,⟨⟨(R (R Z1275 u17 17) u26 26),Z6638,(R (R Z1275 u17 17) u26 26),(R (R Z1275 u17 17) u26 26)⟩,⟨Z2172,(R (R Z7790 u64 64) u94 94),Z2172,Z2172⟩,Z2892,(R (R Z5056 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z5729,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z1513 u94 94),(R Z6993 u70 70),(R Z1513 u94 94),(R Z1513 u94 94)⟩,(R u45 Z2337 45),Z3309⟩,⟨⟨(R u90 (R u78 Z491 78) 90),Z5845,(R u90 (R u78 Z491 78) 90),(R u90 (R u78 Z491 78) 90)⟩,⟨(R u43 Z1789 43),(R Z7308 u16 16),(R u43 Z1789 43),(R u43 Z1789 43)⟩,(R u49 Z2588 49),Z3613⟩,⟨⟨(R (R Z828 u72 72) u79 79),Z6386,(R (R Z828 u72 72) u79 79),(R (R Z828 u72 72) u79 79)⟩,⟨Z2026,Z7572,Z2026,Z2026⟩,Z2781,Z3873⟩,⟨⟨(R u90 Z1342 90),(R Z6740 u7 7),(R u90 Z1342 90),(R u90 Z1342 90)⟩,⟨(R u43 Z2222 43),(R Z7836 u64 64),(R u43 Z2222 43),(R u43 Z2222 43)⟩,(R u90 Z2982 90),(R (R Z5371 u20 20) u84 84)⟩⟩,⟨⟨⟨Z139,Z5759,Z139,Z139⟩,⟨(R u15 Z1584 15),(R (R Z7073 u7 7) u94 94),(R u15 Z1584 15),(R u15 Z1584 15)⟩,(R (R (R Z2458 u16 16) u47 47) u64 64),Z3339⟩,⟨⟨(R u107 Z547 107),(R (R Z5868 u63 63) u127 127),(R u107 Z547 107),(R u107 Z547 107)⟩,⟨Z1864,(R Z7338 u16 16),Z1864,Z1864⟩,Z2660,Z3680⟩,⟨⟨(R (R Z1067 u17 17) u22 22),Z6466,(R (R Z1067 u17 17) u22 22),(R (R Z1067 u17 17) u22 22)⟩,⟨(R u8 Z2058 8),(R (R Z7659 u64 64) u94 94),(R u8 Z2058 8),(R u8 Z2058 8)⟩,Z2847,Z4996⟩,⟨⟨Z1385,Z6822,Z1385,Z1385⟩,(R u43 Z2243 43),(R u107 Z3045 107),(R (R Z5392 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z237 65),(R (R Z5788 u63 63) u127 127),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R (R Z1649 u16 16) u64 64),(R Z7112 u7 7),(R (R Z1649 u16 16) u64 64),(R (R Z1649 u16 16) u64 64)⟩,(R u49 (R (R Z2505 u17 17) u33 33) 49),Z3460⟩,⟨⟨Z608,(R Z6074 u70 70),Z608,Z608⟩,⟨Z1890,(R (R Z7367 u16 16) u94 94),Z1890,Z1890⟩,(R u49 Z2694 49),Z3761⟩,⟨⟨(R u23 Z1153 23),(R Z6566 u64 64),(R u23 Z1153 23),(R u23 Z1153 23)⟩,⟨Z2081,Z7689,Z2081,Z2081⟩,Z2874,Z5034⟩,⟨⟨Z1410,Z6858,Z1410,Z1410⟩,(R u107 Z2275 107),Z3102,(R (R (R (R Z5416 u20 20) u63 63) u84 84) u127 127)⟩⟩⟩,⟨⟨⟨⟨Z35,(R (R Z5701 u63 63) u127 127),Z35,Z35⟩,⟨Z1466,(R (R Z6918 u16 16) u70 70),Z1466,Z1466⟩,(R u109 Z2322 109),(R Z3207 u94 94)⟩,⟨⟨(R u1 Z420 1),Z5826,(R u1 Z420 1),(R u1 Z420 1)⟩,⟨(R Z1754 u33 33),(R Z7164 u7 7),(R Z1754 u33 33),(R Z1754 u33 33)⟩,(R u113 Z2551 113),Z3557⟩,⟨⟨(R (R u78 (R Z721 u70 70) 78) u94 94),(R Z6270 u16 16),(R (R u78 (R Z721 u70 70) 78) u94 94),(R (R u78 (R Z721 u70 70) 78) u94 94)⟩,⟨Z1981,(R (R Z7394 u16 16) u64 64),Z1981,Z1981⟩,(R u86 Z2764 86),Z3831⟩,⟨⟨(R u90 Z1281 90),Z6674,(R u90 Z1281 90),(R u90 Z1281 90)⟩,⟨Z2178,Z7798,Z2178,Z2178⟩,(R u113 Z2928 113),(R (R Z5357 u20 20) u84 84)⟩⟩,⟨⟨⟨(R Z87 u70 70),(R (R Z5737 u63 63) u127 127),(R Z87 u70 70),(R Z87 u70 70)⟩,⟨(R Z1517 u94 94),(R (R Z7021 u64 64) u70 70),(R Z1517 u94 94),(R Z1517 u94 94)⟩,(R u109 (R u78 Z2359 78) 109),(R Z3313 u127 127)⟩,⟨⟨(R u78 Z498 78),(R (R Z5851 u63 63) u127 127),(R u78 Z498 78),(R u78 Z498 78)⟩,⟨(R u107 Z1827 107),(R Z7318 u16 16),(R u107 Z1827 107),(R u107 Z1827 107)⟩,(R u113 Z2605 113),Z3618⟩,⟨⟨(R (R (R Z906 u17 17) u20 20) u22 22),(R Z6414 u94 94),(R (R (R Z906 u17 17) u20 20) u22 22),(R (R (R Z906 u17 17) u20 20) u22 22)⟩,⟨Z2035,(R (R Z7604 u64 64) u94 94),Z2035,Z2035⟩,Z2816,Z3881⟩,⟨⟨(R u90 Z1349 90),Z6758,(R u90 Z1349 90),(R u90 Z1349 90)⟩,⟨(R u107 Z2226 107),(R Z7845 u64 64),(R u107 Z2226 107),(R u107 Z2226 107)⟩,(R u90 Z2988 90),(R (R Z5376 u20 20) u84 84)⟩⟩,⟨⟨⟨Z176,Z5764,Z176,Z176⟩,⟨(R (R Z1619 u79 79) u87 87),(R Z7079 u7 7),(R (R Z1619 u79 79) u87 87),(R (R Z1619 u79 79) u87 87)⟩,Z2479,Z3380⟩,⟨⟨(R Z559 u79 79),(R (R Z5872 u63 63) u127 127),(R Z559 u79 79),(R Z559 u79 79)⟩,⟨Z1876,(R (R Z7344 u16 16) u94 94),Z1876,Z1876⟩,Z2668,Z3688⟩,⟨⟨(R (R Z1094 u81 81) u87 87),Z6486,(R (R Z1094 u81 81) u87 87),(R (R Z1094 u81 81) u87 87)⟩,⟨(R u8 Z2062 8),Z7668,(R u8 Z2062 8),(R u8 Z2062 8)⟩,Z2856,Z5006⟩,⟨⟨Z1394,Z6832,Z1394,Z1394⟩,(R u43 Z2247 43),Z3067,(R (R (R (R Z5396 u20 20) u63 63) u84 84) u127 127)⟩⟩,⟨⟨⟨(R u8 Z260 8),(R (R Z5795 u63 63) u127 127),(R u8 Z260 8),(R u8 Z260 8)⟩,⟨Z1658,(R (R Z7117 u7 7) u64 64),Z1658,Z1658⟩,(R u113 Z2511 113),Z3465⟩,⟨⟨Z615,(R Z6094 u70 70),Z615,Z615⟩,⟨(R u109 Z1925 109),(R Z7372 u16 16),(R u109 Z1925 109),(R u109 Z1925 109)⟩,(R u113 Z2712 113),Z3769⟩,⟨⟨(R u23 Z1161 23),(R Z6578 u94 94),(R u23 Z1161 23),(R u23 Z1161 23)⟩,⟨Z2089,(R (R Z7740 u64 64) u94 94),Z2089,Z2089⟩,Z2879,Z5042⟩,⟨⟨Z1419,Z6870,Z1419,Z1419⟩,(R u45 Z2299 45),(R u45 Z3115 45),Z5659⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z5668,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R (R Z1437 u20 20) u26 26),(R Z6880 u64 64),(R (R Z1437 u20 20) u26 26),(R (R Z1437 u20 20) u26 26)⟩,(R u45 Z2310 45),(R u109 Z3151 109)⟩,⟨⟨(R (R (R Z350 u72 72) u79 79) u87 87),(R (R Z5806 u63 63) u127 127),(R (R (R Z350 u72 72) u79 79) u87 87),(R (R (R Z350 u72 72) u79 79) u87 87)⟩,⟨Z1669,(R Z7132 u7 7),Z1669,Z1669⟩,(R u49 Z2523 49),Z3493⟩,⟨⟨(R u45 (R u15 Z633 15) 45),(R Z6126 u7 7),(R u45 (R u15 Z633 15) 45),(R u45 (R u15 Z633 15) 45)⟩,⟨Z1949,(R Z7377 u16 16),Z1949,Z1949⟩,(R u113 Z2720 113),Z3810⟩,⟨⟨(R u23 (R u8 Z1209 8) 23),(R (R Z6598 u64 64) u94 94),(R u23 (R u8 Z1209 8) 23),(R u23 (R u8 Z1209 8) 23)⟩,⟨(R Z2101 u72 72),(R Z7770 u94 94),(R Z2101 u72 72),(R Z2101 u72 72)⟩,Z2885,Z5048⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z5707 u63 63) u127 127),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1475,(R (R Z6926 u16 16) u70 70),Z1475,Z1475⟩,(R u109 Z2327 109),Z3302⟩,⟨⟨Z459,Z5833,Z459,Z459⟩,⟨Z1770,(R (R Z7264 u64 64) u94 94),Z1770,Z1770⟩,(R u113 Z2556 113),Z3582⟩,⟨⟨(R (R (R u15 (R Z748 u7 7) 15) u16 16) u47 47),Z6350,(R (R (R u15 (R Z748 u7 7) 15) u16 16) u47 47),(R (R (R u15 (R Z748 u7 7) 15) u16 16) u47 47)⟩,⟨(R Z1993 u70 70),Z7462,(R Z1993 u70 70),(R Z1993 u70 70)⟩,(R u86 Z2773 86),Z3858⟩,⟨⟨Z1292,(R Z6725 u70 70),Z1292,Z1292⟩,⟨Z2203,(R Z7811 u64 64),Z2203,Z2203⟩,Z2958,(R (R Z5363 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z5747,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R (R (R Z1545 u14 14) u22 22) u26 26),(R (R Z7056 u7 7) u16 16),(R (R (R Z1545 u14 14) u22 22) u26 26),(R (R (R Z1545 u14 14) u22 22) u26 26)⟩,(R u109 (R u78 Z2364 78) 109),Z3320⟩,⟨⟨(R u90 Z505 90),(R (R Z5859 u63 63) u127 127),(R u90 Z505 90),(R u90 Z505 90)⟩,⟨Z1850,(R Z7326 u16 16),Z1850,Z1850⟩,Z2626,Z3635⟩,⟨⟨(R (R Z960 u17 17) u20 20),Z6434,(R (R Z960 u17 17) u20 20),(R (R Z960 u17 17) u20 20)⟩,⟨Z2046,Z7644,Z2046,Z2046⟩,(R (R Z2838 u87 87) u127 127),(R (R Z4946 u20 20) u84 84)⟩,⟨⟨(R (R u90 Z1358 90) u94 94),(R Z6774 u16 16),(R (R u90 Z1358 90) u94 94),(R (R u90 Z1358 90) u94 94)⟩,(R u107 Z2233 107),(R u43 Z3002 43),(R (R Z5382 u20 20) u84 84)⟩⟩,⟨⟨⟨(R (R Z192 u72 72) u84 84),Z5776,(R (R Z192 u72 72) u84 84),(R (R Z192 u72 72) u84 84)⟩,⟨(R (R (R Z1624 u79 79) u87 87) u127 127),(R Z7090 u7 7),(R (R (R Z1624 u79 79) u87 87) u127 127),(R (R (R Z1624 u79 79) u87 87) u127 127)⟩,Z2484,Z3415⟩,⟨⟨Z596,(R (R Z6032 u7 7) u70 70),Z596,Z596⟩,⟨Z1882,(R Z7354 u16 16),Z1882,Z1882⟩,(R Z2678 u84 84),Z3733⟩,⟨⟨(R (R u86 (R Z1142 u70 70) 86) u94 94),Z6518,(R (R u86 (R Z1142 u70 70) 86) u94 94),(R (R u86 (R Z1142 u70 70) 86) u94 94)⟩,⟨(R u8 Z2067 8),(R Z7677 u64 64),(R u8 Z2067 8),(R u8 Z2067 8)⟩,Z2867,Z5014⟩,⟨⟨Z1400,(R Z6847 u64 64),Z1400,Z1400⟩,(R u43 Z2252 43),Z3089,(R (R (R (R Z5407 u20 20) u63 63) u84 84) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z5682,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1445,(R (R Z6891 u7 7) u70 70),Z1445,Z1445⟩,(R u109 Z2314 109),(R Z3179 u64 64)⟩,⟨⟨(R u8 Z366 8),Z5811,(R u8 Z366 8),(R u8 Z366 8)⟩,⟨(R Z1673 u94 94),(R Z7146 u7 7),(R Z1673 u94 94),(R Z1673 u94 94)⟩,(R u49 Z2528 49),Z3500⟩,⟨⟨(R u109 (R u78 Z654 78) 109),(R Z6154 u7 7),(R u109 (R u78 Z654 78) 109),(R u109 (R u78 Z654 78) 109)⟩,⟨Z1959,(R Z7385 u16 16),Z1959,Z1959⟩,Z2745,Z3816⟩,⟨⟨(R u86 Z1242 86),(R Z6626 u64 64),(R u86 Z1242 86),(R u86 Z1242 86)⟩,⟨(R u109 (R u107 Z2140 107) 109),(R (R Z7781 u64 64) u94 94),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,Z2889,(R (R Z5053 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z5718,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1506,(R (R Z6970 u64 64) u70 70),Z1506,Z1506⟩,(R u45 Z2332 45),Z3306⟩,⟨⟨(R (R Z485 u14 14) u26 26),(R (R Z5837 u63 63) u127 127),(R (R Z485 u14 14) u26 26),(R (R Z485 u14 14) u26 26)⟩,⟨(R Z1780 u97 97),(R Z7299 u16 16),(R Z1780 u97 97),(R Z1780 u97 97)⟩,Z2575,Z3599⟩,⟨⟨(R u78 Z816 78),(R Z6366 u94 94),(R u78 Z816 78),(R u78 Z816 78)⟩,⟨(R (R Z2018 u7 7) u47 47),(R (R Z7538 u64 64) u94 94),(R (R Z2018 u7 7) u47 47),(R (R Z2018 u7 7) u47 47)⟩,(R u86 Z2778 86),Z3863⟩,⟨⟨(R u90 Z1336 90),(R Z6736 u7 7),(R u90 Z1336 90),(R u90 Z1336 90)⟩,⟨(R u43 Z2214 43),(R Z7829 u64 64),(R u43 Z2214 43),(R u43 Z2214 43)⟩,(R Z2972 u26 26),(R (R Z5368 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z5752 u63 63) u127 127),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u15 Z1578 15),(R (R (R Z7067 u7 7) u16 16) u64 64),(R u15 Z1578 15),(R u15 Z1578 15)⟩,Z2435,Z3325⟩,⟨⟨(R u43 (R u15 Z530 15) 43),(R (R Z5865 u63 63) u127 127),(R u43 (R u15 Z530 15) 43),(R u43 (R u15 Z530 15) 43)⟩,⟨Z1859,(R (R Z7334 u16 16) u94 94),Z1859,Z1859⟩,(R Z2650 u20 20),Z3653⟩,⟨⟨(R (R (R Z985 u81 81) u84 84) u87 87),Z6450,(R (R (R Z985 u81 81) u84 84) u87 87),(R (R (R Z985 u81 81) u84 84) u87 87)⟩,⟨Z2052,(R Z7651 u64 64),Z2052,Z2052⟩,Z2843,(R (R (R (R Z4951 u20 20) u63 63) u84 84) u127 127)⟩,⟨⟨Z1362,Z6787,Z1362,Z1362⟩,(R u107 Z2239 107),(R u107 Z3033 107),(R (R Z5387 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z231 65),(R (R Z5782 u63 63) u127 127),(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1630,(R Z7108 u7 7),Z1630,Z1630⟩,(R u49 Z2492 49),Z3434⟩,⟨⟨Z604,(R Z6058 u70 70),Z604,Z604⟩,⟨Z1887,(R (R Z7364 u16 16) u94 94),Z1887,Z1887⟩,(R u49 Z2682 49),Z3758⟩,⟨⟨(R u23 Z1149 23),Z6554,(R u23 Z1149 23),(R u23 Z1149 23)⟩,⟨Z2077,Z7682,Z2077,Z2077⟩,Z2871,Z5026⟩,⟨⟨Z1407,(R (R Z6855 u64 64) u94 94),Z1407,Z1407⟩,(R u107 Z2272 107),Z3098,(R (R (R (R Z5411 u20 20) u63 63) u84 84) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z5693,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u90 Z1452 90),(R (R Z6898 u7 7) u70 70),(R u90 Z1452 90),(R u90 Z1452 90)⟩,(R u109 Z2319 109),Z3195⟩,⟨⟨(R (R u8 (R Z378 u7 7) 8) u16 16),(R (R Z5816 u63 63) u127 127),(R (R u8 (R Z378 u7 7) 8) u16 16),(R (R u8 (R Z378 u7 7) 8) u16 16)⟩,⟨Z1731,(R Z7160 u7 7),Z1731,Z1731⟩,(R u49 Z2532 49),Z3524⟩,⟨⟨(R u78 Z710 78),(R Z6242 u16 16),(R u78 Z710 78),(R u78 Z710 78)⟩,⟨Z1970,(R Z7389 u16 16),Z1970,Z1970⟩,(R Z2759 u22 22),Z3826⟩,⟨⟨(R (R Z1276 u17 17) u26 26),Z6646,(R (R Z1276 u17 17) u26 26),(R (R Z1276 u17 17) u26 26)⟩,⟨Z2175,(R (R Z7793 u64 64) u94 94),Z2175,Z2175⟩,Z2893,(R (R Z5352 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z5731 u63 63) u127 127),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z1514 u94 94),(R (R (R Z7008 u64 64) u70 70) u94 94),(R Z1514 u94 94),(R Z1514 u94 94)⟩,(R u109 Z2356 109),Z3310⟩,⟨⟨(R u78 Z492 78),(R (R Z5846 u63 63) u127 127),(R u78 Z492 78),(R u78 Z492 78)⟩,⟨(R u107 Z1815 107),(R Z7309 u16 16),(R u107 Z1815 107),(R u107 Z1815 107)⟩,(R u113 Z2602 113),Z3614⟩,⟨⟨Z883,Z6402,Z883,Z883⟩,⟨Z2029,(R Z7577 u64 64),Z2029,Z2029⟩,Z2787,Z3874⟩,⟨⟨(R u90 Z1343 90),(R Z6742 u7 7),(R u90 Z1343 90),(R u90 Z1343 90)⟩,⟨(R u43 Z2223 43),Z7837,(R u43 Z2223 43),(R u43 Z2223 43)⟩,Z2984,(R (R (R (R Z5372 u20 20) u63 63) u84 84) u127 127)⟩⟩,⟨⟨⟨Z141,(R (R Z5760 u63 63) u127 127),Z141,Z141⟩,⟨(R u23 (R u15 Z1586 15) 23),(R Z7076 u7 7),(R u23 (R u15 Z1586 15) 23),(R u23 (R u15 Z1586 15) 23)⟩,(R (R (R Z2459 u16 16) u47 47) u64 64),Z3372⟩,⟨⟨(R u107 Z548 107),Z5869,(R u107 Z548 107),(R u107 Z548 107)⟩,⟨Z1866,(R Z7339 u16 16),Z1866,Z1866⟩,Z2662,Z3683⟩,⟨⟨(R u86 Z1076 86),Z6470,(R u86 Z1076 86),(R u86 Z1076 86)⟩,⟨(R u8 Z2059 8),Z7661,(R u8 Z2059 8),(R u8 Z2059 8)⟩,Z2850,Z4997⟩,⟨⟨Z1387,Z6823,Z1387,Z1387⟩,(R u43 Z2244 43),(R Z3047 u127 127),(R (R Z5393 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z239 65),Z5791,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R (R Z1650 u16 16) u64 64),(R Z7113 u7 7),(R (R Z1650 u16 16) u64 64),(R (R Z1650 u16 16) u64 64)⟩,(R u113 Z2506 113),Z3462⟩,⟨⟨Z610,(R Z6078 u70 70),Z610,Z610⟩,⟨(R u45 Z1892 45),(R (R (R Z7369 u16 16) u64 64) u94 94),(R u45 Z1892 45),(R u45 Z1892 45)⟩,(R u49 Z2699 49),Z3762⟩,⟨⟨(R u23 Z1155 23),(R Z6570 u94 94),(R u23 Z1155 23),(R u23 Z1155 23)⟩,⟨Z2083,(R (R Z7704 u64 64) u94 94),Z2083,Z2083⟩,Z2875,(R (R Z5035 u63 63) u127 127)⟩,⟨⟨Z1411,(R Z6862 u64 64),Z1411,Z1411⟩,(R u107 Z2276 107),Z3103,(R (R (R (R Z5417 u20 20) u63 63) u84 84) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z5703,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1467,(R (R Z6921 u16 16) u70 70),Z1467,Z1467⟩,(R u109 Z2323 109),(R Z3208 u94 94)⟩,⟨⟨(R u1 Z423 1),(R (R Z5827 u63 63) u127 127),(R u1 Z423 1),(R u1 Z423 1)⟩,⟨(R Z1755 u33 33),(R (R Z7166 u7 7) u64 64),(R Z1755 u33 33),(R Z1755 u33 33)⟩,(R u113 Z2552 113),Z3559⟩,⟨⟨(R (R u78 (R Z722 u70 70) 78) u94 94),(R (R Z6290 u16 16) u64 64),(R (R u78 (R Z722 u70 70) 78) u94 94),(R (R u78 (R Z722 u70 70) 78) u94 94)⟩,⟨Z1986,(R (R Z7396 u16 16) u64 64),Z1986,Z1986⟩,(R u86 Z2769 86),Z3842⟩,⟨⟨(R u90 Z1283 90),Z6694,(R u90 Z1283 90),(R u90 Z1283 90)⟩,⟨Z2193,(R Z7802 u64 64),Z2193,Z2193⟩,(R u113 Z2934 113),(R (R Z5358 u20 20) u84 84)⟩⟩,⟨⟨⟨Z88,Z5740,Z88,Z88⟩,⟨Z1523,(R (R Z7026 u64 64) u70 70),Z1523,Z1523⟩,(R u109 Z2360 109),(R Z3314 u127 127)⟩,⟨⟨(R u90 Z501 90),(R (R Z5852 u63 63) u127 127),(R u90 Z501 90),(R u90 Z501 90)⟩,⟨(R u107 Z1828 107),(R (R Z7319 u16 16) u64 64),(R u107 Z1828 107),(R u107 Z1828 107)⟩,(R u113 Z2612 113),Z3619⟩,⟨⟨(R (R (R Z908 u17 17) u22 22) u26 26),Z6418,(R (R (R Z908 u17 17) u22 22) u26 26),(R (R (R Z908 u17 17) u22 22) u26 26)⟩,⟨Z2038,Z7606,Z2038,Z2038⟩,Z2819,(R (R Z4940 u20 20) u84 84)⟩,⟨⟨(R u90 Z1353 90),(R Z6769 u16 16),(R u90 Z1353 90),(R u90 Z1353 90)⟩,⟨(R u107 Z2228 107),(R Z7847 u64 64),(R u107 Z2228 107),(R u107 Z2228 107)⟩,(R u90 Z2990 90),(R (R Z5378 u20 20) u84 84)⟩⟩,⟨⟨⟨Z182,(R (R Z5767 u63 63) u127 127),Z182,Z182⟩,⟨(R (R Z1620 u87 87) u127 127),(R (R Z7081 u7 7) u64 64),(R (R Z1620 u87 87) u127 127),(R (R Z1620 u87 87) u127 127)⟩,Z2480,Z3392⟩,⟨⟨Z565,Z5978,Z565,Z565⟩,⟨Z1877,(R Z7345 u16 16),Z1877,Z1877⟩,Z2671,Z3708⟩,⟨⟨(R u86 Z1122 86),(R Z6490 u64 64),(R u86 Z1122 86),(R u86 Z1122 86)⟩,⟨Z2063,(R Z7672 u64 64),Z2063,Z2063⟩,Z2859,Z5007⟩,⟨⟨Z1395,Z6833,Z1395,Z1395⟩,(R u43 Z2248 43),(R Z3073 u64 64),(R (R Z5399 u20 20) u84 84)⟩⟩,⟨⟨⟨(R (R Z272 u14 14) u22 22),Z5800,(R (R Z272 u14 14) u22 22),(R (R Z272 u14 14) u22 22)⟩,⟨Z1659,(R (R Z7127 u7 7) u64 64),Z1659,Z1659⟩,(R u113 Z2512 113),Z3467⟩,⟨⟨Z616,(R (R Z6108 u7 7) u16 16),Z616,Z616⟩,⟨(R u109 Z1930 109),(R Z7373 u16 16),(R u109 Z1930 109),(R u109 Z1930 109)⟩,(R u113 Z2713 113),Z3773⟩,⟨⟨(R u23 Z1163 23),(R Z6582 u94 94),(R u23 Z1163 23),(R u23 Z1163 23)⟩,⟨Z2092,Z7742,Z2092,Z2092⟩,Z2880,Z5043⟩,⟨⟨Z1420,Z6871,Z1420,Z1420⟩,(R u45 Z2301 45),(R u109 Z3137 109),Z5661⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z5670,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u90 Z1440 90),(R Z6883 u64 64),(R u90 Z1440 90),(R u90 Z1440 90)⟩,(R u45 Z2311 45),(R Z3153 u127 127)⟩,⟨⟨(R (R (R Z351 u72 72) u79 79) u87 87),Z5807,(R (R (R Z351 u72 72) u79 79) u87 87),(R (R (R Z351 u72 72) u79 79) u87 87)⟩,⟨Z1670,(R (R Z7139 u7 7) u94 94),Z1670,Z1670⟩,(R u49 Z2525 49),Z3495⟩,⟨⟨(R u45 (R u15 Z634 15) 45),(R (R Z6134 u7 7) u94 94),(R u45 (R u15 Z634 15) 45),(R u45 (R u15 Z634 15) 45)⟩,⟨Z1950,(R (R Z7382 u16 16) u64 64),Z1950,Z1950⟩,(R u113 Z2726 113),Z3811⟩,⟨⟨(R u23 Z1210 23),(R (R Z6600 u64 64) u94 94),(R u23 Z1210 23),(R u23 Z1210 23)⟩,⟨Z2102,(R (R Z7775 u64 64) u94 94),Z2102,Z2102⟩,Z2886,(R (R Z5050 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z5709,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1477,(R (R Z6928 u16 16) u70 70),Z1477,Z1477⟩,(R u109 Z2328 109),Z3303⟩,⟨⟨Z474,(R (R Z5834 u63 63) u127 127),Z474,Z474⟩,⟨Z1774,(R Z7293 u16 16),Z1774,Z1774⟩,(R u113 Z2557 113),Z3585⟩,⟨⟨(R (R (R u15 (R Z749 u7 7) 15) u16 16) u47 47),Z6354,(R (R (R u15 (R Z749 u7 7) 15) u16 16) u47 47),(R (R (R u15 (R Z749 u7 7) 15) u16 16) u47 47)⟩,⟨(R Z1994 u70 70),(R Z7482 u64 64),(R Z1994 u70 70),(R Z1994 u70 70)⟩,Z2774,Z3859⟩,⟨⟨Z1293,(R (R Z6730 u64 64) u70 70),Z1293,Z1293⟩,⟨Z2204,(R Z7814 u64 64),Z2204,Z2204⟩,Z2963,(R (R Z5364 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z5749 u63 63) u127 127),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1572,(R (R Z7060 u7 7) u16 16),Z1572,Z1572⟩,(R u109 (R u78 Z2365 78) 109),Z3322⟩,⟨⟨(R u43 (R u15 Z519 15) 43),Z5860,(R u43 (R u15 Z519 15) 43),(R u43 (R u15 Z519 15) 43)⟩,⟨Z1853,(R (R Z7331 u16 16) u64 64),Z1853,Z1853⟩,Z2628,Z3637⟩,⟨⟨Z982,Z6438,Z982,Z982⟩,⟨Z2047,Z7646,Z2047,Z2047⟩,(R (R Z2839 u87 87) u127 127),(R (R Z4947 u20 20) u84 84)⟩,⟨⟨(R (R u90 Z1359 90) u94 94),(R Z6775 u16 16),(R (R u90 Z1359 90) u94 94),(R (R u90 Z1359 90) u94 94)⟩,(R u107 Z2234 107),(R u43 Z3007 43),(R (R Z5383 u20 20) u84 84)⟩⟩,⟨⟨⟨(R (R Z193 u72 72) u84 84),Z5777,(R (R Z193 u72 72) u84 84),(R (R Z193 u72 72) u84 84)⟩,⟨Z1625,(R Z7091 u7 7),Z1625,Z1625⟩,Z2485,Z3417⟩,⟨⟨Z597,(R Z6046 u70 70),Z597,Z597⟩,⟨Z1884,(R (R Z7361 u16 16) u64 64),Z1884,Z1884⟩,(R Z2679 u84 84),Z3735⟩,⟨⟨(R (R u86 (R Z1145 u70 70) 86) u94 94),Z6526,(R (R u86 (R Z1145 u70 70) 86) u94 94),(R (R u86 (R Z1145 u70 70) 86) u94 94)⟩,⟨(R u8 Z2068 8),Z7678,(R u8 Z2068 8),(R u8 Z2068 8)⟩,Z2868,Z5018⟩,⟨⟨Z1401,(R Z6849 u94 94),Z1401,Z1401⟩,(R u107 Z2269 107),Z3095,(R (R Z5408 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z5685,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1446,(R (R (R Z6892 u7 7) u70 70) u94 94),Z1446,Z1446⟩,(R u109 Z2315 109),(R Z3181 u64 64)⟩,⟨⟨(R u8 Z369 8),(R (R Z5813 u63 63) u127 127),(R u8 Z369 8),(R u8 Z369 8)⟩,⟨(R Z1674 u94 94),(R (R Z7151 u7 7) u64 64),(R Z1674 u94 94),(R Z1674 u94 94)⟩,(R u49 Z2529 49),Z3517⟩,⟨⟨(R u109 Z663 109),(R (R Z6166 u7 7) u64 64),(R u109 Z663 109),(R u109 Z663 109)⟩,⟨Z1961,(R Z7386 u16 16),Z1961,Z1961⟩,Z2748,Z3817⟩,⟨⟨(R (R (R Z1252 u72 72) u84 84) u87 87),Z6630,(R (R (R Z1252 u72 72) u84 84) u87 87),(R (R (R Z1252 u72 72) u84 84) u87 87)⟩,⟨(R u109 (R u107 Z2141 107) 109),(R Z7782 u94 94),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,Z2890,Z5054⟩⟩,⟨⟨⟨(R u65 Z63 65),Z5722,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1507,(R Z6976 u70 70),Z1507,Z1507⟩,(R u45 Z2334 45),Z3307⟩,⟨⟨(R u78 Z486 78),Z5841,(R u78 Z486 78),(R u78 Z486 78)⟩,⟨(R Z1781 u97 97),(R Z7301 u16 16),(R Z1781 u97 97),(R Z1781 u97 97)⟩,(R u49 Z2576 49),Z3601⟩,⟨⟨(R u78 Z819 78),Z6374,(R u78 Z819 78),(R u78 Z819 78)⟩,⟨(R (R Z2020 u7 7) u47 47),(R Z7545 u64 64),(R (R Z2020 u7 7) u47 47),(R (R Z2020 u7 7) u47 47)⟩,(R u86 Z2779 86),Z3866⟩,⟨⟨(R u90 Z1337 90),(R Z6738 u7 7),(R u90 Z1337 90),(R u90 Z1337 90)⟩,⟨(R u43 Z2216 43),Z7833,(R u43 Z2216 43),(R u43 Z2216 43)⟩,(R u90 Z2976 90),(R (R Z5369 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z5756,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u23 (R u15 Z1580 15) 23),(R Z7070 u7 7),(R u23 (R u15 Z1580 15) 23),(R u23 (R u15 Z1580 15) 23)⟩,(R (R Z2456 u47 47) u64 64),Z3328⟩,⟨⟨(R u43 (R u15 Z531 15) 43),Z5866,(R u43 (R u15 Z531 15) 43),(R u43 (R u15 Z531 15) 43)⟩,⟨Z1862,(R Z7335 u16 16),Z1862,Z1862⟩,(R Z2651 u20 20),Z3654⟩,⟨⟨(R (R Z988 u81 81) u87 87),Z6454,(R (R Z988 u81 81) u87 87),(R (R Z988 u81 81) u87 87)⟩,⟨(R u8 Z2053 8),(R Z7652 u94 94),(R u8 Z2053 8),(R u8 Z2053 8)⟩,Z2844,Z4991⟩,⟨⟨Z1365,Z6800,Z1365,Z1365⟩,(R u107 Z2240 107),(R u107 Z3035 107),(R (R Z5388 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z232 65),(R (R Z5785 u63 63) u127 127),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1636,(R (R Z7109 u7 7) u94 94),Z1636,Z1636⟩,(R u49 Z2496 49),Z3437⟩,⟨⟨Z605,(R Z6062 u70 70),Z605,Z605⟩,⟨Z1888,(R (R Z7365 u16 16) u94 94),Z1888,Z1888⟩,(R u49 Z2687 49),Z3759⟩,⟨⟨(R u23 Z1150 23),Z6558,(R u23 Z1150 23),(R u23 Z1150 23)⟩,⟨Z2078,(R Z7684 u64 64),Z2078,Z2078⟩,Z2872,(R (R Z5028 u63 63) u127 127)⟩,⟨⟨Z1408,Z6856,Z1408,Z1408⟩,(R u107 Z2273 107),Z3100,(R (R (R (R Z5414 u20 20) u63 63) u84 84) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z5697 u63 63) u127 127),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u90 Z1455 90),(R (R (R Z6900 u7 7) u64 64) u70 70),(R u90 Z1455 90),(R u90 Z1455 90)⟩,(R u109 Z2320 109),Z3198⟩,⟨⟨Z406,(R (R Z5822 u63 63) u127 127),Z406,Z406⟩,⟨Z1742,(R (R Z7162 u7 7) u64 64),Z1742,Z1742⟩,(R u113 Z2549 113),Z3536⟩,⟨⟨(R (R u78 (R Z718 u70 70) 78) u94 94),(R Z6254 u16 16),(R (R u78 (R Z718 u70 70) 78) u94 94),(R (R u78 (R Z718 u70 70) 78) u94 94)⟩,⟨Z1975,(R (R Z7391 u16 16) u64 64),Z1975,Z1975⟩,(R Z2760 u22 22),Z3829⟩,⟨⟨(R (R Z1278 u17 17) u26 26),Z6658,(R (R Z1278 u17 17) u26 26),(R (R Z1278 u17 17) u26 26)⟩,⟨Z2176,(R (R Z7795 u64 64) u94 94),Z2176,Z2176⟩,(R u49 Z2902 49),(R (R Z5353 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z5732,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z1515 u94 94),(R Z7010 u70 70),(R Z1515 u94 94),(R Z1515 u94 94)⟩,(R u109 Z2357 109),(R Z3311 u127 127)⟩,⟨⟨(R u78 Z496 78),Z5847,(R u78 Z496 78),(R u78 Z496 78)⟩,⟨(R u107 Z1818 107),(R Z7312 u16 16),(R u107 Z1818 107),(R u107 Z1818 107)⟩,(R u113 Z2603 113),Z3615⟩,⟨⟨(R (R (R (R Z904 u17 17) u20 20) u22 22) u26 26),Z6406,(R (R (R (R Z904 u17 17) u20 20) u22 22) u26 26),(R (R (R (R Z904 u17 17) u20 20) u22 22) u26 26)⟩,⟨Z2032,(R Z7587 u64 64),Z2032,Z2032⟩,(R u23 Z2797 23),Z3875⟩,⟨⟨(R u90 Z1347 90),(R Z6743 u7 7),(R u90 Z1347 90),(R u90 Z1347 90)⟩,⟨(R u43 Z2224 43),(R Z7839 u64 64),(R u43 Z2224 43),(R u43 Z2224 43)⟩,(R u90 Z2985 90),(R (R Z5373 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u8 Z146 8),Z5762,(R u8 Z146 8),(R u8 Z146 8)⟩,⟨(R u23 (R u15 Z1589 15) 23),(R Z7077 u7 7),(R u23 (R u15 Z1589 15) 23),(R u23 (R u15 Z1589 15) 23)⟩,(R (R (R Z2460 u16 16) u47 47) u64 64),Z3375⟩,⟨⟨(R u107 Z554 107),(R (R Z5870 u63 63) u127 127),(R u107 Z554 107),(R u107 Z554 107)⟩,⟨Z1874,(R Z7340 u16 16),Z1874,Z1874⟩,Z2665,Z3684⟩,⟨⟨(R u86 Z1077 86),Z6472,(R u86 Z1077 86),(R u86 Z1077 86)⟩,⟨Z2060,(R Z7666 u64 64),Z2060,Z2060⟩,Z2852,(R (R Z5001 u63 63) u127 127)⟩,⟨⟨Z1388,Z6824,Z1388,Z1388⟩,(R u43 Z2245 43),Z3052,(R (R Z5394 u20 20) u84 84)⟩⟩,⟨⟨⟨(R Z244 u70 70),Z5792,(R Z244 u70 70),(R Z244 u70 70)⟩,⟨Z1656,(R Z7114 u7 7),Z1656,Z1656⟩,(R u113 Z2507 113),Z3463⟩,⟨⟨Z612,(R Z6082 u70 70),Z612,Z612⟩,⟨(R u109 Z1918 109),(R Z7370 u16 16),(R u109 Z1918 109),(R u109 Z1918 109)⟩,(R u49 Z2700 49),Z3763⟩,⟨⟨(R u23 Z1157 23),(R Z6572 u94 94),(R u23 Z1157 23),(R u23 Z1157 23)⟩,⟨Z2086,Z7706,Z2086,Z2086⟩,Z2876,Z5039⟩,⟨⟨Z1412,Z6863,Z1412,Z1412⟩,(R u107 Z2277 107),Z3104,Z5653⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R (R Z5704 u63 63) u127 127),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1468,(R (R Z6922 u16 16) u70 70),Z1468,Z1468⟩,(R u109 Z2324 109),(R Z3209 u94 94)⟩,⟨⟨(R u65 Z440 65),Z5828,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R Z1756 u33 33),(R (R Z7169 u7 7) u64 64),(R Z1756 u33 33),(R Z1756 u33 33)⟩,(R u113 Z2553 113),Z3575⟩,⟨⟨(R (R u78 (R Z723 u70 70) 78) u94 94),(R (R Z6292 u16 16) u64 64),(R (R u78 (R Z723 u70 70) 78) u94 94),(R (R u78 (R Z723 u70 70) 78) u94 94)⟩,⟨Z1990,(R (R Z7397 u16 16) u64 64),Z1990,Z1990⟩,(R u86 Z2770 86),Z3845⟩,⟨⟨(R u90 Z1284 90),(R Z6698 u64 64),(R u90 Z1284 90),(R u90 Z1284 90)⟩,⟨Z2195,Z7803,Z2195,Z2195⟩,(R u113 Z2937 113),(R (R Z5360 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z5742 u63 63) u127 127),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R (R (R Z1540 u14 14) u22 22) u26 26),(R (R Z7030 u64 64) u70 70),(R (R (R Z1540 u14 14) u22 22) u26 26),(R (R (R Z1540 u14 14) u22 22) u26 26)⟩,(R u109 Z2361 109),(R Z3315 u127 127)⟩,⟨⟨(R u90 (R u78 Z502 78) 90),Z5854,(R u90 (R u78 Z502 78) 90),(R u90 (R u78 Z502 78) 90)⟩,⟨(R Z1833 u97 97),(R Z7321 u16 16),(R Z1833 u97 97),(R Z1833 u97 97)⟩,(R u113 Z2614 113),Z3620⟩,⟨⟨(R u90 (R u86 Z926 86) 90),Z6422,(R u90 (R u86 Z926 86) 90),(R u90 (R u86 Z926 86) 90)⟩,⟨Z2041,(R Z7611 u64 64),Z2041,Z2041⟩,(R (R Z2835 u87 87) u127 127),(R (R Z4941 u20 20) u84 84)⟩,⟨⟨(R (R u90 Z1354 90) u94 94),(R (R Z6770 u16 16) u94 94),(R (R u90 Z1354 90) u94 94),(R (R u90 Z1354 90) u94 94)⟩,⟨(R u107 Z2229 107),(R Z7848 u64 64),(R u107 Z2229 107),(R u107 Z2229 107)⟩,(R u90 Z2991 90),(R (R Z5379 u20 20) u84 84)⟩⟩,⟨⟨⟨(R (R Z188 u72 72) u84 84),Z5769,(R (R Z188 u72 72) u84 84),(R (R Z188 u72 72) u84 84)⟩,⟨(R (R Z1621 u79 79) u127 127),(R Z7083 u7 7),(R (R Z1621 u79 79) u127 127),(R (R Z1621 u79 79) u127 127)⟩,Z2481,Z3395⟩,⟨⟨(R Z587 u16 16),Z5986,(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1878,(R Z7347 u16 16),Z1878,Z1878⟩,Z2675,Z3713⟩,⟨⟨(R u86 Z1125 86),Z6494,(R u86 Z1125 86),(R u86 Z1125 86)⟩,⟨(R u8 Z2064 8),Z7673,(R u8 Z2064 8),(R u8 Z2064 8)⟩,Z2863,Z5009⟩,⟨⟨Z1397,Z6834,Z1397,Z1397⟩,(R u43 Z2249 43),(R Z3075 u64 64),(R (R Z5400 u20 20) u84 84)⟩⟩,⟨⟨⟨(R (R (R Z347 u72 72) u79 79) u87 87),(R (R Z5801 u63 63) u127 127),(R (R (R Z347 u72 72) u79 79) u87 87),(R (R (R Z347 u72 72) u79 79) u87 87)⟩,⟨Z1660,(R (R Z7128 u7 7) u94 94),Z1660,Z1660⟩,(R u113 Z2515 113),Z3488⟩,⟨⟨Z617,(R Z6118 u7 7),Z617,Z617⟩,⟨(R u109 Z1931 109),(R Z7374 u16 16),(R u109 Z1931 109),(R u109 Z1931 109)⟩,(R u113 Z2714 113),Z3794⟩,⟨⟨(R u23 Z1166 23),(R Z6586 u94 94),(R u23 Z1166 23),(R u23 Z1166 23)⟩,⟨(R Z2097 u72 72),Z7755,(R Z2097 u72 72),(R Z2097 u72 72)⟩,Z2881,Z5044⟩,⟨⟨Z1423,Z6872,Z1423,Z1423⟩,(R u45 Z2306 45),(R u109 Z3139 109),(R (R Z5662 u63 63) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R (R Z5671 u63 63) u127 127),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u90 Z1442 90),(R (R (R Z6885 u7 7) u16 16) u70 70),(R u90 Z1442 90),(R u90 Z1442 90)⟩,(R (R u45 Z2312 45) u47 47),Z3158⟩,⟨⟨(R (R Z352 u79 79) u87 87),Z5809,(R (R Z352 u79 79) u87 87),(R (R Z352 u79 79) u87 87)⟩,⟨Z1671,(R (R Z7140 u7 7) u94 94),Z1671,Z1671⟩,(R u49 Z2526 49),Z3496⟩,⟨⟨(R u109 (R u78 Z651 78) 109),(R Z6140 u7 7),(R u109 (R u78 Z651 78) 109),(R u109 (R u78 Z651 78) 109)⟩,⟨Z1955,(R Z7383 u16 16),Z1955,Z1955⟩,Z2731,Z3813⟩,⟨⟨(R u23 (R u8 Z1211 8) 23),Z6606,(R u23 (R u8 Z1211 8) 23),(R u23 (R u8 Z1211 8) 23)⟩,⟨(R u45 (R u43 Z2103 43) 45),(R Z7776 u94 94),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,Z2887,Z5051⟩⟩,⟨⟨⟨(R u1 Z43 1),Z5715,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1489,(R (R Z6930 u16 16) u70 70),Z1489,Z1489⟩,(R u45 Z2330 45),Z3304⟩,⟨⟨(R (R Z480 u14 14) u26 26),Z5835,(R (R Z480 u14 14) u26 26),(R (R Z480 u14 14) u26 26)⟩,⟨(R Z1778 u97 97),(R Z7297 u16 16),(R Z1778 u97 97),(R Z1778 u97 97)⟩,(R u113 Z2558 113),Z3589⟩,⟨⟨(R (R u15 (R Z750 u7 7) 15) u47 47),Z6358,(R (R u15 (R Z750 u7 7) 15) u47 47),(R (R u15 (R Z750 u7 7) 15) u47 47)⟩,⟨(R Z1995 u70 70),Z7506,(R Z1995 u70 70),(R Z1995 u70 70)⟩,(R u86 Z2775 86),Z3860⟩,⟨⟨(R Z1306 u81 81),(R (R Z6732 u7 7) u16 16),(R Z1306 u81 81),(R Z1306 u81 81)⟩,⟨Z2206,(R Z7816 u64 64),Z2206,Z2206⟩,(R Z2968 u26 26),(R (R Z5366 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z125 65),Z5750,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u23 Z1574 23),(R (R Z7062 u7 7) u16 16),(R u23 Z1574 23),(R u23 Z1574 23)⟩,(R u109 (R u107 Z2409 107) 109),Z3323⟩,⟨⟨(R u43 Z522 43),(R (R Z5861 u63 63) u127 127),(R u43 Z522 43),(R u43 Z522 43)⟩,⟨Z1856,(R Z7332 u16 16),Z1856,Z1856⟩,Z2640,Z3639⟩,⟨⟨(R (R (R Z983 u81 81) u84 84) u87 87),Z6442,(R (R (R Z983 u81 81) u84 84) u87 87),(R (R (R Z983 u81 81) u84 84) u87 87)⟩,⟨Z2048,Z7648,Z2048,Z2048⟩,Z2840,(R (R Z4949 u20 20) u84 84)⟩,⟨⟨Z1360,(R Z6777 u16 16),Z1360,Z1360⟩,(R u107 Z2236 107),(R u43 Z3009 43),(R (R Z5384 u20 20) u84 84)⟩⟩,⟨⟨⟨Z194,(R (R Z5778 u63 63) u127 127),Z194,Z194⟩,⟨Z1626,(R Z7093 u7 7),Z1626,Z1626⟩,Z2486,Z3432⟩,⟨⟨Z602,(R Z6050 u70 70),Z602,Z602⟩,⟨Z1885,(R (R Z7362 u16 16) u94 94),Z1885,Z1885⟩,(R Z2680 u84 84),Z3737⟩,⟨⟨(R (R u86 (R Z1146 u70 70) 86) u94 94),(R Z6534 u94 94),(R (R u86 (R Z1146 u70 70) 86) u94 94),(R (R u86 (R Z1146 u70 70) 86) u94 94)⟩,⟨(R u8 Z2069 8),Z7679,(R u8 Z2069 8),(R u8 Z2069 8)⟩,Z2869,(R (R Z5020 u63 63) u127 127)⟩,⟨⟨Z1403,(R Z6850 u94 94),Z1403,Z1403⟩,(R u107 Z2270 107),Z3096,(R (R Z5409 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z5686 u63 63) u127 127),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1449,(R (R Z6893 u7 7) u70 70),Z1449,Z1449⟩,(R u109 Z2316 109),(R Z3182 u64 64)⟩,⟨⟨(R u8 Z372 8),Z5814,(R u8 Z372 8),(R u8 Z372 8)⟩,⟨(R Z1675 u94 94),(R Z7158 u7 7),(R Z1675 u94 94),(R Z1675 u94 94)⟩,(R u49 Z2530 49),Z3521⟩,⟨⟨(R u109 Z664 109),(R (R Z6168 u7 7) u64 64),(R u109 Z664 109),(R u109 Z664 109)⟩,⟨Z1962,(R (R Z7387 u16 16) u64 64),Z1962,Z1962⟩,(R Z2756 u22 22),Z3818⟩,⟨⟨Z1254,Z6634,Z1254,Z1254⟩,⟨Z2155,(R (R Z7786 u64 64) u94 94),Z2155,Z2155⟩,Z2891,(R (R Z5055 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z5724 u63 63) u127 127),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1510,(R (R Z6981 u64 64) u70 70),Z1510,Z1510⟩,(R u45 Z2335 45),Z3308⟩,⟨⟨(R u90 Z488 90),(R (R Z5842 u63 63) u127 127),(R u90 Z488 90),(R u90 Z488 90)⟩,⟨(R Z1782 u97 97),(R (R Z7306 u16 16) u64 64),(R Z1782 u97 97),(R Z1782 u97 97)⟩,(R u49 Z2579 49),Z3602⟩,⟨⟨Z822,Z6378,Z822,Z822⟩,⟨(R (R Z2021 u7 7) u47 47),(R Z7565 u64 64),(R (R Z2021 u7 7) u47 47),(R (R Z2021 u7 7) u47 47)⟩,(R u86 Z2780 86),Z3868⟩,⟨⟨(R u90 Z1341 90),(R (R Z6739 u7 7) u94 94),(R u90 Z1341 90),(R u90 Z1341 90)⟩,⟨(R u43 Z2218 43),Z7834,(R u43 Z2218 43),(R u43 Z2218 43)⟩,(R u90 Z2979 90),(R (R Z5370 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z5757,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u23 Z1583 23),(R Z7072 u7 7),(R u23 Z1583 23),(R u23 Z1583 23)⟩,(R (R Z2457 u16 16) u47 47),Z3337⟩,⟨⟨(R u107 Z542 107),(R (R Z5867 u63 63) u127 127),(R u107 Z542 107),(R u107 Z542 107)⟩,⟨Z1863,(R Z7337 u16 16),Z1863,Z1863⟩,(R Z2652 u20 20),Z3672⟩,⟨⟨Z1042,(R Z6458 u94 94),Z1042,Z1042⟩,⟨(R u8 Z2056 8),(R Z7654 u94 94),(R u8 Z2056 8),(R u8 Z2056 8)⟩,Z2846,Z4995⟩,⟨⟨Z1383,Z6812,Z1383,Z1383⟩,(R u107 Z2241 107),(R u107 Z3041 107),(R (R (R (R Z5389 u20 20) u63 63) u84 84) u127 127)⟩⟩,⟨⟨⟨(R u65 Z233 65),(R (R Z5787 u63 63) u127 127),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R (R Z1648 u16 16) u64 64),(R Z7111 u7 7),(R (R Z1648 u16 16) u64 64),(R (R Z1648 u16 16) u64 64)⟩,(R u49 Z2499 49),Z3439⟩,⟨⟨Z606,(R (R Z6066 u70 70) u94 94),Z606,Z606⟩,⟨Z1889,(R (R Z7366 u16 16) u94 94),Z1889,Z1889⟩,(R u49 Z2688 49),Z3760⟩,⟨⟨(R u23 Z1152 23),Z6562,(R u23 Z1152 23),(R u23 Z1152 23)⟩,⟨Z2080,(R Z7686 u64 64),Z2080,Z2080⟩,Z2873,Z5032⟩,⟨⟨Z1409,Z6857,Z1409,Z1409⟩,(R u107 Z2274 107),Z3101,(R (R Z5415 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),Z5700,(R (R (R u65 Z34 65) u81 81) u97 97),(R (R (R u65 Z34 65) u81 81) u97 97)⟩,⟨(R Z1464 u84 84),(R (R Z6917 u16 16) u70 70),(R Z1464 u84 84),(R Z1464 u84 84)⟩,(R u109 Z2321 109),(R Z3206 u94 94)⟩,⟨⟨(R u1 Z414 1),Z5823,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1749,(R Z7163 u7 7),Z1749,Z1749⟩,(R u113 Z2550 113),Z3553⟩,⟨⟨(R (R u78 Z720 78) u94 94),(R (R Z6258 u16 16) u94 94),(R (R u78 Z720 78) u94 94),(R (R u78 Z720 78) u94 94)⟩,⟨Z1980,(R Z7392 u16 16),Z1980,Z1980⟩,Z2763,Z3830⟩,⟨⟨(R (R Z1279 u17 17) u26 26),(R Z6670 u64 64),(R (R Z1279 u17 17) u26 26),(R (R Z1279 u17 17) u26 26)⟩,⟨Z2177,Z7797,Z2177,Z2177⟩,(R u113 Z2921 113),(R (R Z5355 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z5736,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z1516 u94 94),(R (R Z7015 u64 64) u70 70),(R Z1516 u94 94),(R Z1516 u94 94)⟩,(R u109 Z2358 109),(R Z3312 u127 127)⟩,⟨⟨(R u90 (R u78 Z497 78) 90),Z5850,(R u90 (R u78 Z497 78) 90),(R u90 (R u78 Z497 78) 90)⟩,⟨(R u107 Z1819 107),(R Z7316 u16 16),(R u107 Z1819 107),(R u107 Z1819 107)⟩,(R u113 Z2604 113),Z3616⟩,⟨⟨(R (R (R (R Z905 u17 17) u20 20) u22 22) u26 26),Z6410,(R (R (R (R Z905 u17 17) u20 20) u22 22) u26 26),(R (R (R (R Z905 u17 17) u20 20) u22 22) u26 26)⟩,⟨Z2034,Z7589,Z2034,Z2034⟩,(R Z2808 u63 63),Z3878⟩,⟨⟨(R u90 Z1348 90),(R (R Z6747 u7 7) u64 64),(R u90 Z1348 90),(R u90 Z1348 90)⟩,⟨(R (R u43 Z2225 43) u47 47),Z7843,(R (R u43 Z2225 43) u47 47),(R (R u43 Z2225 43) u47 47)⟩,(R u90 Z2987 90),(R (R Z5374 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u8 Z159 8),Z5763,(R u8 Z159 8),(R u8 Z159 8)⟩,⟨Z1599,(R Z7078 u7 7),Z1599,Z1599⟩,Z2478,Z3378⟩,⟨⟨(R u107 Z558 107),(R (R Z5871 u63 63) u127 127),(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1875,(R (R Z7342 u16 16) u64 64),Z1875,Z1875⟩,Z2666,Z3686⟩,⟨⟨(R u86 Z1078 86),Z6478,(R u86 Z1078 86),(R u86 Z1078 86)⟩,⟨Z2061,Z7667,Z2061,Z2061⟩,Z2853,Z5005⟩,⟨⟨Z1393,(R Z6828 u64 64),Z1393,Z1393⟩,(R u43 Z2246 43),Z3061,(R (R Z5395 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u8 Z251 8),Z5794,(R u8 Z251 8),(R u8 Z251 8)⟩,⟨Z1657,(R Z7115 u7 7),Z1657,Z1657⟩,(R u113 Z2508 113),Z3464⟩,⟨⟨Z614,(R Z6086 u70 70),Z614,Z614⟩,⟨(R u109 Z1924 109),(R Z7371 u16 16),(R u109 Z1924 109),(R u109 Z1924 109)⟩,(R u113 Z2708 113),Z3764⟩,⟨⟨(R u23 Z1159 23),(R Z6574 u94 94),(R u23 Z1159 23),(R u23 Z1159 23)⟩,⟨Z2087,(R Z7711 u64 64),Z2087,Z2087⟩,Z2877,Z5040⟩,⟨⟨Z1413,Z6869,Z1413,Z1413⟩,(R u107 Z2278 107),Z3105,Z5657⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z5705,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1471,(R (R (R Z6923 u16 16) u70 70) u94 94),Z1471,Z1471⟩,(R u109 Z2325 109),(R Z3210 u94 94)⟩,⟨⟨(R u65 Z446 65),Z5830,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1768,(R (R Z7171 u7 7) u64 64),Z1768,Z1768⟩,(R u113 Z2554 113),Z3578⟩,⟨⟨(R (R (R u15 (R Z746 u7 7) 15) u16 16) u47 47),Z6298,(R (R (R u15 (R Z746 u7 7) 15) u16 16) u47 47),(R (R (R u15 (R Z746 u7 7) 15) u16 16) u47 47)⟩,⟨(R Z1991 u70 70),Z7428,(R Z1991 u70 70),(R Z1991 u70 70)⟩,Z2771,Z3847⟩,⟨⟨(R u90 Z1286 90),(R Z6710 u64 64),(R u90 Z1286 90),(R u90 Z1286 90)⟩,⟨Z2201,Z7805,Z2201,Z2201⟩,Z2942,(R (R Z5361 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z5744,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R (R Z1541 u22 22) u26 26),(R (R Z7033 u64 64) u70 70),(R (R Z1541 u22 22) u26 26),(R (R Z1541 u22 22) u26 26)⟩,(R u109 (R u78 Z2362 78) 109),Z3316⟩,⟨⟨(R u78 Z503 78),(R (R Z5856 u63 63) u127 127),(R u78 Z503 78),(R u78 Z503 78)⟩,⟨Z1837,(R (R Z7323 u16 16) u94 94),Z1837,Z1837⟩,(R u113 Z2616 113),Z3632⟩,⟨⟨(R u90 (R u86 Z927 86) 90),Z6426,(R u90 (R u86 Z927 86) 90),(R u90 (R u86 Z927 86) 90)⟩,⟨Z2043,Z7637,Z2043,Z2043⟩,(R Z2836 u87 87),(R (R Z4942 u20 20) u84 84)⟩,⟨⟨(R (R u90 Z1355 90) u94 94),(R Z6771 u16 16),(R (R u90 Z1355 90) u94 94),(R (R u90 Z1355 90) u94 94)⟩,⟨(R u107 Z2230 107),(R Z7850 u64 64),(R u107 Z2230 107),(R u107 Z2230 107)⟩,Z2993,(R (R Z5380 u20 20) u84 84)⟩⟩,⟨⟨⟨(R Z189 u72 72),Z5770,(R Z189 u72 72),(R Z189 u72 72)⟩,⟨(R (R (R Z1622 u79 79) u87 87) u127 127),(R Z7085 u7 7),(R (R (R Z1622 u79 79) u87 87) u127 127),(R (R (R Z1622 u79 79) u87 87) u127 127)⟩,Z2482,Z3399⟩,⟨⟨(R Z588 u16 16),Z6006,(R Z588 u16 16),(R Z588 u16 16)⟩,⟨Z1879,(R (R Z7352 u16 16) u64 64),Z1879,Z1879⟩,(R Z2676 u84 84),Z3715⟩,⟨⟨(R u86 Z1128 86),Z6502,(R u86 Z1128 86),(R u86 Z1128 86)⟩,⟨(R u8 Z2065 8),Z7674,(R u8 Z2065 8),(R u8 Z2065 8)⟩,(R Z2864 u64 64),Z5010⟩,⟨⟨Z1398,Z6840,Z1398,Z1398⟩,(R u43 Z2250 43),(R Z3077 u64 64),(R (R (R (R Z5402 u20 20) u63 63) u84 84) u127 127)⟩⟩,⟨⟨⟨(R (R Z348 u72 72) u79 79),Z5804,(R (R Z348 u72 72) u79 79),(R (R Z348 u72 72) u79 79)⟩,⟨Z1661,(R Z7129 u7 7),Z1661,Z1661⟩,(R u113 (R (R Z2521 u81 81) u97 97) 113),Z3489⟩,⟨⟨Z618,(R Z6122 u7 7),Z618,Z618⟩,⟨(R Z1939 u97 97),(R Z7375 u16 16),(R Z1939 u97 97),(R Z1939 u97 97)⟩,(R u113 Z2718 113),Z3795⟩,⟨⟨(R u23 (R Z1171 u7 7) 23),(R Z6590 u94 94),(R u23 (R Z1171 u7 7) 23),(R u23 (R Z1171 u7 7) 23)⟩,⟨(R Z2099 u72 72),Z7756,(R Z2099 u72 72),(R Z2099 u72 72)⟩,Z2882,Z5045⟩,⟨⟨Z1432,(R Z6873 u64 64),Z1432,Z1432⟩,(R u45 Z2308 45),(R u109 Z3141 109),Z5663⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p20922 ok20922)
