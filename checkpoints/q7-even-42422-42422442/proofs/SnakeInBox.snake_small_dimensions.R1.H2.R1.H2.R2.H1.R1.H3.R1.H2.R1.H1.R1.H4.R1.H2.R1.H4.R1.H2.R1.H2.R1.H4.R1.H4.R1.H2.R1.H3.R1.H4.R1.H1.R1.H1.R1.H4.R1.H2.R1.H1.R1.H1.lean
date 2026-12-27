import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H1_R1_H1_R1_H4_R1_H2_R1_H1_R1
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
private def s37790 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3326257) (lf 1153014973027663892) (lf 57349)) (node (lf 3020234789) (lf 109962102554696) (lf 1099009164116344900) (lf 3020234789)) (node (lf 105015911276715) (lf 7527136360068471586846) (lf 105015911276715) (lf 105015911276715)) (node (lf 5973286937) (lf 918844280784126024) (lf 5973286937) (lf 5973286937))) (node (node (lf 110510650499207) (lf 3342697) (lf 8707718976887310499876) (lf 110510650499207)) (node (lf 1400875) (lf 756683910691487760) (lf 1400875) (lf 1400875)) (node (lf 4362592313) (lf 864783495485456424) (lf 4362592313) (lf 4362592313)) (node (lf 1990887) (lf 134155385421886) (lf 1990887) (lf 1990887))) (node (node (lf 1187857) (lf 864780748853870616) (lf 1153022671085568042) (lf 1187857)) (node (lf 105015105904807) (lf 6715326495137909162008) (lf 105015105904807) (lf 105015105904807)) (node (lf 8560262142083443753096) (lf 927836089292013612) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 7315693645) (lf 8707709954294892953608) (lf 7315693645) (lf 7315693645))) (node (node (lf 101715094462613) (lf 1008900885470511148) (lf 1098982774628925490) (lf 101715094462613)) (node (lf 105015777091763) (lf 7600959361861928157208) (lf 105015777091763) (lf 105015777091763)) (node (lf 44535388905489) (lf 900819989085880374) (lf 44535388905489) (lf 44535388905489)) (node (lf 16846315707) (lf 17180262412) (lf 16846315707) (lf 16846315707)))) (node (node (node (lf 1597579) (lf 3375425) (lf 1153029266679037972) (lf 1597579)) (node (lf 100617059377319) (lf 123151745450051) (lf 100617059377319) (lf 100617059377319)) (node (lf 499757) (lf 918821193858514974) (lf 499757) (lf 499757)) (node (lf 1827037) (lf 1008918473160163404) (lf 1827037) (lf 1827037))) (node (node (lf 7379454317793767399558) (lf 3375485) (lf 140753864261668) (lf 7379454317793767399558)) (node (lf 8633913991695749628042) (lf 8264925050528321617936) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 581699) (lf 1008898683964227624) (lf 581699) (lf 581699)) (node (lf 6778560549) (lf 134149545492488) (lf 6778560549) (lf 6778560549))) (node (node (lf 44533509398541) (lf 774708756708950046) (lf 828760191729549360) (lf 44533509398541)) (node (lf 26941189365777) (lf 7600815246673852039192) (lf 26941189365777) (lf 26941189365777)) (node (lf 59928551710733) (lf 7084387489496965791790) (lf 59928551710733) (lf 59928551710733)) (node (lf 1076488969238724782) (lf 1153049057083326472) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 1532059) (lf 1008913530592428078) (lf 1153024871048380472) (lf 1532059)) (node (lf 9076653869361651826838) (lf 1008889887468552216) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 114912724066449) (lf 7600923351756606799930) (lf 114912724066449) (lf 114912724066449)) (node (lf 3195139) (lf 134153035546636) (lf 3195139) (lf 3195139)))) (node (node (node (lf 13221568645) (lf 3457359) (lf 7231889378995314442276) (lf 13221568645)) (node (lf 57727112241189) (lf 6715299469142098378768) (lf 57727112241189) (lf 57727112241189)) (node (lf 69823350956063) (lf 7527046293573482151976) (lf 69823350956063) (lf 69823350956063)) (node (lf 794717) (lf 950373879711924232) (lf 794717) (lf 794717))) (node (node (lf 9887797121270329483274) (lf 878288798419763216) (lf 1153022670817132582) (lf 9887797121270329483274)) (node (lf 59927477755949) (lf 837748703581650960) (lf 59927477755949) (lf 59927477755949)) (node (lf 5302198343) (lf 7600878308063751618604) (lf 5302198343) (lf 5302198343)) (node (lf 16577798375) (lf 7674584199774221926408) (lf 16577798375) (lf 16577798375))) (node (node (lf 7748434236364146507923) (lf 107212987940894) (lf 134153035546672) (lf 7748434236364146507923)) (node (lf 7717969971) (lf 6715398552731947221016) (lf 7717969971) (lf 7717969971)) (node (lf 1062970472298815690) (lf 8265042160611307880494) (lf 1062970472298815690) (lf 1062970472298815690)) (node (lf 16846332147) (lf 801730896981164044) (lf 16846332147) (lf 16846332147))) (node (node (lf 4228112407) (lf 900822190994817082) (lf 7231979464182001549372) (lf 4228112407)) (node (lf 8120639513) (lf 7084324430306089467934) (lf 8120639513) (lf 8120639513)) (node (lf 12544200349672429731860) (lf 927843783457488954) (lf 12544200349672429731860) (lf 12544200349672429731860)) (node (lf 3211535) (lf 134156257165324) (lf 3211535) (lf 3211535)))) (node (node (node (lf 11208351879) (lf 3490139) (lf 6789203550022498926628) (lf 11208351879)) (node (lf 57728185999369) (lf 7379409277394614468624) (lf 57728185999369) (lf 57728185999369)) (node (lf 106115691307167) (lf 819747496795750440) (lf 106115691307167) (lf 106115691307167)) (node (lf 141302345441489) (lf 122607894986800) (lf 141302345441489) (lf 141302345441489))) (node (node (lf 96217938927759) (lf 1008885487811190800) (lf 801734195516145706) (lf 96217938927759)) (node (lf 1433647) (lf 8265060158517142978576) (lf 1433647) (lf 1433647)) (node (lf 57729796874249) (lf 864785692092792876) (lf 57729796874249) (lf 57729796874249)) (node (lf 15638012073) (lf 936823494652854280) (lf 15638012073) (lf 15638012073))) (node (node (lf 10268893319) (lf 107213659029544) (lf 134155988697136) (lf 10268893319)) (node (lf 4094107685) (lf 7084387477402337886232) (lf 4094107685) (lf 4094107685)) (node (lf 131405666967695) (lf 7527109351664846848054) (lf 131405666967695) (lf 131405666967695)) (node (lf 7986798647) (lf 828755793682972684) (lf 7986798647) (lf 7986798647))) (node (node (lf 4362280977) (lf 927847087293972544) (lf 1153051259596275772) (lf 4362280977)) (node (lf 67624059232307) (lf 6863008537417445982238) (lf 67624059232307) (lf 67624059232307)) (node (lf 2023635) (lf 7600977398250670227520) (lf 2023635) (lf 2023635)) (node (lf 3326245) (lf 1153024868229808142) (lf 3326245) (lf 3326245))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3506485) (lf 140747420860436) (lf 77978150488493595035746308)) (node (lf 125905692598437) (lf 112163272949836) (lf 1153049061915164752) (lf 125905692598437)) (node (lf 9224227824150620029082) (lf 864777997927317534) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 14564270233) (lf 927851480038883400) (lf 14564270233) (lf 14564270233))) (node (node (lf 92918464454789) (lf 3342701) (lf 8781532974780047196196) (lf 92918464454789)) (node (lf 90068884478223274941366282) (lf 7084324422609508073488) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 4362543153) (lf 8265042157312772997160) (lf 4362543153) (lf 4362543153)) (node (lf 1925315) (lf 134156258009196) (lf 1925315) (lf 1925315))) (node (node (lf 44531361898509) (lf 89620398899224) (lf 1098982774092054570) (lf 44531361898509)) (node (lf 131404458746027) (lf 7526983234382605828120) (lf 131404458746027) (lf 131404458746027)) (node (lf 5302214667) (lf 94566456393772) (lf 5302214667) (lf 5302214667)) (node (lf 15906726061) (lf 7674701293364533772296) (lf 15906726061) (lf 15906726061))) (node (node (lf 119309428007049) (lf 94568939765804) (lf 1099005864373452850) (lf 119309428007049)) (node (lf 105015777091751) (lf 900803496814116888) (lf 105015777091751) (lf 105015777091751)) (node (lf 114912858317001) (lf 918834387595395126) (lf 114912858317001) (lf 114912858317001)) (node (lf 208915397443644) (lf 134152364376076) (lf 208915397443644) (lf 208915397443644)))) (node (node (node (lf 1089541) (lf 3195205) (lf 1153051256911921172) (lf 1089541)) (node (lf 100617059360903) (lf 10939777108) (lf 100617059360903) (lf 100617059360903)) (node (lf 12953559213) (lf 927828393113272350) (lf 12953559213) (lf 12953559213)) (node (lf 1810587) (lf 1008918475173527628) (lf 1810587) (lf 1810587))) (node (node (lf 2885804043) (lf 3506557) (lf 828753594659766310) (lf 2885804043)) (node (lf 26941055131661) (lf 7084369458605781860368) (lf 26941055131661) (lf 26941055131661)) (node (lf 1663171) (lf 7084333445201925619756) (lf 1663171) (lf 1663171)) (node (lf 15638241445) (lf 7674485120582419595272) (lf 15638241445) (lf 15638241445))) (node (node (lf 5436219409) (lf 878301993499017246) (lf 140749434142768) (lf 5436219409)) (node (lf 35737416605737) (lf 756688308737998872) (lf 35737416605737) (lf 35737416605737)) (node (lf 59929625468997) (lf 837765196256067630) (lf 59929625468997) (lf 59929625468997)) (node (lf 17248936169) (lf 140753864032264) (lf 17248936169) (lf 17248936169))) (node (node (lf 12550627475) (lf 107214061682734) (lf 8781505964177399201848) (lf 12550627475)) (node (lf 3825655849) (lf 6420223629252828135454) (lf 3825655849) (lf 3825655849)) (node (lf 15101206729) (lf 864793391492759610) (lf 15101206729) (lf 15101206729)) (node (lf 3350935) (lf 140750239547404) (lf 3350935) (lf 3350935)))) (node (node (node (lf 882795696851320965) (lf 3391829) (lf 1153014974101405732) (lf 882795696851320965)) (node (lf 31338833174537) (lf 7526956208386795044880) (lf 31338833174537) (lf 31338833174537)) (node (lf 34638576082975) (lf 774711502937882664) (lf 34638576082975) (lf 34638576082975)) (node (lf 15101305037) (lf 16376291340) (lf 15101305037) (lf 15101305037))) (node (node (lf 25840603766799) (lf 878297594512916496) (lf 1153024869840420902) (lf 25840603766799)) (node (lf 59926403915789) (lf 7600923328666862616592) (lf 59926403915789) (lf 59926403915789)) (node (lf 13490512007) (lf 819749698637578284) (lf 13490512007) (lf 13490512007)) (node (lf 16577781927) (lf 6789149491433807593480) (lf 16577781927) (lf 16577781927))) (node (node (lf 5704425477) (lf 878297596123529256) (lf 134153169780784) (lf 5704425477)) (node (lf 133603213598867) (lf 783709903683698712) (lf 133603213598867) (lf 133603213598867)) (node (lf 44535523139655) (lf 8265060175009817395246) (lf 44535523139655) (lf 44535523139655)) (node (lf 9224480056519836713138) (lf 882795691481792524) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 105014031999119) (lf 927843788759089210) (lf 8560172059089269456956) (lf 105014031999119)) (node (lf 101717107875993) (lf 774706002963824670) (lf 101717107875993) (lf 101717107875993)) (node (lf 680007) (lf 1008908577555513402) (lf 680007) (lf 680007)) (node (lf 3490073) (lf 738668407435853838) (lf 3490073) (lf 3490073)))) (node (node (node (lf 7305658333200028598407) (lf 3440993) (lf 1153019372147982372) (lf 7305658333200028598407)) (node (lf 101716168335497) (lf 8264852992934283558928) (lf 101716168335497) (lf 101716168335497)) (node (lf 105015642808479) (lf 7084387486198430908456) (lf 105015642808479) (lf 105015642808479)) (node (lf 1153045214564942032) (lf 134155385323570) (lf 1153045214564942032) (lf 1153045214564942032))) (node (node (lf 113810124955787) (lf 89619862372368) (lf 1044928579018031146) (lf 113810124955787)) (node (lf 61026184060971) (lf 8265069165716397735952) (lf 61026184060971) (lf 61026184060971)) (node (lf 99135754527527676485861384) (lf 7527172396562072010796) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 7315742763) (lf 140746615554056) (lf 7315742763) (lf 7315742763))) (node (node (lf 10671546503) (lf 878301994438541356) (lf 134156391399472) (lf 10671546503)) (node (lf 1387141674337452068) (lf 837753099212242968) (lf 1387141674337452068) (lf 1387141674337452068)) (node (lf 8191291231262545068174) (lf 837769594705231926) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 66528440295481) (lf 1062942977795899404) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 1297071879068254224) (lf 1008911880586788928) (lf 1098986073969164350) (lf 1297071879068254224)) (node (lf 94902964506261946789871642) (lf 8264961087021922041886) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 1630359) (lf 918839885556187200) (lf 1630359) (lf 1630359)) (node (lf 3309863) (lf 1098992667817803790) (lf 3309863) (lf 3309863))))) (node (node (node (node (lf 1335429) (lf 3424567) (lf 8707691946493453205524) (lf 1335429)) (node (lf 1026913085091496068) (lf 112161125810252) (lf 1153051262549065832) (lf 1026913085091496068)) (node (lf 4362575931) (lf 900806792530427934) (lf 4362575931) (lf 4362575931)) (node (lf 761883) (lf 1008916274136907848) (lf 761883) (lf 761883))) (node (node (lf 92919001391241) (lf 3408249) (lf 1153035864822644772) (lf 92919001391241)) (node (lf 129204361732267) (lf 774698306382430224) (lf 129204361732267) (lf 129204361732267)) (node (lf 141300197744825) (lf 918826691014000680) (lf 141300197744825) (lf 141300197744825)) (node (lf 1597603) (lf 17181868255) (lf 1597603) (lf 1597603))) (node (node (lf 3288473615) (lf 1008889885857701912) (lf 8707800044979138199594) (lf 3288473615)) (node (lf 131403384938639) (lf 711652312061558808) (lf 131403384938639) (lf 131403384938639)) (node (lf 15772278987) (lf 6863008546213539004462) (lf 15772278987) (lf 15772278987)) (node (lf 1067481769849749676) (lf 7674728314962298044424) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 972878684850667656) (lf 837765199141748782) (lf 1153052358436831282) (lf 972878684850667656)) (node (lf 105015642841255) (lf 918817894920978456) (lf 105015642841255) (lf 105015642841255)) (node (lf 123709085573321) (lf 1008906378532257846) (lf 123709085573321) (lf 123709085573321)) (node (lf 208914457788476) (lf 1062950674377408524) (lf 208914457788476) (lf 208914457788476)))) (node (node (node (lf 4630585349) (lf 3424585) (lf 6789149506826970382372) (lf 4630585349)) (node (lf 8486322024707362447522) (lf 123156242088032) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 35738356244527) (lf 1008893186003435550) (lf 35738356244527) (lf 35738356244527)) (node (lf 1728667) (lf 113258154065998) (lf 1728667) (lf 1728667))) (node (node (lf 13624270987) (lf 3408255) (lf 7010564480006927826982) (lf 13624270987)) (node (lf 59926403964965) (lf 8264961079325340647440) (lf 59926403964965) (lf 59926403964965)) (node (lf 97926681115943859833552900) (lf 783720898799976492) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 16443547845) (lf 7674512142180183867400) (lf 16443547845) (lf 16443547845))) (node (node (lf 13959831694) (lf 900827138461597726) (lf 1062950674377408560) (lf 13959831694)) (node (lf 91880723694654925561987088) (lf 7084324427007554584600) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 100344827939109294114947084) (lf 7600923345159537033262) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 17248919761) (lf 140747017928716) (lf 17248919761) (lf 17248919761))) (node (node (lf 12617728148) (lf 918841538581725238) (lf 1153029269094957112) (lf 12617728148)) (node (lf 31339772715033) (lf 7379454321087469649950) (lf 31339772715033) (lf 31339772715033)) (node (lf 8265082710607389065360) (lf 8265042167208377647162) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 3227913) (lf 140750642249740) (lf 3227913) (lf 3227913)))) (node (node (node (lf 4764803079) (lf 3539285) (lf 855774093315014692) (lf 4764803079)) (node (lf 26940786647049) (lf 684626316250775568) (lf 26940786647049) (lf 26940786647049)) (node (lf 69823216672815) (lf 7084333443002902364200) (lf 69823216672815) (lf 69823216672815)) (node (lf 778319) (lf 1062972118612672548) (lf 778319) (lf 778319))) (node (node (lf 81604190059559036492267526) (lf 878304191582781456) (lf 1153029267886997542) (lf 81604190059559036492267526)) (node (lf 130304812884139) (lf 864770301748576272) (lf 130304812884139) (lf 130304812884139)) (node (lf 1646665) (lf 7600896322462261133356) (lf 1646665) (lf 1646665)) (node (lf 13282196222757368004648) (lf 1153012773199069192) (lf 13282196222757368004648) (lf 13282196222757368004648))) (node (node (lf 1237015) (lf 878304193193394216) (lf 1062957271447273520) (lf 1237015)) (node (lf 1089973376418857106) (lf 6863008534118911098904) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 61028197556295) (lf 1008901980485746734) (lf 61028197556295) (lf 61028197556295)) (node (lf 16443654372) (lf 1071946878649925644) (lf 16443654372) (lf 16443654372))) (node (node (lf 999903581552427150) (lf 1008913531397734458) (lf 8560226102284798001212) (lf 999903581552427150)) (node (lf 105565532897432) (lf 6715398556030482104350) (lf 105565532897432) (lf 105565532897432)) (node (lf 974871) (lf 1008908579568877626) (lf 974871) (lf 974871)) (node (lf 3440927) (lf 134149948440590) (lf 3440927) (lf 3440927)))) (node (node (node (lf 40134926016521) (lf 3539297) (lf 1098979475154468900) (lf 40134926016521)) (node (lf 128104447385737) (lf 6420223621556246741008) (lf 128104447385737) (lf 128104447385737)) (node (lf 864796144299262110) (lf 8264979106917989695528) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 876647) (lf 134154580066360) (lf 876647) (lf 876647))) (node (node (lf 113811198697607) (lf 878294296514854936) (lf 6936777505910978658346) (lf 113811198697607)) (node (lf 61027123601455) (lf 79172890951696) (lf 61027123601455) (lf 61027123601455)) (node (lf 128107668906181) (lf 900814491527741484) (lf 128107668906181) (lf 128107668906181)) (node (lf 16846282987) (lf 7674674271766769500168) (lf 16846282987) (lf 16846282987))) (node (node (lf 1677910037) (lf 878307491996762156) (lf 7674674294856513683506) (lf 1677910037)) (node (lf 1499191) (lf 7379562404179991855128) (lf 1499191) (lf 1499191)) (node (lf 1712209) (lf 864791189650931766) (lf 1712209) (lf 1712209)) (node (lf 1693419988264353848) (lf 101158828245004) (lf 1693419988264353848) (lf 1693419988264353848))) (node (node (lf 319523) (lf 105564056043584) (lf 1099008064202047550) (lf 319523)) (node (lf 105016045559987) (lf 7379535385880762466334) (lf 105016045559987) (lf 105016045559987)) (node (lf 6510288981) (lf 927847084810944576) (lf 6510288981) (lf 6510288981)) (node (lf 3244331) (lf 140753864081422) (lf 3244331) (lf 3244331))))) (node (node (node (node (lf 1335431) (lf 3440955) (lf 1098981673104015380) (lf 1335431)) (node (lf 88858040197222780681601030) (lf 113262784872526) (lf 1153052362329145452) (lf 88858040197222780681601030)) (node (lf 499771) (lf 7600977379558972555294) (lf 499771) (lf 499771)) (node (lf 1007691) (lf 1008916276150272072) (lf 1007691) (lf 1007691))) (node (node (lf 6198790635083801870468) (lf 3506553) (lf 1099008062457217060) (lf 6198790635083801870468)) (node (lf 6862972516324592599178) (lf 6715398548333900709904) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 140750441922748) (lf 1008898681950863400) (lf 140750441922748) (lf 140750441922748)) (node (lf 7047258181) (lf 846751500762972168) (lf 7047258181) (lf 7047258181))) (node (node (lf 26939175837705) (lf 107212585238552) (lf 1099008062859870250) (lf 26939175837705)) (node (lf 1071952929991475342) (lf 6715371531134182948888) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 1679437) (lf 819750795330633774) (lf 1679437) (lf 1679437)) (node (lf 16040943791) (lf 8707800026287440527368) (lf 16040943791) (lf 16040943791))) (node (node (lf 3959644171) (lf 918841538044854318) (lf 7674692312553558081592) (lf 3959644171)) (node (lf 7010591510958326464662) (lf 927825094578389016) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 123709085573265) (lf 1008906380545622070) (lf 123709085573265) (lf 123709085573265)) (node (lf 14093884494345342271550) (lf 882808885621522444) (lf 14093884494345342271550) (lf 14093884494345342271550)))) (node (node (node (lf 2483200005) (lf 3490125) (lf 6567806592340562624548) (lf 2483200005)) (node (lf 1384489) (lf 5829855753602429288464) (lf 1384489) (lf 1384489)) (node (lf 35738356211743) (lf 6715389554328785485864) (lf 35738356211743) (lf 35738356211743)) (node (lf 9224371956932425629850) (lf 123153356161108) (lf 9224371956932425629850) (lf 9224371956932425629850))) (node (node (lf 42334217707533) (lf 3539327) (lf 7010591501604692099110) (lf 42334217707533)) (node (lf 33538393350181) (lf 7527109330774125920272) (lf 33538393350181) (lf 33538393350181)) (node (lf 8412634141899923931268) (lf 6863008545114027376684) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7047274535) (lf 6125057697579801018376) (lf 7047274535) (lf 7047274535))) (node (node (lf 10403094675) (lf 1008913529518686238) (lf 882808885621522480) (lf 10403094675)) (node (lf 11215908654132681310224) (lf 774702704428941336) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 130306960629957) (lf 864786794422992942) (lf 130306960629957) (lf 130306960629957)) (node (lf 140753462198480) (lf 134150350864396) (lf 140753462198480) (lf 140753462198480))) (node (node (lf 120958896783508) (lf 107214598504502) (lf 1099008063799394360) (lf 120958896783508)) (node (lf 4362543129) (lf 756691607272882206) (lf 4362543129) (lf 4362543129)) (node (lf 1990867) (lf 918836584202731578) (lf 1990867) (lf 1990867)) (node (lf 3195149) (lf 1062977062656868364) (lf 3195149) (lf 3195149)))) (node (node (node (lf 10134560903) (lf 3473751) (lf 1062939679261065252) (lf 10134560903)) (node (lf 57727112224777) (lf 6420178585559972954128) (lf 57727112224777) (lf 57727112224777)) (node (lf 106115691405487) (lf 6863008542915004121128) (lf 106115691405487) (lf 106115691405487)) (node (lf 1827023) (lf 1004403883113906214) (lf 1827023) (lf 1827023))) (node (node (lf 113809185431691) (lf 900827137522073616) (lf 1153049059096592422) (lf 113809185431691)) (node (lf 129753983303844) (lf 8265042144118633463824) (lf 129753983303844) (lf 129753983303844)) (node (lf 57729796874309) (lf 837764097147093036) (lf 57729796874309) (lf 57729796874309)) (node (lf 15638257865) (lf 1153014972222357512) (lf 15638257865) (lf 15638257865))) (node (node (lf 3691241495) (lf 1008898686447255592) (lf 1062963868517138480) (lf 3691241495)) (node (lf 3825623061) (lf 819738700702728216) (lf 3825623061) (lf 3825623061)) (node (lf 100949364644900102929465358) (lf 1008901982499110958) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 8523817079) (lf 1044926379994693644) (lf 8523817079) (lf 8523817079))) (node (node (lf 6509813785) (lf 107214866989114) (lf 1099005865044541500) (lf 6509813785)) (node (lf 1531963) (lf 783713202218582046) (lf 1531963) (lf 1531963)) (node (lf 1777863) (lf 900825484228100160) (lf 1777863) (lf 1777863)) (node (lf 3178789) (lf 1098979473678073870) (lf 3178789) (lf 3178789)))) (node (node (node (lf 79791760605869320014209030) (lf 3178857) (lf 8560136017098110894116) (lf 79791760605869320014209030)) (node (lf 1044928033423917192) (lf 7527028265980833103888) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 35738356260921) (lf 7527136365566029725736) (lf 35738356260921) (lf 35738356260921)) (node (lf 1990885) (lf 1062965523153518652) (lf 1990885) (lf 1990885))) (node (node (lf 7600842263877932630150) (lf 819744752580083736) (lf 1153019372550635562) (lf 7600842263877932630150)) (node (lf 61026049810447) (lf 79173293899792) (lf 61026049810447) (lf 61026049810447)) (node (lf 7969930299079227113608) (lf 918828890037256236) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 15772246187) (lf 1153022668803866632) (lf 15772246187) (lf 15772246187))) (node (node (lf 31337759285257) (lf 927836092177694764) (lf 7010609522600271380530) (lf 31337759285257)) (node (lf 93696104730989123407855654) (lf 8265006119719660945432) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 53331750412361) (lf 7527172402059630149686) (lf 53331750412361) (lf 53331750412361)) (node (lf 2056315) (lf 114354578391052) (lf 2056315) (lf 2056315))) (node (node (lf 1368227) (lf 109964249694280) (lf 8707800059272789360708) (lf 1368227)) (node (lf 103916399648923) (lf 8264979101420431556638) (lf 103916399648923) (lf 103916399648923)) (node (lf 6510288969) (lf 1008911877701107776) (lf 6510288969) (lf 6510288969)) (node (lf 3178801) (lf 1153011674492731412) (lf 3178801) (lf 3178801)))))) (node (node (node (node (node (lf 90117) (lf 3375413) (lf 801722100888240148) (lf 90117)) (node (lf 2751766533) (lf 109964250038344) (lf 140753864523844) (lf 2751766533)) (node (lf 138001260109995) (lf 7600923336363444011038) (lf 138001260109995) (lf 138001260109995)) (node (lf 8120901657) (lf 8265060189303468556360) (lf 8120901657) (lf 8120901657))) (node (node (lf 92919001325703) (lf 3178861) (lf 8781505953182282924068) (lf 92919001325703)) (node (lf 32438747504683) (lf 6420241635954756255760) (lf 32438747504683) (lf 32438747504683)) (node (lf 4362592305) (lf 864783495888109608) (lf 4362592305) (lf 4362592305)) (node (lf 1892547) (lf 134154580164676) (lf 1892547) (lf 1892547))) (node (node (lf 9346855575561) (lf 878307490654584856) (lf 8707709972986590625834) (lf 9346855575561)) (node (lf 96218744414351) (lf 6862900447727854010392) (lf 96218744414351) (lf 96218744414351)) (node (lf 1663051) (lf 927836089694666796) (lf 1663051) (lf 1663051)) (node (lf 7315497005) (lf 1098981672298709000) (lf 7315497005) (lf 7315497005))) (node (node (lf 101715094446217) (lf 1008913530458210348) (lf 1153025970157371442) (lf 101715094446217)) (node (lf 101717107957927) (lf 900803493995544600) (lf 101717107957927) (lf 101717107957927)) (node (lf 53331750395921) (lf 900819989488533558) (lf 53331750395921) (lf 53331750395921)) (node (lf 16846250171) (lf 846774590507466764) (lf 16846250171) (lf 16846250171)))) (node (node (node (lf 1335443) (lf 3408193) (lf 1098992668220456980) (lf 1335443)) (node (lf 127005338443943) (lf 123158389325908) (lf 127005338443943) (lf 127005338443943)) (node (lf 106115557187757) (lf 927828390294700062) (lf 106115557187757) (lf 106115557187757)) (node (lf 1810643) (lf 112158239785036) (lf 1810643) (lf 1810643))) (node (node (lf 7379454317793767399556) (lf 3391869) (lf 7010528451209908797478) (lf 7379454317793767399556)) (node (lf 1417261) (lf 783705508053106704) (lf 1417261) (lf 1417261)) (node (lf 614467) (lf 92367433433128) (lf 614467) (lf 614467)) (node (lf 15906709733) (lf 140746615259144) (lf 15906709733) (lf 15906709733))) (node (node (lf 3288473609) (lf 878296495940796446) (lf 1044932977064558640) (lf 3288473609)) (node (lf 35737416622121) (lf 756688305919426584) (lf 35737416622121) (lf 35737416622121)) (node (lf 59928820162629) (lf 7379535394676855488558) (lf 59928820162629) (lf 59928820162629)) (node (lf 16040960233) (lf 1099008060578168840) (lf 16040960233) (lf 16040960233))) (node (node (lf 10671579283) (lf 95668451344430) (lf 7231979461982978293816) (lf 10671579283)) (node (lf 9076653868811560468630) (lf 1008889887871205400) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 15101206733) (lf 864793388674187322) (lf 15101206733) (lf 15101206733)) (node (lf 3227907) (lf 140750105313292) (lf 3227907) (lf 3227907)))) (node (node (node (lf 11074183301) (lf 3490127) (lf 8560054952304818077732) (lf 11074183301)) (node (lf 31339370061863) (lf 6862873421732043227152) (lf 31339370061863) (lf 31339370061863)) (node (lf 34638576148527) (lf 7600833269868454576168) (lf 34638576148527) (lf 34638576148527)) (node (lf 6241820749) (lf 1004417075240370184) (lf 6241820749) (lf 6241820749))) (node (node (lf 9887797121270128132100) (lf 774698303698001936) (lf 7010609516003201613862) (lf 9887797121270128132100)) (node (lf 59926672416781) (lf 837748703984304144) (lf 59926672416781) (lf 59926672416781)) (node (lf 4899528711) (lf 819749695819005996) (lf 4899528711) (lf 4899528711)) (node (lf 15638257863) (lf 8560027915313891016712) (lf 15638257863) (lf 15638257863))) (node (node (lf 1220629) (lf 774711505823563816) (lf 140750105313328) (lf 1220629)) (node (lf 102816619585683) (lf 6862972505321892069400) (lf 102816619585683) (lf 102816619585683)) (node (lf 1062970472097464516) (lf 900815591039369262) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 16443662515) (lf 828752495148040204) (lf 16443662515) (lf 16443662515))) (node (node (lf 4228112399) (lf 900827140340645946) (lf 8707718990081450033212) (lf 4228112399)) (node (lf 66524816023577) (lf 7379472335485979164702) (lf 66524816023577) (lf 66524816023577)) (node (lf 729159) (lf 8265069188806141919290) (lf 729159) (lf 729159)) (node (lf 3293455) (lf 140753326931980) (lf 3293455) (lf 3293455)))) (node (node (node (lf 13355835527) (lf 3318163) (lf 6936777502612443775012) (lf 13355835527)) (node (lf 101716168335525) (lf 7526983229984559317008) (lf 101716168335525) (lf 101716168335525)) (node (lf 105015911309487) (lf 8264961092519480180776) (lf 105015911309487) (lf 105015911309487)) (node (lf 9445746397716005191888) (lf 16376291376) (lf 9445746397716005191888) (lf 9445746397716005191888))) (node (node (lf 113810124972175) (lf 1008913528579162128) (lf 828755793683021866) (lf 113810124972175)) (node (lf 26941189349415) (lf 918813496874467344) (lf 26941189349415) (lf 26941189349415)) (node (lf 99135754527527676485877828) (lf 8265006130714777223212) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 1049465172316979368) (lf 1044909887320358920) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 12282175639) (lf 783720904101576748) (lf 140753058463792) (lf 12282175639)) (node (lf 4094107669) (lf 7379535382582227583000) (lf 4094107669) (lf 4094107669)) (node (lf 113813078204559) (lf 837769591886659638) (lf 113813078204559) (lf 113813078204559)) (node (lf 16577880247) (lf 846770192460890124) (lf 16577880247) (lf 16577880247))) (node (node (lf 6509764625) (lf 927848738507571264) (lf 140753864458300) (lf 6509764625)) (node (lf 34638576115755) (lf 7084369466302363254814) (lf 34638576115755) (lf 34638576115755)) (node (lf 1728663) (lf 918839882737614912) (lf 1728663) (lf 1728663)) (node (lf 3162407) (lf 1098982772213006350) (lf 3162407) (lf 3162407))))) (node (node (node (node (lf 1106053) (lf 3522869) (lf 8707664924895688933396) (lf 1106053)) (node (lf 774711505958748292) (lf 1008918477656555596) (lf 1153051260938453072) (lf 774711505958748292)) (node (lf 9224227824150619963546) (lf 864777998329970718) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 123159866572952) (lf 8265069196502723313736) (lf 123159866572952) (lf 123159866572952))) (node (node (lf 110510650499205) (lf 3482023) (lf 1153029267752779812) (lf 110510650499205)) (node (lf 90068884532266470469812234) (lf 7379472327789397770256) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 11806208975238779568176) (lf 900812292504485928) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 1925283) (lf 17181868115) (lf 1925283) (lf 1925283))) (node (node (lf 1140973577) (lf 107212584943640) (lf 1153025969620500522) (lf 1140973577)) (node (lf 131403384971407) (lf 7600770210677578252312) (lf 131403384971407) (lf 131403384971407)) (node (lf 13893214411) (lf 1008900882584829996) (lf 13893214411) (lf 13893214411)) (node (lf 15906676941) (lf 8560145008904202862600) (lf 15906676941) (lf 15906676941))) (node (node (lf 828746454143238280) (lf 107213927465004) (lf 1153049059901898802) (lf 828746454143238280)) (node (lf 135802505339063) (lf 7600977376260437671960) (lf 135802505339063) (lf 135802505339063)) (node (lf 123709085573325) (lf 918834387998048310) (lf 123709085573325) (lf 123709085573325)) (node (lf 208915397312572) (lf 140749434142732) (lf 208915397312572) (lf 208915397312572)))) (node (node (node (lf 872488965) (lf 3227973) (lf 140753864130580) (lf 872488965)) (node (lf 127005875364007) (lf 13087260756) (lf 127005875364007) (lf 127005875364007)) (node (lf 105565801365676) (lf 1008893184392724510) (lf 105565801365676) (lf 105565801365676)) (node (lf 2056415) (lf 112158642733132) (lf 2056415) (lf 2056415))) (node (node (lf 5033287691) (lf 3539325) (lf 1044926379994775590) (lf 5033287691)) (node (lf 59926672416811) (lf 7527091316375616405520) (lf 59926672416811) (lf 59926672416811)) (node (lf 1613893) (lf 7379481350381815316524) (lf 1613893) (lf 1613893)) (node (lf 16443613413) (lf 8559928836122088685576) (lf 16443613413) (lf 16443613413))) (node (node (lf 114908697059465) (lf 878304192522305566) (lf 846777889042399280) (lf 114908697059465)) (node (lf 26941055115281) (lf 6420241640352802766872) (lf 26941055115281) (lf 26941055115281)) (node (lf 59928551661581) (lf 837765196658720814) (lf 59928551661581) (lf 59928551661581)) (node (lf 17248936145) (lf 78068546912268) (lf 17248936145) (lf 17248936145))) (node (node (lf 12550627467) (lf 878304194132918326) (lf 1098982775031578680) (lf 12550627467)) (node (lf 3825655833) (lf 6715371534432717832222) (lf 3825655833) (lf 3825655833)) (node (lf 123709085524113) (lf 7527172404258653405242) (lf 123709085524113) (lf 123709085524113)) (node (lf 3514795) (lf 1044942872669356044) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1105927) (lf 3424597) (lf 801730896981262372) (lf 1105927)) (node (lf 57728185999399) (lf 7600743184681767469072) (lf 57728185999399) (lf 57728185999399)) (node (lf 69823216705583) (lf 774711503340535848) (lf 69823216705583) (lf 69823216705583)) (node (lf 1843421) (lf 1004393987374891044) (lf 1843421) (lf 1843421))) (node (node (lf 43432789811215) (lf 819734301515366416) (lf 1098982773823619110) (lf 43432789811215)) (node (lf 59927477723149) (lf 864770298930003984) (lf 59927477723149) (lf 59927477723149)) (node (lf 15503843527) (lf 7084387488397454164012) (lf 15503843527) (lf 15503843527)) (node (lf 15503777959) (lf 7674593206973476683784) (lf 15503777959) (lf 15503777959))) (node (node (lf 10268876947) (lf 819747502097350696) (lf 140750239547440) (lf 10268876947)) (node (lf 837769598262853778) (lf 8264925054926368129048) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 44535523139599) (lf 918829989548884014) (lf 44535523139599) (lf 44535523139599)) (node (lf 16443654372) (lf 936838887815544844) (lf 16443654372) (lf 16443654372))) (node (node (lf 999886538786652302) (lf 927848738104918074) (lf 8707746011679214305340) (lf 999886538786652302)) (node (lf 106115288604825) (lf 8264916051025648255006) (lf 106115288604825) (lf 106115288604825)) (node (lf 974931) (lf 102262635135034) (lf 974931) (lf 974931)) (node (lf 3522841) (lf 1098969578073276430) (lf 3522841) (lf 3522841)))) (node (node (node (lf 1122313) (lf 3473761) (lf 7010591500505180471332) (lf 1122313)) (node (lf 128105521160359) (lf 711647914015047696) (lf 128105521160359) (lf 128105521160359)) (node (lf 7084410014100092207262) (lf 7379535391378320605224) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 1153045214564909264) (lf 936849883133509688) (lf 1153045214564909264) (lf 1153045214564909264))) (node (node (lf 113811198697611) (lf 79173293465616) (lf 1062942977795948586) (lf 113811198697611)) (node (lf 34637904994343) (lf 927820696129224720) (lf 34637904994343) (lf 34637904994343)) (node (lf 128106595147973) (lf 7600959372857044434988) (lf 128106595147973) (lf 128106595147973)) (node (lf 7449960491) (lf 7674647250169005228040) (lf 7449960491) (lf 7449960491))) (node (node (lf 12282224791) (lf 837764099630121004) (lf 140753461166128) (lf 12282224791)) (node (lf 1387141674337452052) (lf 8264979098121896673304) (lf 1387141674337452052) (lf 1387141674337452052)) (node (lf 8781650092566125297806) (lf 7379562420672666271798) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 66527500640313) (lf 134151827439628) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 1297089471254298640) (lf 1008913531800387648) (lf 8560226103384309628990) (lf 1297089471254298640)) (node (lf 94905178124558541550665770) (lf 819742001653530654) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 2023575) (lf 927847081992372288) (lf 2023575) (lf 2023575)) (node (lf 3326247) (lf 1099005861957533710) (lf 3326247) (lf 3326247))))) (node (node (node (node (lf 1597573) (lf 3506487) (lf 1098979474080727060) (lf 1597573)) (node (lf 1026915284114751620) (lf 112163273293900) (lf 1099009166532264040) (lf 1026915284114751620)) (node (lf 35738222026797) (lf 8265042151815214858270) (lf 35738222026797) (lf 35738222026797)) (node (lf 680011) (lf 109959216529480) (lf 680011) (lf 680011))) (node (node (lf 110511187435657) (lf 3424633) (lf 8781695104366632828964) (lf 110511187435657)) (node (lf 102815948431499) (lf 8264916043329066860560) (lf 102815948431499) (lf 102815948431499)) (node (lf 141300197728441) (lf 918826691416653864) (lf 141300197728441) (lf 141300197728441)) (node (lf 8929278100447367282850) (lf 639585914816921608) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 5435957263) (lf 1008913529116033048) (lf 1153035865225297962) (lf 5435957263)) (node (lf 131404458745999) (lf 711652312464211992) (lf 131404458745999) (lf 131404458745999)) (node (lf 13893197963) (lf 7084369475098456277038) (lf 13893197963) (lf 13893197963)) (node (lf 1957999) (lf 1098986070345285640) (lf 1957999) (lf 1957999))) (node (node (lf 972878684850651272) (lf 878304193596047406) (lf 140753864376370) (lf 972878684850651272)) (node (lf 105015642841239) (lf 918817895323631640) (lf 105015642841239) (lf 105015642841239)) (node (lf 14027448521) (lf 100063611879478) (lf 14027448521) (lf 14027448521)) (node (lf 14093884496544902529118) (lf 134152767078412) (lf 14093884496544902529118) (lf 14093884496544902529118)))) (node (node (node (lf 1409392645) (lf 3457353) (lf 8560036937906308562980) (lf 1409392645)) (node (lf 8486285992611741450374) (lf 123158389571680) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 35738356244511) (lf 1008893186406088734) (lf 35738356244511) (lf 35738356244511)) (node (lf 2056395) (lf 1008919574282502222) (lf 2056395) (lf 2056395))) (node (node (lf 11476885643) (lf 3441023) (lf 8560090982201348735014) (lf 11476885643)) (node (lf 33538124898317) (lf 819734305072136208) (lf 33538124898317) (lf 33538124898317)) (node (lf 125907840344261) (lf 8264925065921484406828) (lf 125907840344261) (lf 125907840344261)) (node (lf 16443547813) (lf 8707529810309797806088) (lf 16443547813) (lf 16443547813))) (node (node (lf 114358941237384) (lf 918841536971112478) (lf 134152767078448) (lf 114358941237384)) (node (lf 11215908654132681343016) (lf 7379472332187444281368) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 100344827939109294114897932) (lf 864786791604420654) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 17248886993) (lf 738671705165299724) (lf 17248886993) (lf 17248886993))) (node (node (lf 14765211796) (lf 927848737836482614) (lf 1098992670636376120) (lf 14765211796)) (node (lf 66524279136297) (lf 756691604454309918) (lf 66524279136297) (lf 66524279136297)) (node (lf 696403) (lf 900822188109135930) (lf 696403) (lf 696403)) (node (lf 3293449) (lf 1044949469739221004) (lf 3293449) (lf 3293449)))) (node (node (node (lf 2617368583) (lf 3359063) (lf 882795691481890852) (lf 2617368583)) (node (lf 57727649128485) (lf 684626316653428752) (lf 57727649128485) (lf 57727649128485)) (node (lf 69823216672799) (lf 8264925063722461151272) (lf 69823216672799) (lf 69823216672799)) (node (lf 1040479) (lf 134154579902500) (lf 1040479) (lf 1040479))) (node (node (lf 81605370723237347941498886) (lf 864780748316999696) (lf 8560226090190170095654) (lf 81605370723237347941498886)) (node (lf 130304812884133) (lf 7527172381168909221904) (lf 130304812884133) (lf 130304812884133)) (node (lf 44535120453701) (lf 837764094328520748) (lf 44535120453701) (lf 44535120453701)) (node (lf 13282128667113555558440) (lf 6936741458422261956616) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 2080579607) (lf 900827139132686376) (lf 134153572483120) (lf 2080579607)) (node (lf 8929061901273685835922) (lf 7084369463003828371480) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 61028197523471) (lf 95665565368366) (lf 61028197523471) (lf 61028197523471)) (node (lf 16443654372) (lf 134151424737292) (lf 16443654372) (lf 16443654372))) (node (node (lf 8191210140077751713934) (lf 102265521111098) (lf 8707800054874742849596) (lf 8191210140077751713934)) (node (lf 101717040758936) (lf 6862972508620426952734) (lf 101717040758936) (lf 101717040758936)) (node (lf 103367511432038938879508502) (lf 102263038083130) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 3473695) (lf 140747018207246) (lf 3473695) (lf 3473695)))) (node (node (node (lf 40134926082057) (lf 3162467) (lf 1153022670682914852) (lf 40134926082057)) (node (lf 128105521160329) (lf 6715371526736136437776) (lf 128105521160329) (lf 128105521160329)) (node (lf 864796144030826654) (lf 837761897721184296) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 106994141370981130044981282) (lf 140749837066296) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 113811198828687) (lf 774708756306296856) (lf 7010564482205951082538) (lf 113811198828687)) (node (lf 61026184060943) (lf 79173293604880) (lf 61026184060943) (lf 61026184060943)) (node (lf 128106595131529) (lf 900814491930394668) (lf 128106595131529) (lf 128106595131529)) (node (lf 16040943819) (lf 8560117987306438590472) (lf 16040943819) (lf 16040943819))) (node (node (lf 3825410071) (lf 900814494413422636) (lf 8707691962986127622194) (lf 3825410071)) (node (lf 34638441930791) (lf 7527136356769936703512) (lf 34638441930791) (lf 34638441930791)) (node (lf 44535523156041) (lf 8265006136212335362102) (lf 44535523156041) (lf 44535523156041)) (node (lf 13872496543862660726840) (lf 103358119936012) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 352291) (lf 107215269642304) (lf 1099009163713691710) (lf 352291)) (node (lf 105016045559979) (lf 7527109338470707314718) (lf 105016045559979) (lf 105016045559979)) (node (lf 5973385289) (lf 1008911876090396736) (lf 5973385289) (lf 5973385289)) (node (lf 3309867) (lf 738671705970737172) (lf 3309867) (lf 3309867))))) (node (node (node (node (lf 1597575) (lf 3506491) (lf 1098982772615659540) (lf 1597575)) (node (lf 88859811120685952419553314) (lf 113262784921678) (lf 140753864851564) (lf 88859811120685952419553314)) (node (lf 4094124077) (lf 918821191039942686) (lf 4094124077) (lf 4094124077)) (node (lf 614427) (lf 109959619477576) (lf 614427) (lf 614427))) (node (node (lf 7379382255801213173892) (lf 3539321) (lf 1153051257985663012) (lf 7379382255801213173892)) (node (lf 8633913991695816810658) (lf 6862972500923845558288) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 140750441922744) (lf 92367030485032) (lf 140750441922744) (lf 140750441922744)) (node (lf 7047258149) (lf 855758700151930888) (lf 7047258149) (lf 7047258149))) (node (node (lf 44531361882121) (lf 89620399243288) (lf 1153051258388316202) (lf 44531361882121)) (node (lf 1071961176664260750) (lf 6862945483724127797272) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 44535388921925) (lf 8264961095818015064110) (lf 44535388921925) (lf 44535388921925)) (node (lf 16040911055) (lf 8781587002582412951560) (lf 16040911055) (lf 16040911055))) (node (node (lf 1302683) (lf 95668451049518) (lf 8560136028093227171896) (lf 1302683)) (node (lf 9076653869361651925158) (lf 1008889885857841176) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 14027448465) (lf 100064014827574) (lf 14027448465) (lf 14027448465)) (node (lf 115457101795695841518534718) (lf 936852081955274764) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))) (node (node (node (lf 4630814725) (lf 3359055) (lf 6789167521225479897124) (lf 4630814725)) (node (lf 26940786663461) (lf 6198790635077291409424) (lf 26940786663461) (lf 26940786663461)) (node (lf 69823350956087) (lf 6862963506918730334248) (lf 69823350956087) (lf 69823350956087)) (node (lf 1810525) (lf 123153758814292) (lf 1810525) (lf 1810525))) (node (node (lf 9887652990688889487364) (lf 684626312694005776) (lf 7674674288259443916838) (lf 9887652990688889487364)) (node (lf 26941055082509) (lf 7600896307069098344464) (lf 26941055082509) (lf 26941055082509)) (node (lf 1026930679425286276) (lf 7084369473998944649260) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 7449927719) (lf 738665108900970504) (lf 7449927719) (lf 7449927719))) (node (node (lf 12013707411) (lf 89620801847326) (lf 936852081955274800) (lf 12013707411)) (node (lf 11215908654132547092496) (lf 8264916047727113371672) (lf 11215908654132547092496) (lf 11215908654132547092496)) (node (lf 8707854109071898132676) (lf 7527172397661583638574) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 140753462165712) (lf 140747420631052) (lf 140753462165712) (lf 140753462165712))) (node (node (lf 14765490324) (lf 100066497904694) (lf 1153051259327840312) (lf 14765490324)) (node (lf 8120705081) (lf 6420241643651337650206) (lf 8120705081) (lf 8120705081)) (node (lf 1728659) (lf 8265060181606887161914) (lf 1728659) (lf 1728659)) (node (lf 3244301) (lf 1071984262045827084) (lf 3244301) (lf 3244301)))) (node (node (node (lf 11208302727) (lf 3490135) (lf 1071946878650023972) (lf 11208302727)) (node (lf 31339370061833) (lf 6715326490739862650896) (lf 31339370061833) (lf 31339370061833)) (node (lf 106115691405471) (lf 7084369471799921393704) (lf 106115691405471) (lf 106115691405471)) (node (lf 1826975) (lf 140748897542186) (lf 1826975) (lf 1826975))) (node (node (lf 87420906365063) (lf 918841536031588368) (lf 1153051258119880742) (lf 87420906365063)) (node (lf 129754989961386) (lf 900799098364952592) (lf 129754989961386) (lf 129754989961386)) (node (lf 44535120437257) (lf 7379562415175108132908) (lf 44535120437257) (lf 44535120437257)) (node (lf 15638257833) (lf 828737101985349640) (lf 15638257833) (lf 15638257833))) (node (node (lf 3691175943) (lf 1008913530189774888) (lf 134154377887792) (lf 3691175943)) (node (lf 4094058533) (lf 8264961083723387158552) (lf 4094058533) (lf 4094058533)) (node (lf 100949364644900102929432590) (lf 95665968316462) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 8121147447) (lf 134151558971404) (lf 8121147447) (lf 8121147447))) (node (node (lf 4362330129) (lf 900825489529700416) (lf 1153049060572987452) (lf 4362330129)) (node (lf 34638710399027) (lf 8264925058224903012382) (lf 34638710399027) (lf 34638710399027)) (node (lf 2023641) (lf 8265042170506912530496) (lf 2023641) (lf 2023641)) (node (lf 3195173) (lf 1153022669206519822) (lf 3195173) (lf 3195173)))) (node (node (node (lf 79791760605869320014209028) (lf 3211625) (lf 8707709969688055742500) (lf 79791760605869320014209028)) (node (lf 8560118005452542083208) (lf 756683907872915472) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 35738356260913) (lf 7600923341861002149928) (lf 35738356260913) (lf 35738356260913)) (node (lf 1876163) (lf 1062972120223285308) (lf 1876163) (lf 1876163))) (node (node (lf 7600842271574581174410) (lf 878301993096364056) (lf 7010591503803715354666) (lf 7600842271574581174410)) (node (lf 61027123585063) (lf 6198817661073102192664) (lf 61027123585063) (lf 61027123585063)) (node (lf 8560226109437932765320) (lf 918828890439909420) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 9224444023324234301610) (lf 7231970428395444469768) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 3825410057) (lf 927848737165393964) (lf 8707709977384637136946) (lf 3825410057)) (node (lf 93696104730989123407855638) (lf 864774699392434200) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 44535523123217) (lf 7600959378354602573878) (lf 44535523123217) (lf 44535523123217)) (node (lf 1040507) (lf 127550328537100) (lf 1040507) (lf 1040507))) (node (node (lf 1400995) (lf 1008916278633300040) (lf 1153035866970128452) (lf 1400995)) (node (lf 138001394393267) (lf 837756400163045406) (lf 138001394393267) (lf 138001394393267)) (node (lf 8120967257) (lf 1008911878103760960) (lf 8120967257) (lf 8120967257)) (node (lf 3211569) (lf 1153012774004375572) (lf 3211569) (lf 3211569)))))) (node (node (node (node (node (lf 90119) (lf 3391797) (lf 828743699055116308) (lf 90119)) (node (lf 88255274378863047984037892) (lf 927853686511222860) (lf 8781695128555888640080) (lf 88255274378863047984037892)) (node (lf 7010609527555859234970) (lf 864777995511398430) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 15101272265) (lf 918844283200045128) (lf 15101272265) (lf 15101272265))) (node (node (lf 110511187370119) (lf 3244397) (lf 1098982773689401380) (lf 110511187370119)) (node (lf 90067113590792198824411146) (lf 6715389541134645952528) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 4362575929) (lf 7527172394363048755240) (lf 4362575929) (lf 4362575929)) (node (lf 1892515) (lf 134155989573736) (lf 1892515) (lf 1892515))) (node (node (lf 1140973581) (lf 918841536568459288) (lf 1098981674580410410) (lf 1140973581)) (node (lf 131403384971431) (lf 7084261376612771282968) (lf 131403384971431) (lf 131403384971431)) (node (lf 5302231115) (lf 1008900880974118956) (lf 5302231115) (lf 5302231115)) (node (lf 13429720636300764741676) (lf 1153024867827154952) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 119307280490633) (lf 94568939716652) (lf 1153029268692303922) (lf 119307280490633)) (node (lf 101717107957911) (lf 8265042148516679974936) (lf 101717107957911) (lf 101717107957911)) (node (lf 53331750363153) (lf 918834385179476022) (lf 53331750363153) (lf 53331750363153)) (node (lf 138004951548090) (lf 855781789896425484) (lf 138004951548090) (lf 138004951548090)))) (node (node (node (lf 1597587) (lf 3522881) (lf 1153049057888632852) (lf 1597587)) (node (lf 100616656707719) (lf 10939727956) (lf 100616656707719) (lf 100616656707719)) (node (lf 12953559227) (lf 8265069173412979130398) (lf 12953559227) (lf 12953559227)) (node (lf 1810635) (lf 112158642438220) (lf 1810635) (lf 1810635))) (node (node (lf 1006739467) (lf 3416479) (lf 1098971778707177510) (lf 1006739467)) (node (lf 26941055131685) (lf 783705508455759888) (lf 26941055131685) (lf 26941055131685)) (node (lf 1614019) (lf 6715398563727063498796) (lf 1614019) (lf 1614019)) (node (lf 16443580645) (lf 639585917098639368) (lf 16443580645) (lf 16443580645))) (node (node (lf 5435957257) (lf 878297595452440606) (lf 1062947375842476080) (lf 5435957257)) (node (lf 26941189333009) (lf 8264898033328603856920) (lf 26941189333009) (lf 26941189333009)) (node (lf 44535388872717) (lf 837765193840148526) (lf 44535388872717) (lf 44535388872717)) (node (lf 17248936173) (lf 1153051256106614792) (lf 17248936173) (lf 17248936173))) (node (node (lf 10671579275) (lf 107214061633582) (lf 7674701319752812838968) (lf 10671579275)) (node (lf 1515577) (lf 83571340410904) (lf 1515577) (lf 1515577)) (node (lf 123709085556881) (lf 8265006138411358617658) (lf 123709085556881) (lf 123709085556881)) (node (lf 3252619) (lf 1062953972912341004) (lf 3252619) (lf 3252619)))) (node (node (node (lf 13221666949) (lf 3211601) (lf 8707628904894762926116) (lf 13221666949)) (node (lf 26940786663433) (lf 7084234350616960499728) (lf 26940786663433) (lf 26940786663433)) (node (lf 34638576148511) (lf 774711500521963560) (lf 34638576148511) (lf 34638576148511)) (node (lf 761941) (lf 134154579673096) (lf 761941) (lf 761941))) (node (node (lf 9887797121270329483268) (lf 774698305241579536) (lf 8707709970787567370278) (lf 9887797121270329483268)) (node (lf 33538124849165) (lf 7379562399781945344016) (lf 33538124849165) (lf 33538124849165)) (node (lf 13893181639) (lf 8264961094718503436332) (lf 13893181639) (lf 13893181639)) (node (lf 15638257831) (lf 1153011673687425032) (lf 15638257831) (lf 15638257831))) (node (node (lf 5704425491) (lf 878296496611885096) (lf 1044939574134423600) (lf 5704425491)) (node (lf 133603213631667) (lf 7084333434206809341976) (lf 133603213631667) (lf 133603213631667)) (node (lf 1062970472298815684) (lf 7600977388355065577518) (lf 1062970472298815684) (lf 1062970472298815684)) (node (lf 16577880243) (lf 846766893925957644) (lf 16577880243) (lf 16577880243))) (node (node (lf 86441664369572064459407374) (lf 918836589504331834) (lf 1098982775300014140) (lf 86441664369572064459407374)) (node (lf 106115288719529) (lf 7527046288075924013086) (lf 106115288719529) (lf 106115288719529)) (node (lf 974937) (lf 927843785873408058) (lf 974937) (lf 974937)) (node (lf 3408153) (lf 17181868044) (lf 3408153) (lf 3408153)))) (node (node (node (lf 11208417415) (lf 3375457) (lf 8707664933691781955620) (lf 11208417415)) (node (lf 92919941079177) (lf 7600770206279531741200) (lf 92919941079177) (lf 92919941079177)) (node (lf 105015911309471) (lf 819747499211669544) (lf 105015911309471) (lf 105015911309471)) (node (lf 1013431976714764496) (lf 1062972119552196658) (lf 1013431976714764496) (lf 1013431976714764496))) (node (node (lf 113811198713999) (lf 79172890812432) (lf 846770192460939306) (lf 113811198713999)) (node (lf 34637904994347) (lf 918813497277120528) (lf 34637904994347) (lf 34637904994347)) (node (lf 99135164195684672269221896) (lf 864785694508711980) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 7449976939) (lf 1062924286098276360) (lf 7449976939) (lf 7449976939))) (node (node (lf 10671546515) (lf 878297596391964716) (lf 134156257165360) (lf 10671546515)) (node (lf 3825508373) (lf 7527109335172172431384) (lf 3825508373) (lf 3825508373)) (node (lf 131405532717199) (lf 8264979114614571089974) (lf 131405532717199) (lf 131405532717199)) (node (lf 16577781943) (lf 855777391849848844) (lf 16577781943) (lf 16577781943))) (node (node (lf 6510092313) (lf 105564055699520) (lf 7674728344649111994430) (lf 6510092313)) (node (lf 32439015923739) (lf 7527091324072197799966) (lf 32439015923739) (lf 32439015923739)) (node (lf 1826967) (lf 8265060184905422045248) (lf 1826967) (lf 1826967)) (node (lf 3211559) (lf 7674728318260832927758) (lf 3211559) (lf 3211559))))) (node (node (node (node (lf 1138821) (lf 3359031) (lf 1098976175545794580) (lf 1138821)) (node (lf 1026915284316102818) (lf 1008918479804039244) (lf 1153052360450097232) (lf 1026915284316102818)) (node (lf 9224218816401005428890) (lf 7527172388865490616350) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 761931) (lf 927851482454802504) (lf 761931) (lf 761931))) (node (node (lf 92919001325701) (lf 3252619) (lf 8781587017975575740452) (lf 92919001325701)) (node (lf 102816082665643) (lf 7527046280379342618640) (lf 102816082665643) (lf 102816082665643)) (node (lf 106115691421881) (lf 900812292907139112) (lf 106115691421881) (lf 106115691421881)) (node (lf 1990851) (lf 17181868243) (lf 1990851) (lf 1990851))) (node (node (lf 26939175854089) (lf 1008889885857439768) (lf 8560172049193664806954) (lf 26939175854089)) (node (lf 105015105872015) (lf 711652309645639704) (lf 105015105872015) (lf 105015105872015)) (node (lf 15772262603) (lf 1008900882987483180) (lf 15772262603) (lf 15772262603)) (node (lf 15906676909) (lf 1098982771810353160) (lf 15906676909) (lf 15906676909))) (node (node (lf 972861642219094152) (lf 819750800632234030) (lf 1099008063396741170) (lf 972861642219094152)) (node (lf 101717107859607) (lf 918817892505059352) (lf 101717107859607) (lf 101717107859607)) (node (lf 14027448525) (lf 8265069186607118663734) (lf 14027448525) (lf 14027448525)) (node (lf 1711434935858593852) (lf 846777889042399244) (lf 1711434935858593852) (lf 1711434935858593852)))) (node (node (node (lf 1409359877) (lf 3375433) (lf 747687701318516772) (lf 1409359877)) (node (lf 127005875298439) (lf 123156242038880) (lf 127005875298439) (lf 127005875298439)) (node (lf 1564735) (lf 86869472346142) (lf 1564735) (lf 1564735)) (node (lf 1826971) (lf 1008919572671791182) (lf 1826971) (lf 1826971))) (node (node (lf 10403045515) (lf 3359103) (lf 134151559053350) (lf 10403045515)) (node (lf 33538124898341) (lf 7600878292670588829712) (lf 33538124898341) (lf 33538124898341)) (node (lf 46734412161093) (lf 7527055302971760164908) (lf 46734412161093) (lf 46734412161093)) (node (lf 15906676933) (lf 1098956383530893320) (lf 15906676933) (lf 15906676933))) (node (node (lf 9731948680) (lf 864780749256523806) (lf 855785088431358000) (lf 9731948680)) (node (lf 35737416605713) (lf 6715389545532692463640) (lf 35737416605713) (lf 35737416605713)) (node (lf 100344827939109294114947140) (lf 7379562416274619760686) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 17248919785) (lf 936826793187459084) (lf 17248919785) (lf 17248919785))) (node (node (lf 12684845205) (lf 878307492667850806) (lf 1153025970560024632) (lf 12684845205)) (node (lf 8120639543) (lf 6862945487022662680606) (lf 8120639543) (lf 8120639543)) (node (lf 14027399313) (lf 7600959380553625829434) (lf 14027399313) (lf 14027399313)) (node (lf 3547567) (lf 1062957271447273484) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1006706695) (lf 3473749) (lf 828752495148138532) (lf 1006706695)) (node (lf 57727112241161) (lf 684626313834856464) (lf 57727112241161) (lf 57727112241161)) (node (lf 69823216705567) (lf 6715398561528040243240) (lf 69823216705567) (lf 69823216705567)) (node (lf 1810637) (lf 122606552743972) (lf 1810637) (lf 1810637))) (node (node (lf 43433863553039) (lf 878301992559493136) (lf 1153025969352065062) (lf 43433863553039)) (node (lf 103915460059301) (lf 8265006115321614434320) (lf 103915460059301) (lf 103915460059301)) (node (lf 13893165191) (lf 7379535393577343860780) (lf 13893165191) (lf 13893165191)) (node (lf 1908841) (lf 8560036922513145774088) (lf 1908841) (lf 1908841))) (node (node (lf 10268876933) (lf 878301994170105896) (lf 936856480001851440) (lf 10268876933)) (node (lf 1089973376620322978) (lf 783709906099617816) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 44535523106831) (lf 8265069182209072152622) (lf 44535523106831) (lf 44535523106831)) (node (lf 16443654372) (lf 1044925280483049484) (lf 16443654372) (lf 16443654372))) (node (node (lf 999903581552459926) (lf 107214866645050) (lf 1098986073834946620) (lf 999903581552459926)) (node (lf 864792845495894168) (lf 774706005379743774) (lf 864792845495894168) (lf 864792845495894168)) (node (lf 974919) (lf 102263037788218) (lf 974919) (lf 974919)) (node (lf 3359007) (lf 846754799298150414) (lf 3359007) (lf 3359007)))) (node (node (node (lf 22541666230281) (lf 3490145) (lf 8560118002699601379364) (lf 22541666230281)) (node (lf 101716168319113) (lf 711647914417700880) (lf 101716168319113) (lf 101716168319113)) (node (lf 864796144299327662) (lf 7527109343968265453608) (lf 864796144299327662) (lf 864796144299327662)) (node (lf 843877) (lf 1062972119954849848) (lf 843877) (lf 843877))) (node (node (lf 96217938911367) (lf 107212048416784) (lf 134151827488810) (lf 96217938911367)) (node (lf 26941189316623) (lf 927820696531877904) (lf 26941189316623) (lf 26941189316623)) (node (lf 128107132035269) (lf 900814489111822380) (lf 128107132035269) (lf 128107132035269)) (node (lf 15906726091) (lf 1098976174740488200) (lf 15906726091) (lf 15906726091))) (node (node (lf 12282159239) (lf 878304193461829676) (lf 17181868080) (lf 12282159239)) (node (lf 1387139474911428628) (lf 837753101628162072) (lf 1387139474911428628) (lf 1387139474911428628)) (node (lf 8781650092566125265038) (lf 7527136373262611120182) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 1693419988264484952) (lf 140748897206284) (lf 1693419988264484952) (lf 1693419988264484952))) (node (node (lf 1297089473536000016) (lf 105564055994432) (lf 1153035866567475262) (lf 1297089473536000016)) (node (lf 94905178124558541550665754) (lf 819742002056183838) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 9076798002143725928598) (lf 8265069192104676802624) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 3162411) (lf 1153051256509267982) (lf 3162411) (lf 3162411))))) (node (node (node (node (lf 1138823) (lf 3359035) (lf 1153022669609173012) (lf 1138823)) (node (lf 1368103) (lf 113262784577614) (lf 1153052362060709992) (lf 1368103)) (node (lf 4362575931) (lf 900806794946347038) (lf 4362575931) (lf 4362575931)) (node (lf 1007699) (lf 109959619182664) (lf 1007699) (lf 1007699))) (node (node (lf 110512261177481) (lf 3449251) (lf 1099005863433928740) (lf 110512261177481)) (node (lf 129205167038635) (lf 774698308798349328) (lf 129205167038635) (lf 129205167038635)) (node (lf 106115624304824) (lf 927833887852838952) (lf 106115624304824) (lf 106115624304824)) (node (lf 1876069) (lf 74770012012552) (lf 1876069) (lf 1876069))) (node (node (lf 44533509398543) (lf 83570937061400) (lf 1099005863836581930) (lf 44533509398543)) (node (lf 855780147877691534) (lf 6346436649659320827928) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 15772246155) (lf 7379517380278345973806) (lf 15772246155) (lf 15772246155)) (node (lf 69826438094895) (lf 1153029265873731592) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 1269787) (lf 878307492130979886) (lf 7010609525898806263864) (lf 1269787)) (node (lf 105015642742935) (lf 927825091759816728) (lf 105015642742935) (lf 105015642742935)) (node (lf 114912858284177) (lf 100064014532662) (lf 114912858284177) (lf 114912858284177)) (node (lf 14093884496544902398014) (lf 140749836845068) (lf 14093884496544902398014) (lf 14093884496544902398014)))) (node (node (node (lf 2483134469) (lf 3391821) (lf 1153012775078117412) (lf 2483134469)) (node (lf 8486322021408760414342) (lf 10939777144) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 69823350956091) (lf 86869875294238) (lf 69823350956091) (lf 69823350956091)) (node (lf 1663131) (lf 1008919574685155406) (lf 1663131) (lf 1663131))) (node (node (lf 13624500363) (lf 3473791) (lf 1098976176753754150) (lf 13624500363)) (node (lf 59927477723179) (lf 819734305474789392) (lf 59927477723179) (lf 59927477723179)) (node (lf 1026932878649893058) (lf 783720901215895596) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 15369543845) (lf 1098959682065825800) (lf 15369543845) (lf 15369543845))) (node (node (lf 13959831688) (lf 927848736225869854) (lf 140749836845104) (lf 13959831688)) (node (lf 11215841098488869093392) (lf 7527046284777389129752) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 130305886871749) (lf 8265006131814288850990) (lf 130305886871749) (lf 130305886871749)) (node (lf 140753462198504) (lf 81367081844748) (lf 140753462198504) (lf 140753462198504))) (node (node (lf 120958896783508) (lf 107214598209590) (lf 1099005864776106040) (lf 120958896783508)) (node (lf 66524279136281) (lf 8264898036627138740254) (lf 66524279136281) (lf 66524279136281)) (node (lf 680003) (lf 900822188511789114) (lf 680003) (lf 680003)) (node (lf 3326217) (lf 134154377887756) (lf 3326217) (lf 3326217)))) (node (node (node (lf 2617434119) (lf 3408215) (lf 936838887815643172) (lf 2617434119)) (node (lf 31338833158153) (lf 6198817656675055681552) (lf 31338833158153) (lf 31338833158153)) (node (lf 69823216607263) (lf 783718702192640040) (lf 69823216607263) (lf 69823216607263)) (node (lf 778271) (lf 134155385208868) (lf 778271) (lf 778271))) (node (node (lf 87420906365067) (lf 864770297789153296) (lf 1153035864956862502) (lf 87420906365067)) (node (lf 103365704237220) (lf 7600959357463881646096) (lf 103365704237220) (lf 103365704237220)) (node (lf 57729259987013) (lf 8264979109117012951084) (lf 57729259987013) (lf 57729259987013)) (node (lf 13282196222757367775272) (lf 7674611221371986198536) (lf 13282196222757367775272) (lf 13282196222757367775272))) (node (node (lf 3691192343) (lf 918841537642201128) (lf 140750642249776) (lf 3691192343)) (node (lf 4094107699) (lf 7379517368183718068248) (lf 4094107699) (lf 4094107699)) (node (lf 100949364644900102929465414) (lf 95665968021550) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 2007268) (lf 140748494503948) (lf 2007268) (lf 2007268))) (node (node (lf 2080579601) (lf 107214866939962) (lf 1153035866433257532) (lf 2080579601)) (node (lf 864792845495894168) (lf 7084333437505344225310) (lf 864792845495894168) (lf 864792845495894168)) (node (lf 1777875) (lf 7527172407557188288576) (lf 1777875) (lf 1777875)) (node (lf 3490079) (lf 1098976175143141390) (lf 3490079) (lf 3490079)))) (node (node (node (lf 79790579942186610048679940) (lf 3309923) (lf 7231970443788607258660) (lf 79790579942186610048679940)) (node (lf 828755251310133384) (lf 6862945479326081286160) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 860289795624386718) (lf 837761898123837480) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 1892581) (lf 140751649833016) (lf 1892581) (lf 1892581))) (node (node (lf 6420178585566483398790) (lf 878296495538143256) (lf 8707664936990316838954) (lf 6420178585566483398790)) (node (lf 61026049810471) (lf 1008885489422041104) (lf 61026049810471) (lf 61026049810471)) (node (lf 128107132035209) (lf 7600977387255553949740) (lf 128107132035209) (lf 128107132035209)) (node (lf 16040943787) (lf 8707691939896383438856) (lf 16040943787) (lf 16040943787))) (node (node (lf 1677893641) (lf 900827139401121836) (lf 1098979476093993010) (lf 1677893641)) (node (lf 34638307680295) (lf 7600923333064909127704) (lf 34638307680295) (lf 34638307680295)) (node (lf 53331750412365) (lf 864791192066850870) (lf 53331750412365) (lf 53331750412365)) (node (lf 13872496543862660726840) (lf 104457765781516) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 417827) (lf 918844288233209928) (lf 1153052359242137662) (lf 417827)) (node (lf 138001528627387) (lf 7600896314765679738910) (lf 138001528627387) (lf 138001528627387)) (node (lf 8120901717) (lf 105561170018368) (lf 8120901717) (lf 8120901717)) (node (lf 3326251) (lf 8707601874500905631764) (lf 3326251) (lf 3326251))))) (node (node (node (node (lf 1204363) (lf 3522875) (lf 1153025968144105492) (lf 1204363)) (node (lf 88859811084653856798556166) (lf 123151745450019) (lf 140753864867950) (lf 88859811084653856798556166)) (node (lf 532541) (lf 8265060166213724373022) (lf 532541) (lf 532541)) (node (lf 1007643) (lf 927853679062138956) (lf 1007643) (lf 1007643))) (node (node (lf 7379454313395251101828) (lf 3187075) (lf 1099009161968861220) (lf 7379454313395251101828)) (node (lf 8633859947400709554314) (lf 7084333429808762830864) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 140750441906360) (lf 92367433138216) (lf 140750441906360) (lf 140750441906360)) (node (lf 7315693637) (lf 936823494652559368) (lf 7315693637) (lf 7315693637))) (node (node (lf 3288473613) (lf 107212585287704) (lf 1099009162371514410) (lf 3288473613)) (node (lf 1071961176664227982) (lf 7084306412609045069848) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 59928551710789) (lf 819750797746552878) (lf 59928551710789) (lf 59928551710789)) (node (lf 16040911023) (lf 1098992667415150600) (lf 16040911023) (lf 16040911023))) (node (node (lf 1269907) (lf 107214061338670) (lf 8707709980683172020280) (lf 1269907)) (node (lf 9076653869361651925142) (lf 83570937462808) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 123709085556937) (lf 7379562422871689527354) (lf 123709085556937) (lf 123709085556937)) (node (lf 17248821441) (lf 1044938474622779404) (lf 17248821441) (lf 17248821441)))) (node (node (node (lf 10000343173) (lf 3408207) (lf 6936741473815424745508) (lf 10000343173)) (node (lf 31338833174565) (lf 6346364587667236257808) (lf 31338833174565) (lf 31338833174565)) (node (lf 35738356146207) (lf 7084324435803647606824) (lf 35738356146207) (lf 35738356146207)) (node (lf 6510321749) (lf 8456699988) (lf 6510321749) (lf 6510321749))) (node (node (lf 9887797105876965343236) (lf 878285499884830736) (lf 8560118003799113007142) (lf 9887797105876965343236)) (node (lf 59926672416805) (lf 837748701165731856) (lf 59926672416805) (lf 59926672416805)) (node (lf 1026932878448541828) (lf 7379517379178834346028) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 6912794663) (lf 6789140484234552836104) (lf 6912794663) (lf 6912794663))) (node (node (lf 12013723795) (lf 107212987891742) (lf 1044938474622779440) (lf 12013723795)) (node (lf 1466419) (lf 774702706844860440) (lf 1466419) (lf 1466419)) (node (lf 990906280989769924) (lf 7600959373956556062766) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 140753327947984) (lf 765702099425329164) (lf 140753327947984) (lf 140753327947984))) (node (node (lf 1302559) (lf 107214598553654) (lf 1153052358839484472) (lf 1302559)) (node (lf 3825541145) (lf 6715389548831227346974) (lf 3825541145) (lf 3825541145)) (node (lf 12544200349672429731908) (lf 918836586618650682) (lf 12544200349672429731908) (lf 12544200349672429731908)) (node (lf 3293453) (lf 134155988697100) (lf 3293453) (lf 3293453)))) (node (node (node (lf 13355786375) (lf 3359067) (lf 134151424835620) (lf 13355786375)) (node (lf 57728186064937) (lf 6862900443329807499280) (lf 57728186064937) (lf 57728186064937)) (node (lf 106115691372719) (lf 7379517376979811090472) (lf 106115691372719) (lf 106115691372719)) (node (lf 1843297) (lf 140748897640490) (lf 1843297) (lf 1843297))) (node (node (lf 96216999387271) (lf 927820693310562320) (lf 1099009162103078950) (lf 96216999387271)) (node (lf 1062952877763674276) (lf 900799098767605776) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 57730333745221) (lf 7527136367765052981292) (lf 57730333745221) (lf 57730333745221)) (node (lf 15638241481) (lf 846751500763267080) (lf 15638241481) (lf 15638241481))) (node (node (lf 10268893331) (lf 92369916461096) (lf 140751447654448) (lf 10268893331)) (node (lf 4094058517) (lf 819738703118647320) (lf 4094058517) (lf 4094058517)) (node (lf 100949364644899552838074382) (lf 7084387493895012302902) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 7986896951) (lf 93461709930508) (lf 7986896951) (lf 7986896951))) (node (node (lf 6509813777) (lf 900827140743299136) (lf 8781713131959281877052) (lf 6509813777)) (node (lf 33539064487979) (lf 783713204634501150) (lf 33539064487979) (lf 33539064487979)) (node (lf 1777815) (lf 900825486644019264) (lf 1777815) (lf 1777815)) (node (lf 3227941) (lf 8707709957593427836942) (lf 3227941) (lf 3227941)))) (node (node (node (lf 84122371432583) (lf 3228009) (lf 1098981674177757220) (lf 84122371432583)) (node (lf 1044936279962468488) (lf 8264898028930557345808) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 4362592317) (lf 864783493069537320) (lf 4362592317) (lf 4362592317)) (node (lf 1876131) (lf 134154580099132) (lf 1876131) (lf 1876131))) (node (node (lf 7600842271574581174406) (lf 837759151089598488) (lf 8707691958588081111082) (lf 7600842271574581174406)) (node (lf 61026049777679) (lf 6346391613663047041048) (lf 61026049777679) (lf 61026049777679)) (node (lf 8560262138234951729288) (lf 927836086876094508) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 1941613) (lf 7674692286165279014920) (lf 1941613) (lf 1941613))) (node (node (lf 84628054252196339615170568) (lf 94568939421740) (lf 1098981675117281330) (lf 84628054252196339615170568)) (node (lf 93696104703966975552176150) (lf 864774699795087384) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 53331750412305) (lf 900819986669961270) (lf 53331750412305) (lf 53331750412305)) (node (lf 1007675) (lf 129749620228108) (lf 1007675) (lf 1007675))) (node (node (lf 1466531) (lf 1008916280780783688) (lf 1153049061109858372) (lf 1466531)) (node (lf 103916399583387) (lf 837756400565698590) (lf 103916399583387) (lf 103916399583387)) (node (lf 6510288921) (lf 105561572966464) (lf 6510288921) (lf 6510288921)) (node (lf 3244337) (lf 7010528441314304147476) (lf 3244337) (lf 3244337)))))) (node (node (node (node (node (lf 548875) (lf 3424565) (lf 134150351093780) (lf 548875)) (node (lf 95119098552453) (lf 112161125466188) (lf 1099005866386718800) (lf 95119098552453)) (node (lf 9224227824150620029098) (lf 8265006123018195828766) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 15101272217) (lf 918844283602698312) (lf 15101272217) (lf 15101272217))) (node (node (lf 84122371432581) (lf 3309933) (lf 1153025969217847332) (lf 84122371432581)) (node (lf 90068884532267570048622626) (lf 6862963493724590800912) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (node (lf 4362575921) (lf 900812290088566824) (lf 4362575921) (lf 4362575921)) (node (lf 1990891) (lf 134155989672040) (lf 1990891) (lf 1990891))) (node (node (lf 26939175854093) (lf 927848735823216664) (lf 1153024870108856362) (lf 26939175854093)) (node (lf 105015105904783) (lf 7379409281792660979736) (lf 105015105904783) (lf 105015105904783)) (node (lf 5167996939) (lf 94566053740588) (lf 5167996939) (lf 5167996939)) (node (lf 15906726093) (lf 7231979435594699227144) (lf 15906726093) (lf 15906726093))) (node (node (lf 119309428007061) (lf 107213927415852) (lf 1098992670233722930) (lf 119309428007061)) (node (lf 135802102669491) (lf 900803496411463704) (lf 135802102669491) (lf 135802102669491)) (node (lf 12396576851988690042896) (lf 8265060179407863906358) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 208915397443676) (lf 1062947375842476044) (lf 208915397443676) (lf 208915397443676)))) (node (node (node (lf 7158066364012550996100) (lf 3547567) (lf 1099008061383475220) (lf 7158066364012550996100)) (node (lf 127005875314855) (lf 13087211604) (lf 127005875314855) (lf 127005875314855)) (node (lf 12685107373) (lf 927828392710619166) (lf 12685107373) (lf 12685107373)) (node (lf 2056413) (lf 1008918474770874444) (lf 2056413) (lf 2056413))) (node (node (lf 2885787659) (lf 3441021) (lf 1153014974235623462) (lf 2885787659)) (node (lf 33538393350187) (lf 6863008529720864587792) (lf 33538393350187) (lf 33538393350187)) (node (lf 1630403) (lf 6862972516317008347180) (lf 1630403) (lf 1630403)) (node (lf 15638241477) (lf 6936615357632695353352) (lf 15638241477) (lf 15638241477))) (node (node (lf 44533509398537) (lf 819744752982736926) (lf 134152364376112) (lf 44533509398537)) (node (lf 35737416622097) (lf 756688308335345688) (lf 35737416622097) (lf 35737416622097)) (node (lf 59928820162573) (lf 8264979110216524578862) (lf 59928820162573) (lf 59928820162573)) (node (lf 16040960209) (lf 1099009160089813000) (lf 16040960209) (lf 16040960209))) (node (node (lf 12550660251) (lf 95668451393582) (lf 8707718987882426777656) (lf 12550660251)) (node (lf 4362543159) (lf 6346436652957855711262) (lf 4362543159) (lf 4362543159)) (node (lf 14027432081) (lf 864793391090106426) (lf 14027432081) (lf 14027432081)) (node (lf 3293443) (lf 134153169780748) (lf 3293443) (lf 3293443)))) (node (node (node (lf 13221798021) (lf 3375445) (lf 1098971778572959780) (lf 13221798021)) (node (lf 57727649128487) (lf 7379382255796850196496) (lf 57727649128487) (lf 57727649128487)) (node (lf 69823216705591) (lf 8264916056523206393896) (lf 69823216705591) (lf 69823216705591)) (node (lf 761933) (lf 122606552645644) (lf 761933) (lf 761933))) (node (node (lf 1171471) (lf 783705504496336912) (lf 1098981674311974950) (lf 1171471)) (node (lf 59927477723173) (lf 7527136352371890192400) (lf 59927477723173) (lf 59927477723173)) (node (lf 15503794375) (lf 819749698234925100) (lf 15503794375) (lf 15503794375)) (node (lf 16040911015) (lf 747672308155727880) (lf 16040911015) (lf 16040911015))) (node (node (lf 5704458261) (lf 783718705078321192) (lf 1062953972912341040) (lf 5704458261)) (node (lf 133602945163411) (lf 7527055291976643887128) (lf 133602945163411) (lf 133602945163411)) (node (lf 1695823) (lf 918829987132964910) (lf 1695823) (lf 1695823)) (node (lf 16846315699) (lf 855774093314916364) (lf 16846315699) (lf 16846315699))) (node (node (lf 105014032031887) (lf 918841538850160698) (lf 7674728343549600366652) (lf 105014032031887)) (node (lf 106115288719513) (lf 7600833264370896437278) (lf 106115288719513) (lf 106115288719513)) (node (lf 729111) (lf 927843786276061242) (lf 729111) (lf 729111)) (node (lf 3424537) (lf 1153002877996924942) (lf 3424537) (lf 3424537)))) (node (node (node (lf 13356032135) (lf 3408225) (lf 1098976176619536420) (lf 13356032135)) (node (lf 128104447402149) (lf 711647911599128592) (lf 128104447402149) (lf 128104447402149)) (node (lf 105015911243935) (lf 819747499614322728) (lf 105015911243935) (lf 105015911243935)) (node (lf 1153045214564942040) (lf 134154580017202) (lf 1153045214564942040) (lf 1153045214564942040))) (node (node (lf 96217938911371) (lf 107212048367632) (lf 855777391849898026) (lf 96217938911371)) (node (lf 26941189349391) (lf 927820693713305616) (lf 26941189349391) (lf 26941189349391)) (node (lf 99135754527527676485877768) (lf 864785694911365164) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 7315742795) (lf 134149545787400) (lf 7315742795) (lf 7315742795))) (node (node (lf 12282159251) (lf 819749701120606252) (lf 140753326932016) (lf 12282159251)) (node (lf 4093943829) (lf 7600896311467144855576) (lf 4093943829) (lf 4093943829)) (node (lf 8781650092566125297862) (lf 837769594302578742) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 135805928259766) (lf 1044928579017981964) (lf 135805928259766) (lf 135805928259766))) (node (node (lf 6510092305) (lf 107215269298240) (lf 8560172060188781084734) (lf 6510092305)) (node (lf 67623924949035) (lf 819741999237611550) (lf 67623924949035) (lf 67623924949035)) (node (lf 2023623) (lf 918839885153534016) (lf 2023623) (lf 2023623)) (node (lf 3227943) (lf 1098986070747938830) (lf 3227943) (lf 3227943))))) (node (node (node (node (lf 1204357) (lf 3408183) (lf 1153019371074240532) (lf 1204357)) (node (lf 8412490009117514285188) (lf 112163273244748) (lf 140753864622160) (lf 8412490009117514285188)) (node (lf 1548349) (lf 7600959365160463040542) (lf 1548349) (lf 1548349)) (node (lf 1007709) (lf 927851482857455688) (lf 1007709) (lf 1007709))) (node (node (lf 110511187370117) (lf 3375481) (lf 1098992669294198820) (lf 110511187370117)) (node (lf 96218878664843) (lf 7600833256674315042832) (lf 96218878664843) (lf 96218878664843)) (node (lf 141300197744829) (lf 8265060171711282511912) (lf 141300197744829) (lf 141300197744829)) (node (lf 1990819) (lf 17181868127) (lf 1990819) (lf 1990819))) (node (node (lf 44531361898505) (lf 1008895936929988632) (lf 8560226092389193351210) (lf 44531361898505)) (node (lf 131404458746023) (lf 8264852997332330070040) (lf 131404458746023) (lf 131404458746023)) (node (lf 13758980235) (lf 94566456688684) (lf 13758980235) (lf 13758980235)) (node (lf 15906480301) (lf 1153025967338799112) (lf 15906480301) (lf 15906480301))) (node (node (lf 972878684850667668) (lf 878301994572759086) (lf 1153051258925187122) (lf 972878684850667668)) (node (lf 135802102669479) (lf 8265060162915189489688) (lf 135802102669479) (lf 135802102669479)) (node (lf 114912858316945) (lf 927841586850152502) (lf 114912858316945) (lf 114912858316945)) (node (lf 1711434935858593852) (lf 855785088431357964) (lf 1711434935858593852) (lf 1711434935858593852)))) (node (node (node (lf 2483101701) (lf 3408201) (lf 6567788577942053109796) (lf 2483101701)) (node (lf 6715398561535624495238) (lf 123158389522528) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 35738356244535) (lf 86869874999326) (lf 35738356244535) (lf 35738356244535)) (node (lf 2056403) (lf 113257751412814) (lf 2056403) (lf 2056403))) (node (node (lf 11476787339) (lf 3383707) (lf 140748628820006) (lf 11476787339)) (node (lf 24741897609229) (lf 819734302656217104) (lf 24741897609229) (lf 24741897609229)) (node (lf 97926681079912863791333380) (lf 7600842279266732589100) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15906676901) (lf 1152999579059339272) (lf 15906676901) (lf 15906676901))) (node (node (lf 114358941237384) (lf 878307491057238046) (lf 1044936275599491120) (lf 114358941237384)) (node (lf 35737416572945) (lf 6862963498122637312024) (lf 35737416572945) (lf 35737416572945)) (node (lf 100344237589254090412032012) (lf 7527136368864564609070) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 15906709713) (lf 134149948162060) (lf 15906709713) (lf 15906709713))) (node (node (lf 14832607381) (lf 900827140072210486) (lf 1098986073566511160) (lf 14832607381)) (node (lf 66524816023607) (lf 7084306415907579953182) (lf 66524816023607) (lf 66524816023607)) (node (lf 15101206673) (lf 900822185693216826) (lf 15101206673) (lf 15101206673)) (node (lf 3178761) (lf 134153572483084) (lf 3178761) (lf 3178761)))) (node (node (node (lf 2617319431) (lf 3490133) (lf 846766893926055972) (lf 2617319431)) (node (lf 31339370061861) (lf 8264825971336519286800) (lf 31339370061861) (lf 31339370061861)) (node (lf 34638307647519) (lf 6862972514117985091624) (lf 34638307647519) (lf 34638307647519)) (node (lf 794719) (lf 1004403882979688484) (lf 794719) (lf 794719))) (node (node (lf 43433863667727) (lf 837748700024881168) (lf 8560172046994641551398) (lf 43433863667727)) (node (lf 130303739125925) (lf 864770301345923088) (lf 130303739125925) (lf 130303739125925)) (node (lf 8486430125394151096454) (lf 7527109346167288709164) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 66527500509225) (lf 1098969577670623240) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 83572884127876) (lf 837761900606865448) (lf 1044942872669356080) (lf 83572884127876)) (node (lf 1089971177395601554) (lf 783709906502271000) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 61028331806735) (lf 927837188803641390) (lf 61028331806735) (lf 61028331806735)) (node (lf 2007282) (lf 1062939679260966924) (lf 2007282) (lf 2007282))) (node (node (lf 999903581552459918) (lf 1008908582051905594) (lf 1153029269363392572) (lf 999903581552459918)) (node (lf 105565532897448) (lf 774706005782396958) (lf 105565532897448) (lf 105565532897448)) (node (lf 581655) (lf 1008908579166224442) (lf 581655) (lf 581655)) (node (lf 3408159) (lf 936826793187737614) (lf 3408159) (lf 3408159)))) (node (node (node (lf 40133852274697) (lf 3514795) (lf 8707691955289546227748) (lf 40133852274697)) (node (lf 128105521160357) (lf 6346436645261274316816) (lf 128105521160357) (lf 128105521160357)) (node (lf 864796144299327646) (lf 837761895305265192) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 876645) (lf 134152767299640) (lf 876645) (lf 876645))) (node (node (lf 113810124955783) (lf 878288798956634136) (lf 140748897255466) (lf 113810124955783)) (node (lf 61026184060967) (lf 1008885487811330064) (lf 61026184060967) (lf 61026184060967)) (node (lf 114912455598217) (lf 8265042159511796252716) (lf 114912455598217) (lf 114912455598217)) (node (lf 15906726059) (lf 1153019370268934152) (lf 15906726059) (lf 15906726059))) (node (node (lf 1253401) (lf 864785697394393132) (lf 7010591508201761865778) (lf 1253401)) (node (lf 1387141674337337364) (lf 837753102030815256) (lf 1387141674337337364) (lf 1387141674337337364)) (node (lf 8781650092016033906830) (lf 7600923349557583544374) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 1693419988264484920) (lf 97859890708492) (lf 1693419988264484920) (lf 1693419988264484920))) (node (node (lf 303139) (lf 107215269593152) (lf 1153049060707205182) (lf 303139)) (node (lf 94905178124558541550600218) (lf 7084387480700872769566) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1777753) (lf 927847084408291392) (lf 1777753) (lf 1777753)) (node (lf 3195179) (lf 1099009160492466190) (lf 3195179) (lf 3195179))))) (node (node (node (node (lf 1204359) (lf 3391803) (lf 8707709960891962720276) (lf 1204359)) (node (lf 30239724216359) (lf 1008919579315667022) (lf 140753864818792) (lf 30239724216359)) (node (lf 4094124077) (lf 900806795349000222) (lf 4094124077) (lf 4094124077)) (node (lf 679963) (lf 1008916275747618888) (lf 679963) (lf 679963))) (node (node (lf 110512261243017) (lf 3473785) (lf 1153049058962374692) (lf 110512261243017)) (node (lf 129204361715851) (lf 774698309201002512) (lf 129204361715851) (lf 129204361715851)) (node (lf 1153027620231151800) (lf 927833890268758056) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 7315726437) (lf 828737101985054728) (lf 7315726437) (lf 7315726437))) (node (node (lf 1140957193) (lf 83570937323544) (lf 1153049059365027882) (lf 1140957193)) (node (lf 1071961176664260774) (lf 6420223625954293252120) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 8634004080183119200394) (lf 7600878309163263246382) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 16040943823) (lf 8560226073697495678984) (lf 16040943823) (lf 16040943823))) (node (node (lf 3959676955) (lf 900827139535339566) (lf 7231970454783723536440) (lf 3959676955)) (node (lf 135802505322663) (lf 927825094175735832) (lf 135802505322663) (lf 135802505322663)) (node (lf 15101206735) (lf 1008906380142968886) (lf 15101206735) (lf 15101206735)) (node (lf 14093884496544365527102) (lf 855787287454646284) (lf 14093884496544365527102) (lf 14093884496544365527102)))) (node (node (node (lf 4630618117) (lf 3457357) (lf 765702099828031524) (lf 4630618117)) (node (lf 8486322024707295297670) (lf 13087260792) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 35738356211759) (lf 6420241649148895789096) (lf 35738356211759) (lf 35738356211759)) (node (lf 2056347) (lf 113258154360910) (lf 2056347) (lf 2056347))) (node (node (lf 909820593553129611) (lf 3506559) (lf 1153019372282200102) (lf 909820593553129611)) (node (lf 59926403964941) (lf 7084387473004291375120) (lf 59926403964941) (lf 59926403964941)) (node (lf 918844288368394372) (lf 783720901618548780) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 7449944167) (lf 1153002877594271752) (lf 7449944167) (lf 7449944167))) (node (node (lf 3422724115) (lf 107212987596830) (lf 855787287454646320) (lf 3422724115)) (node (lf 11215908654132681342992) (lf 7600833261072361553944) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 130306155323589) (lf 864786794020339758) (lf 130306155323589) (lf 130306155323589)) (node (lf 130857723298000) (lf 1062930883167813644) (lf 130857723298000) (lf 130857723298000))) (node (node (lf 14765490330) (lf 1008913531129298998) (lf 1153049060304551992) (lf 14765490330)) (node (lf 4362543145) (lf 756691606870229022) (lf 4362543145) (lf 4362543145)) (node (lf 1728707) (lf 7600977394952135344186) (lf 1728707) (lf 1728707)) (node (lf 3178765) (lf 140751447654412) (lf 3178765) (lf 3178765)))) (node (node (node (lf 9597689991) (lf 3424599) (lf 1044925280483147812) (lf 9597689991)) (node (lf 57728185999397) (lf 6346391609265000529936) (lf 57728185999397) (lf 57728185999397)) (node (lf 106115691405495) (lf 783718702595293224) (lf 106115691405495) (lf 106115691405495)) (node (lf 1843423) (lf 122606686961702) (lf 1843423) (lf 1843423))) (node (node (lf 96216999387275) (lf 878307490117713936) (lf 1099005863568146470) (lf 96216999387275)) (node (lf 1062952877763674276) (lf 900799095949033488) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 57729796874311) (lf 837764096744439852) (lf 57729796874311) (lf 57729796874311)) (node (lf 13282196222757233557544) (lf 1098971776693911560) (lf 13282196222757233557544) (lf 13282196222757233557544))) (node (node (lf 3691175955) (lf 927848736896958504) (lf 1044949469739221040) (lf 3691175955)) (node (lf 3825623077) (lf 7527091320773662916632) (lf 3825623077) (lf 3825623077)) (node (lf 100948774286038799349235726) (lf 1008901982096457774) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 2023543) (lf 91262686642188) (lf 2023543) (lf 2023543))) (node (node (lf 4362330137) (lf 102265521160250) (lf 8707908141265799938108) (lf 4362330137)) (node (lf 105565532782744) (lf 7527055295275178770462) (lf 105565532782744) (lf 105565532782744)) (node (lf 1827033) (lf 7600959383852160712768) (lf 1827033) (lf 1827033)) (node (lf 3244321) (lf 1153019370671587342) (lf 3244321) (lf 3244321)))) (node (node (node (lf 79791760605864921497911300) (lf 3342691) (lf 7674692301558441803812) (lf 79791760605864921497911300)) (node (lf 1044936279962468516) (lf 7084306408210998558736) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 1581121) (lf 7379562412976084877352) (lf 1581121) (lf 1581121)) (node (lf 1925349) (lf 140749837164600) (lf 1925349) (lf 1925349))) (node (node (lf 7600770206283894702214) (lf 878297595049787416) (lf 1098976177022189610) (lf 7600770206283894702214)) (node (lf 61027123585067) (lf 1008885489824694288) (lf 61027123585067) (lf 61027123585067)) (node (lf 8560262142083443769540) (lf 8265060173910305767468) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 16846250155) (lf 1098979473275420680) (lf 16846250155) (lf 16846250155))) (node (node (lf 3825410069) (lf 918841537910636588) (lf 1153022671622438962) (lf 3825410069)) (node (lf 93694038668630720082395158) (lf 864774696976515096) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 44535523155985) (lf 864791192469504054) (lf 44535523155985) (lf 44535523155985)) (node (lf 1693419987324829752) (lf 107756703318028) (lf 1693419987324829752) (lf 1693419987324829752))) (node (node (lf 1351843) (lf 927851487487967304) (lf 140753864474686) (lf 1351843)) (node (lf 103916399648939) (lf 837756397747126302) (lf 103916399648939) (lf 103916399648939)) (node (lf 5973385241) (lf 105561572671552) (lf 5973385241) (lf 5973385241)) (node (lf 3457327) (lf 1098968478964285460) (lf 3457327) (lf 3457327))))) (node (node (node (node (lf 1335435) (lf 3350935) (lf 7674728321559367811092) (lf 1335435)) (node (lf 88859811120682653817520134) (lf 123156241842260) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 4362575917) (lf 918821193455861790) (lf 4362575917) (lf 4362575917)) (node (lf 104576584825608356753915930) (lf 927853681880711244) (lf 104576584825608356753915930) (lf 104576584825608356753915930))) (node (node (lf 7379454317793297612932) (lf 3219847) (lf 1153052357497307172) (lf 7379454317793297612932)) (node (lf 8633913990596238000266) (lf 783705505637187600) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 565315) (lf 1008898683561574440) (lf 565315) (lf 565315)) (node (lf 7315693605) (lf 1062924286097981448) (lf 7315693605) (lf 7315693605))) (node (node (lf 5435957261) (lf 878294296917508126) (lf 140753864310826) (lf 5435957261)) (node (lf 35737416622125) (lf 7527028270378879615000) (lf 35737416622125) (lf 35737416622125)) (node (lf 42336231399437) (lf 819750798149206062) (lf 42336231399437) (lf 42336231399437)) (node (lf 16040714415) (lf 1099005861554880520) (lf 16040714415) (lf 16040714415))) (node (node (lf 1269899) (lf 1008901984982138926) (lf 1098981675519934520) (lf 1269899)) (node (lf 9076626847213796245654) (lf 83571340115992) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 14027432137) (lf 7527136375461634375738) (lf 14027432137) (lf 14027432137)) (node (lf 17248813248) (lf 1062952873400696844) (lf 17248813248) (lf 17248813248)))) (node (node (node (lf 11074084997) (lf 3440975) (lf 7010528450110397169700) (lf 11074084997)) (node (lf 22542605918217) (lf 6420151563962208682000) (lf 22542605918217) (lf 22542605918217)) (node (lf 69823350956079) (lf 7379472340983537303592) (lf 69823350956079) (lf 69823350956079)) (node (lf 6510321741) (lf 123153759010912) (lf 6510321741) (lf 6510321741))) (node (node (lf 81000834017446539126980612) (lf 711647910458277904) (lf 1098979475288686630) (lf 81000834017446539126980612)) (node (lf 33538393350157) (lf 8264979093723850162192) (lf 33538393350157) (lf 33538393350157)) (node (lf 1630279) (lf 7527091331768779194412) (lf 1630279) (lf 1630279)) (node (lf 16040927463) (lf 6936714436824497684488) (lf 16040927463) (lf 16040927463))) (node (node (lf 12013756563) (lf 89620801896478) (lf 1062952873400696880) (lf 12013756563)) (node (lf 3959873587) (lf 774702707247513624) (lf 3959873587) (lf 3959873587)) (node (lf 1062963875027697860) (lf 900815588623450158) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 1990771) (lf 90163174998028) (lf 1990771) (lf 1990771))) (node (node (lf 4228112411) (lf 878307492936286266) (lf 140753864425528) (lf 4228112411)) (node (lf 8120639529) (lf 6862963501421172195358) (lf 8120639529) (lf 8120639529)) (node (lf 102762089264516544363790356) (lf 918836587021303866) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 3326221) (lf 140753058463756) (lf 3326221) (lf 3326221)))) (node (node (node (lf 10134610055) (lf 3391835) (lf 140748494602276) (lf 10134610055)) (node (lf 57727649128457) (lf 7084261372214724771856) (lf 57727649128457) (lf 57727649128457)) (node (lf 106115691372703) (lf 7527091329569755938856) (lf 106115691372703) (lf 106115691372703)) (node (lf 12986944728738600517712) (lf 122607492284464) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 113809185431687) (lf 927848735286345744) (lf 140753864278054) (lf 113809185431687)) (node (lf 129754989961380) (lf 918813494458548240) (lf 129754989961380) (lf 129754989961380)) (node (lf 57729259970569) (lf 7600923344060025405484) (lf 57729259970569) (lf 57729259970569)) (node (lf 15638241449) (lf 855758700152225800) (lf 15638241449) (lf 15638241449))) (node (node (lf 10671562903) (lf 107213658980392) (lf 1062977062656868400) (lf 10671562903)) (node (lf 3422855189) (lf 819738703521300504) (lf 3422855189) (lf 3422855189)) (node (lf 114912858300559) (lf 7379535399074901999670) (lf 114912858300559) (lf 114912858300559)) (node (lf 8523800631) (lf 801734195516096524) (lf 8523800631) (lf 8523800631))) (node (node (lf 6510092319) (lf 918841539252813888) (lf 1099008064067829820) (lf 6510092319)) (node (lf 33539064487963) (lf 783713205037154334) (lf 33539064487963) (lf 33539064487963)) (node (lf 1728711) (lf 900825487046672448) (lf 1728711) (lf 1728711)) (node (lf 3309861) (lf 1098981672701362190) (lf 3309861) (lf 3309861)))) (node (node (node (lf 92918464454791) (lf 3309929) (lf 1153024869706203172) (lf 92918464454791)) (node (lf 1044936279962452104) (lf 756683910288834576) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 35738356228145) (lf 8265006128515753967656) (lf 35738356228145) (lf 35738356228145)) (node (lf 1925351) (lf 134154580115518) (lf 1925351) (lf 1925351))) (node (node (lf 7600842271574514024582) (lf 878304192119652376) (lf 1098979475557122090) (lf 7600842271574514024582)) (node (lf 91277957943850287122137102) (lf 6420178589958019465240) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 8560262142083443769480) (lf 8265069181109560524844) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 7315742797) (lf 8560136001704948105224) (lf 7315742797) (lf 7315742797))) (node (node (lf 84122774184073) (lf 107213927120940) (lf 8781505960878864318514) (lf 84122774184073)) (node (lf 93696104730989123407757334) (lf 7527172385566955733016) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 53331750395977) (lf 8265042165009354391606) (lf 53331750395977) (lf 53331750395977)) (node (lf 8523833403) (lf 16374956044) (lf 8523833403) (lf 8523833403))) (node (node (lf 1351717) (lf 109964249989192) (lf 1153051260133146692) (lf 1351717)) (node (lf 138001394393259) (lf 7379562407478526738462) (lf 138001394393259) (lf 138001394393259)) (node (lf 8120901705) (lf 7600977402648716738632) (lf 8120901705) (lf 8120901705)) (node (lf 3309873) (lf 1098971777499217940) (lf 3309873) (lf 3309873)))))))
set_option maxRecDepth 524288 in
private def p37790 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x493605986388a6b1a8434f8f111e32011429a924ca5bb0fdc96945458d8e1bd42a28236a5b7001c77892a51d820d947588f1d111307f444442f98dd60be40548288a5b3001c77892a525a63b0296ac13b069707f41a552d386c23bf2968c06704654b3e33887048963127c29584b0a59b4a143ec52b383fa1d0c1a752a183fa1d1c1a75297a5561f62934c67924bb1a1c38844eb8d561d3223dc6c10d2500e605380c2800f3b849528ec1000e08ec7658239070607f41298f170d8a08d40328067002e3904721834f0cf21d142f683d30c121b8a003cee103fa4a9476081ef24ba0e0c27583d9259e0b8423d8ed5054a4a84959823504d64a5c78b80390e7e0a143ec889d0fda21cc969800701523c6c1888ea8850b4a9476081ef24d100e69528ec1054a0b840fe81ef24424b347588f1b00720c441028ea90fb202a444e87ed05094ace9528ec10d021b1c3628f1b1e2e1a6c96652a1a5424aca23dcee124ba13ac96782e1254a3b0418083f71e123bf415c847aa59f0f641c181fd254a3b0495092b3045e08dc13586c71e2e3c6c34d92cd1daa0fdc2008efd1e120ae4178847aa59b07f49528ec103de0a9417486eb050e1fc444687dd040a00e49108eb0a5670e0c938c1fd002e0d3a003c6eb0d6e001a275d25d07064b4223dc4eb08f61f6c9598332a4bb3b840fe8ecb24e20b84176925d05de0bac7548f1b1e1202bc37a8401054149c677092a51d8207bc938889d0fb24b5494b9269a59e0812275d2a51d8207bc20782b91e3a1d0c2758f190d3e081401d8f110d621d42275c1fd0e864b349528ec103de390472186ab25ae081493486a10d3648847888f17070e129402284eb09754b5e9528ec1259f00d474e52719d963b8493887ed0fc607f49528ec103de0dc49678381043219b433886bb1e12000400280531e363aa496a820505121f6c76a889f0dea0c2c05787fb05420fdc77e847b06654b569528ec1255b0aec74e527183fa49c4950834ea4e31fb477081fd02764b5c95692a51d824b5415c82a524e14b561ec92a51d8207bc14392d4a5af4a94760813b0fda1f8c7658ee103de19c410e800525a20f6496992d59daa0fdc93452d383de0a9414252d183fa4ab2967d2a51d8207bc1b883831d9608ec10d52cd870a04f41a752cb8d4a49aa94bc695252d4b1e9638f10a593019c11a52c7a54a3b041af8eb11e3a4b16022924ca4db07e49528ec11dfa49a41ad8eeb1e3a0e0c3a19220800f0a24003867290fb0e4493641ab911a21f20d4c1ab0352009a961c11d1d391ee644f87b8a58322bc44752bf8606018414e867f046d488e3f1889d0ff20cc23d0c7a100110dd60f882e1043608741ba80531e120c1c75447cb8dee18e219cd29f067114e60fb92228a6b14e429a86388f5b1eb43e5421183ee1aa410852bd8d5e4aee0fb8210a573018c2f644bd894a12f295bc0670bd949be37481f3014e14ac93752b580c208ca959c89f0ff54ac60d081b0a55f1acc106c1f7041949be9378288a4ff00dc053852b24fe1c123e8c1f70fa14ab6950834c911304ec93d47a98f522222955c89d0fc54aa6053852b24de0a2a953c1f7008e1ad410847e7823a02fa3d2c7a50fcd21de33987a910ed4a9678e86b30ea949c69388ed4a54706bc31c52a18e863c7294fc7e3113a1fe294ec693004e08b434980270eca05b41d0529b803a0a4c1a852998ff20cd294bd26b1e394a5674e80a705520a1223fc47f06654a4e3f287ef913e1fba109c1f7001a084a948c1a108114a3e0fb8212a51b4a143db526d83ee49b2945c4a5008e1ad425c5289894a011c35a84baa50f07dc354820ca50b22743f64545802a0a7229fc5450c4a14fa941c4a5097a009c326850f0a814a0600b84c9029e182427f527f818649f644387bd90c61ef2415c7bb111a20aa93dc74306a149e605382b70185082e0fb820aa4ef07dc02386b5041d49d644687dca4e71be405a829ea4e30fdc77e526f8e0a1fb444e8882a4db0fc43e8c34b069a003c33c82128f9b22bc3e640fd8ba61f4444a885681f703ec00a80fca4d71d0c3a852699d823bf41b38eb0a4cf013c35c821ca4cb07f49238027027606ca931c5d70baa067c05a8638a4c3175c2ea80ad016218e292fc0af0dde0a8244bc8971067222c419525d9d963b841718ed48b57195c30285ab0cc9496e06d9254a4b3091c11d8ec2a4af053c0d952558336072a278c659247913ae27884eb0bd9494e37b829ca4a31034927c7830f021a4a280c1a5004d13ee28085d909f5493625286b10979492e0fb86b50425492637986f10c71491e0ce819f004d49163048190a487219c36bc8a510911b5636b866d0da9490645288668a5f141429748438a2615ba13dc1f703f209ea3d5c7ab108548fe32c84c50a1616242b4523d898a15b291dc50b0a7548e67638edb04963b8a91bc6f5054121163ea886f116d064e14c829d03421bdc37c86388317064c2ee818a90530ff4059829e880f20a444f8844880b101c31b8404a46b069c0e65233867e0dea918c603076a1dc2916d22d245f48bc61881db15e948be0ef81e714d548b66048df903ba2b3a913d227181237e40ec8b7aa44f489c61881d7174148ae0cd81cca45348a41dc83ab1ae948a65bd83a716b9489e0f281df1621489634586772447010c109522182760d3a90fc1ef0409) (ReplayFast.packedGroup 6 0x25143ce8c3c928b20446238657187e181c3328c4b174e076c98849438dae2242408c811187e312c5d38943128a077c0ee8c3d14de0f1c61d818b010e01f4622d247036530ee6248c3b188a18f46258ba703ba29bc2fd8655030a4bb442488a510ce197c995c57102693106043807d004d30ee6258ba703be30f440883c703ba29bc0b18c3f128625140c781912606311420784250c7a30ec976877d109530fe6258ba70caa312431d864b0c9a311c6228c410bf607642d98b152656182461f84ad0afe16f4921865ea657312c5d3864b188e077c61e881103b22c541e3816303ba29bc62485fb0c9a310431d8655031e06449768093109230fc452857f10ce197a994c60307861dc297cc3bb0915312e32d881102d6066c0e6842d1896194c6248759260e30f497c8c3b0efe1e5445688af111e31142fa932787761dc261cc65b0336072c92d80d502564ab40c64c378eb23b52436c197264920464368c4918721d6c61b8ba702b22044207842518760eb419f8445032e1df4992c37b26470fb44078817914a205a990c647263f16cc25685bca61b1dec9634811987230dc5d381591892312c3bd8453258e22cc44a8811263e4c34623864b189630dc5d38c390ef64b1c45688af108e31240da8143188a4c762d985f50c8a1702989d31906f52036457880ca61b312c3208c37174e30e43bd92c7115a22bc450931d186e2e9c61c877b258e22b445788472626228432a8c490bf61904432865f261a22cc44a881108a605640da931f834248cc61d53138c824bb2986c641189217ec3268c45188216cc2de85230f0d30de61b8c4aa2df0cfc8b74c3790da312461c875b186e311c9708b1502aa4c342128c3b088e48cc98c9230a61b21b49708b15189230e43ad9231111e22bc456930d085a1e7424c52e18c96066c32d815f0c0e48ac333848f036d30de3bd86530336312461c875b25c22c540f18a6f186e1e5498988ac986f196c61b52e18c8231242fd877b0ca6196c61c875b02be48ac2168795115a22bc42388651142197c970931d881e1e2a970cc450c824b8298dc77126334b0440652e3a5c6062a98ad2d3111d214e45788530ba5198e32b85a90c0a198a412c827104921b661e886d174e075c0ed81df162a29bc6238c438c0e195c32585af0cc921b661c8c3d0cb621b4623864b262a29bc0f08b150c0e057c3329255018e15c42cb85a30b52312c6218c41187e194c3bd84c10a0a4b442ab9317916a21064458840a62b192c32d8c4918721d6c2d58c3f0bfe16bc3328c450bba181c2d99255162a038c0aa8c430ca213042e98853262722bc4479230a62316bc537486d8cb630e46248c3d075e1d6c4a189450c9e17ec0f281e7162a29bc0af925b24aa03540718c43262218246228c3f0c7a15e432f886d10de22643b85311a55a0f3c0c752338eb60eb4919530f8b5e19a2986c65318921d6c3bd8794a617115c984c42509294c1e0cd92e6a60b16e431c5303807a01f492381b6a603166c2b652ff8b9a139a97ec65b08b648d297dc6490b4a199297cc46524694bde0958190986f10b422881cf01c230da97ac37b25e7225440847c7912a1f1a978c33d08111fb63f688aca5df19342c7850b0a79028e437886c8143028400580a2a5db050c62285b30be21702975c77d082a1e2a974c3ab06f54b862f885b30b8216f40a192e0a5cf196c22f92e582d60732971c07d010e491a970c5710cb6066c0da86250c9a31042c184ad0aea29bc61f8c4301c613142b452df833606da92dc16924b54b760d280d503954b6e20e87e29d833b0442452d98dde0a7296bc86525a722bc45652d18ca61d7c21d8794a593069c32d9235081205940b5834ea58f194c3af84530f294b0e3af843b1da94ab60a6814b004d4a5626284fea4db2294451484b90961e2c44a88a6a4830cfc1b54f1d90923c6e452882e9e330cfc1f64ef1912a212a775c46502d648d276ac6530ef61f8c3ca8ecb91463b0645288b09d63057c0c74e9da482228a3eac86f0fa9390e436886f11311fb645788208fc71dec3c5420582be48d201dc03b04091f7603b87c98fc622743d746c98d961b242f6453583f21b2c96443f983f20f3c1c785ed0d964b4209fc6870d1604fc1a84007a54a3b0477092ad000d0cde44c830f90de1f22003c00725863b82003cee1000e3c242418ee1254a3b040f7830f111a1f7478e83751e221a8401d820504a60cdc78b43758d621d5219bc6a50ea90c3e77082e10ffa0cda17cc6810e990a16343874c800f001c11c92a51d823b84127823b1de23b2c1c4926d091a0f3a003d2a51d8207bc0038ecb06020c3c1868ee11daa3c6c75482a505f21fc444687dd1e3a0a1434a8754800f001c76a82e1254a3b040f783751dc24b5c74e80a7023a02ec3dd87b7111a22743ee87ed040a19bc1444375800e3b549528ec1054a3b82003c0071dd64a9476083091dc23c6c35d83750fc6227444187d9255a3c6c0038eeb254a3b040f7835b06ae3bf477883f3091a0fe478c869f0dca1c14102851900764b1a1fcc2d10855001e96d80071de24a9476083f925ba3b521fcd2d925a63c2477082e507b20fec1fc8ee1254a3b0415280071de2093c0f783651d623c7496b8535040a1f6444e87ed2529390635587108a6b4a947608e411c8614d2969c0071de24a9476083f125a5)) (q (ReplayFast.packedGroup 6 0x4c5c3c953e5836606ec0d0842aa7c703bc92a53e18c9606da9efc8b1278f1b5c2e047a78b264f1a373c6e70f4d4f7632281470b814f6e02b809aa7b317f40a392bea7af1dec3c953d58ba21dc29e9c6190f254f4634993cf8a221c5c2b353cd908215629dec7590ef6215c42a88b3114e22649de53cb8ef61d643c953c9a58e4c54918535b807a026a78ecf1d0b7949269ad85bc8f571eac4544565a492159428b5337876a4cda9e3c4c50ad14f16287853ca78713042ab53c1808212da2d5c46908ce339c65d933b199505b632585aa82cf05b40b353bf908e1b5c77892d31122229c9dec7930eda1e1c38993bb8d9a1bf439b53b9826a02249d953b78ef61e1a9dac0950269490e92185bca767142c32692ef2763150438584ba988b193462253afa62e15529d6c4ad0b7e4eae29693a9906e21329d3c80d24654e962ad93170f2d4a0e9419254a6a74d4c2df53a38c3e22da9d0c19b03654e7e3258c44a73b0594013539b8eb24e663bd8794a727072c0d3846ca693177492a46b18d6212e2598cb3126920f046725349966233949a49392a72f250c2de53958a16159a9c9cce10bee19142e086d70eab22443b8875919cd1d3e3aa86790e9d4e463258664a6a71b5c433865ea6932cc40a38ce0a60301ac09a52ed898214142ab52bf8c7a197c92185c0a55305940a0529b9e3a1392941c0c70aad0f861f0885a90bb1b5c2df47a78f4e2172940c77f0f2949be110831ca4cf1bd414f524b808e492a92cc5050aa922be02284b8914b1bf42a0489f84420e6202ec05d0bd9227637e878682cf059c0134895808a4a0a449c69d2551223632093489117002c940419383f6064a440c60926a513a62f984e890eb1d7c9764873856e49ba437c659260100ee350803a90c707ec95f44b18d3a12c22a2c1fb0a8921861229258904f007c94d44af849a499a10cc1f1043108760f8821c843707c410d428983e60a22145c1f305150a1e0f98286893f127c25745578ca2155a2dec5b30b79197e327865e8f2b194c3ca41c58caa07123cbc6530f2d1e4e32987928f37194c3cd455d8ca215722adc6510ab5155632885548ab319442ac481d904e2072405c8271015187e437861e90ab21bc42a4009911a00223d8c88d0f611e8644f87a08fb7227c3ed4837911620da42bc89510ad217e44a8892900f22544034859914a216241ac8a510692016452880490b722bc42d4815915e205240fc81f11011f0e43187c28f67218c3d94673913a21cc339485d90ea19ca30fc8610c3d216e42e861e90b3217c30f45d390b2174a42bc8570ba5215642d85d28f4721542e940098f4600229c7c6b9043f07c410f538d88020a6c3438299271700741a8538983364e1e0af81cc8f33194c3cc52318eb648c297dc65725f54d063049340a67f164c99f52b583f24ad292dc65b24b5495632d9254a4bf07ec92f527b83fa49ea929c1fb24a5210e32c8842a46f07ec91b44b5894a12d225dc4a509751d262dc8748905307ec41441418b760502107c1f7041d08d60fc8234846f07e411b429983f60a62334c6570cd1199632b8664846707e4119423183f208c2117c1f9045d145e2548516896f129425b44b9894a12e22b4c6590ad119ae32b866a899f129c26742a183f60a8214dc1fb05350a7e0fd829e853b07ec14e456b8cb215aa2b3c6590acd15b632c856c8adf19642b7435183fa0d421a9c1fd06a50d3e0fe834e869b07f41a6522183fa48820e8c65b03a1072e32d81ca839b196c0e6459d8c0a1672939c1fb24e54e1601392ad02ba0632274c58109d14c3e325930ea707192c33153818c96195c30285a90cc94dfe020853ca6fb103c0db537b828606ca9bcc19b03a705ac234865b03a54dde216922b8cb648aa9bac62703694dce0a193718c9a06ca9b7c4c50b2a13fa9b6c017029d4dae2858540a6d303849b3c1a708ce073e32d81cea6cb4c543b8536380d605f29b0c6410ef61d649a4535f8e6604d29aec5eb031d4b7632d92dca6b712ac27c459d8cae16729acc8a9107321bc41c5357909e22a278dc4c10a5e139478d8834909321242e888a50f8a05f29aac0d501b6009a2cec6490b3a19929a9c5ad012606349a8c5e909fd4d262fd9348a69f0ecc3ad8770a69b0e6c3c5534b8c92162c29d42058cae08129a4c8a30f154d1e448876ca68b050c0c752c1904a122a3f6c7ed091520ee960883a9063225441853438e260c5a9a0c15f0126063299fc71f24794cf62b98cf6915b22bc32988ad0f294cee3bf8653088e1d7c3ca530f8cae4c3a99cc3b3266f1d6c3ba44e98d9e01c425684e8a66b4bfc416523d8cb603cc91e45bf8b6616fa333c6570ccd1e9e00488630f4d4cce1308ec4a6631d5c3ad85ed02c632ea997c18d02c60f3a996c4f90bd20632427c86f109d4c4632b86070ccd4bfe457883aa5b307ec96c52ed88a2312a972c6cf0bfe01c4260857b09cd48e632d8204a46b196c91a4eeba156098491c4c4b842e0dfa3fbc88b0fed228e3b8839b8736228a624d26d1045311e4a18770866f0cdc3b8439b914a22421ccc3990bd60e6a61fc77d08321e2a61ed2ff0ed930ee3138629081117062d985c0974f196c7754b158c5218849724a6f81264912408cc4b174e204458a81d9188e30fc0ea8a6f03ae30f44a2c6570f3a4c3a408cc3f1022311c32b86070cce) (q (ReplayFast.packedGroup 6 0x7645448e3ea8b70cf41b681ff05bd514e92882d7067a07fc1b652f588b21af6146840a80a30f2c21281a1078a1dec0288b9d16ba1d7c2e088471de24b4c45387950fc610b4228842108162d341468b3c80a31dec1e58425078a0e940288d9302aa1d7c35e9453067a04ec0a7804305aa0a346a9845125ea1e52a29c4250342102422d8c2d036e192c0ec8e38a6fb075461646bd9a0e10843bd842503424df435e878ca6fb1d7c3bd88a125a64c343ca8c2d085a11440e78d53036e03843258af103c638e235ec7031c460bee32681b680a31dec32983cb084a06841e283a5047216cc9ee884710a23bc440692d310161eb4453878b0f0e108437e937d067a04ec1b6814f03fe1a7c014921f0fb24aac16f8cc702aa4fbc3af837d10a601443ca879305f61af410e537d881a102421687950eae1d7c3a48cc7052a1a4a3d1c3a525aa514ca2d85f70c8a4f7477888a7187e374c3bd83a525aa514ca2d86450bee4f7477888a7187e374c3298d6702aa16cc36b875f0f4612fc433884725a651d40cd937d0c4a192c3268dcf1b7a1e4c32f85750e2615c42b38dc4a8a71d3ca295475a8b619149ee88471de24b4c4538c3f1ba6359c9868bfaa8ab0f2c1e286270ef218dc927945128aa4df61d292d50e9e514ca2d85f70c8a4f7477888a726fa1e2aa2ac74f02860f2c1e283a511361d64a2a94738bea51c632293f2a8ab1d641e58779078a0e94a388b591ac6180c20c8771111e2244969926d28aa1bf43c454718c6e1de4a37c75902860f2c1d2880316d248c430193c9111e22645fb92d3061e1e549f7842d08a2073c69280e1157a045c0918f7e9007519499d92d31005226ea378b9f1b2a373491894651016226aa37c5f50c8a4fcc2e0875b1de235a4a36c8a7187d51ae4278808a8d3168c334487790ee1f82a33c4472465519620c9240a6eb18dc9ba54638cce12342ee81cca8c348c4a2fd315267551666e594591739514e5b6841928a551764518c3ea8b7372ca2ccd931c7a4cec2238155067e515e3af92f4a8ab18cc3138419187e4cec9b086471b0a36442d1853aa5eb4bd44595453974a2d74223833f230212348be47ef8fde1feaa28c6370c4e06caa27c4c50b2613faa26c0970792058c9225437a86e13daa25c7a90e0922b64568864a89321ac2ad54478d8a08daa22c5a7025d510e006809aa75b17cc9d65441815e009a431c0af10c550fe079856ea87b1bd4182829ca8771dfc2258794a8730d641f65437808212f2a18c4a90c714ea62de8ce7895614f2672c4ad238d33863ac877099bf088413b4cdd9056127a66dc251226932a63038a8897831ab425c4b31834a03a40e54755899e17b22d5cb310eaa181c2d58a898c96199a2d5ca8917823384a188cdd0c861d54325819b0366050c6728ce116621d54303943115122f04325819b0cca06cc0a6938919ba211c96985ab19524ea466d84b7095a165c395874f19be339c38a9200a7534e043aa4a89a862337467093a902862cc43aa86070c961994544859719bd2a263218a8919cb17042fa8ce4a86b22843c34a898a0a2cc43aa86070c9619942b8884725fe16bc2d48a8919b64f9606593c2a7531d5432593e48a6716f49d485329287250c3b654338efa216aa18c755166250be303942d8c9250ae2d18664a853056498694278ebe509642b88b2a8470fb440ec81d115550863a0874ca83f0eb43b8541d898a159aa0dc1630321506630c8530a82f024c0c554158a0a216aa09c5a70a81503e2ed85eb03194ff631a854099c7130492c47558eaa338ca0793fca6a718f42f8857f095a4d4aa08c0df004d503e0a18cdb19c218f42f88b310b821b5c433865f0ae216142bc857f1512337c66e940d829a4ecaa05c0e701da009aa04c6cf26714ff63aa8cdb19c6338431e85f127fa3374921c57f095a490c32f54078dae16f2a02c64d274148ee2c6923a987b01c43678c3ca80702440c5540182be4b7492d92aca7f30e940c5536f868a1d228fcc75f2731332e25691f899771b842d684fb04fe01144b8c6b5097925be0af92548eab2cc46718755012e20444b7818319ca1d3c1df879f237d25be5988ce30eaa025c40880931512338431e85f112de33742c18ce50cbe219c434926d10be4d3c65d8c3f19962e9ca00496f92de25c4598808f010a3112998c5eb032121ae420886a8eab1d543708b310c123384998936f0ae24fe467253ff82be06429b7ccdd19c22cc430484ff098a339466f857527f14cc667085f10c7a4cc49fb8ef1114e2cc40a687550dc225bc4b8864d0b3e4dbc44586fd248e4df43c847558eaa20429b7c14b09f6222c25988948eab338431e85f10eaa337499893f70dae22446728b310c1217c49fc83bf0b0615d43bb8a8919be1b349b75331966218240c6815f17824cc42d693fea66318f42f8933119c91d56670863d0be2167c672933127ee1b5c1df8754a6632cc4304818b031a0e942f185e50bd24cc427c877109564e5aa00c1dd17814ffe0ee8a88a7fb19349f253fb82c24e1261cc15f18714fe631e85f11662197c95f88690286217c0c6818b0bc617942f483a526621dc29fbc1430b814fd61e08770a7e7311c2e053f1916222cc36b885f0b8205dc3b853ef82aa0eac0be53ed8e8e48829f5d3570f0d4fa632981550ebe215445b8792a79b4f3445a53e78aaa) (ReplayFast.packedGroup 6 0x192ca318be729e6358c246874f29ea3652a7bc64b0365518e325819b036a124ca3154dd8052192ca7994dca9eb11348fb54f3834210940da45338c8612b429954dd80520f2c1e2874f29c2192c1e583c529ba2d440ea8945154d537632285f529ba0f2c1e283a529e321dca2e54dd8832192c0a3901909265372a70c3a517c22c043be8419028e406421494e1200d53be21482dea9db0b247bf54eb86da3642a74c1d916d148ce2229232a9cf30ac5fb94e58c825172a71c61f11515386a2a8bbca9bf075455e54dd8cce17bca6dc64527ba51b6778946ca9831d6ca3954b99efe0abc87654ab85764282a47d2750f755226a39945d1b9151be5ae8beb03b207546cb8ab32793192c4a247a38e061e32372d46b28c900a601483cb078a1b943d1489b8dc216b427d4803a8ca373a372c6e50052050c1e583c5074a226c3ac9473279251bc301880316b151be1d2814311361d64a39877b0c961dc4401888f25a61e54216844d17ce066c96f81cd0926177433353c9874a050c3ac94730ef600a41e583c51ac62da4a37819b27922fda372c3c500520f2c0a183a529a201440cd86e529821d6c44d947128df1dec3a7802928dd1b961e283cb028600a4a6883a511361b94a42c41926c11b963ac86e526ca4cea372d4711b21014602894850eb61b92a42d48f29551b9602894d129b6226ca4484470dc90146a68889b2972014432086452909536e0ac844500a2183ca6d88b30f2a226aa6dd2f3246552e63ac94b929815366a6c94dd29b643941628f5ca9bb0a9415d82b91ec5536e15682af1ee55366a6c904f1e7e0acc81b54d9a9b23cf415f903ca9b30aa41538f44a9af0a9415d8f6aa6db002c9b654d58086534e359928ea99f2e8c61981d515ed5336006801d029d53160ec8bfaa98335a43ac94cca91f17ec3ad947f291e5314a608b68a98b4cec22388b3298a4bcc586815928cd523ea478c2ea9731134a6754aba90252e46b28b6b1b922fe46e894ab279153462fd94b8a99f2fa4a3f8be6a99b3594a3f8d62a997011425e54c981ca04caa63c75f16b91dce429888f0ee553160aa81d9246630bca61d2f311664ceaa60c1d917ed52fe3cc94bda5ae197aa5dc15902aa2c42a5cc5f50c062e6a361c6430b811b0636186c10bd952de31e85c0a483105c92054b58be217dc2f98b84a9672e742fe8e38a9631acc3a854af973a4df457854ad83aa307aa55c60f27e552a60ec8b3ca94f1dc491885f5173552960f982a50075516e850945b23c5528e6ca833f1b9922b6456865ea9432d6c5f481d51561527e5fc8b6b03aa2afaa4ec7590eb62ad2a3fc63d27e551eea3f947aa93704ec0a75499a2da04447f854978bea525632193f2a9131914a4445bf895a16faa49d3570fc55246760930ca91f07645cf548d87361f8aa45c6450c8e388aa44d4830eb21d6c5f64029874a0f141e58143034210940db863b0c9652240148498a91310b422d8051290e52245d08d971c7e30c42fb948aa91317c4a448ba516ba2c44a45d3df261952262f881d9186a2fac3bd875f27ba3b043ca5487973a38e40ec8c2c80a301441b594850bf61cfaa42cb9b1c763644615947d8ef64f2239fc6e503b20df45cf46e5985e0df63bd93650f290db65ac81d917cd0dae3ac875b1b2901462fa837d27e61d643ad887703b22fb2014c3cb034210940db864b0c76189c0a183c5074a124461d840b067a488409d873f029e00a401e804306da01441b585f50dca52049f946e58bea4fcc95f87590eb615c409a8ab486d708e41b585fb0dc90dae5cd8d9102aa0daa372c6e5149a21dc09a87710ae22872721c0a30cbd1b96372813515e62abc3bd9361246210844488a9124da227416f46e58ae21ccc398865f04f20b7c434886310be04b49188aae80a30f2c09d814f008a0f14910868d0d0219e40fe81a1084a06dc32581430dca390c71c85fd00a1390e0d08425036e1b942fb83cb0276053c02283c524421a34340867903fa050c028436d8796109461d813b029e011401483c524421cfc34686810cf20cf40fe864d0c9618ec0d08143074a08e4a3e81cd02a20db437281e31c7217dc02846e5879604ec0a78045078a488434686810cf207f43258143173a2e842f8805086db0db437285fb10ee4fcc5c6858314431dc450ece430cbd21de3ac875b16bd1b965cd837da902520a1b6c1e306d7520430193f31c7636445108a1d0ef648c44478891101a4b4c402926d06fa1e4c1b5836d0f0e1aec210869f243e1b9443b54818eb21d6c6cc547da8fe51f4a408ba317361d64a41c5f527e552062fd81dd161a2c242c192bea8ff51fc58881dd174151fe0f181d5186151f630181e303aa2fa4615875b27e551ee5288a6b03b22bd2a3cc7452441494e2049253080951de006829ca8ab10842fa86450b822144778880b114e0dbc15e878ea8a7165c33452f18342366e21281b680a30f2c1e287a3084a0684028863b036d01461e583c528aa1e8c21281a10e9e0e940288e3d174a366c9ee88511de2202c3d688a727de01aca298d0f0842478c1b5849125e1514e1e583c5084a06843a783a525ea514c37e879128ee0cf409d836d029e07fc00582d5046e100413c872d093151de2068409059e1244850945b86b6464aa29cba5084a06841d29453052a1a4ca2d84090e92116c24885db186a)))) (q (q (ReplayFast.packedGroup 6 0x40f2a8fc02907a5547619f8cd6aa370c14a87551990a2202c1b75517a08e4264155905caa2b3d4c84c82c320b9426e82f8f550586426aa89d1bf06b240aaa88ca1d0ee9543e37a829aaa1b0934816550b9b9e0cfc6cb5501832e1d842229500a0c30ea4830550983ba2feaa83d17520ce0d948064f6faa0e3d041528f6eaa0f0abc154904aa1c33d7c87082bb20715416357820caa03203c40b83e8a98f21dca63544f8dc2513a940c759250153fe31f865ea9fb19f4347874ca9f318fca78c57f0cbd53ae07780e9004d53a639e85610e69539e0d081b6a9c3074431a85e90add53163a184eaa977189c314840aa7db1dec3b893150f251bb6376851689af135c42953af8e2a130428293af0f3514063c78500a6ab102c9f684048a034d540b4c78f03a2073c0b48500a947035c06e8026a90f067c0ce81bb811201fc01341b1836218a40dd546b8efa1e2aa32c5a1026950663c380b92831516604a94a6a8ab19e41a653d98b364ac60718130a303207c3f0473f833619340da436b846e09e20a4c77f115902ae0d381ce80a317742f484fc805353f4055836b2302051c02883cb0292534431e85c10dae224439f8029078a1d3c91894d10c7a051c2e088510f5a0e940ec86d7256205f4035889129c248ac2ee85e927b21ddc81585710d9a138424984ff203210646af52b182a2055491594e0a30301441b580ab07960524a688029078a0e94a7e863d23021d6c3b8888f11224b4c93692b116de4c343f18b030842540459752b18c7a53c28c0d4f116a1200e58181dd14851cfe028836b0c7a02ac1e5814929a20f141d2873f08b6200c0a381d90b820db48c08bec90071cfc21680ab06d60f2c0a494d100a20f141d2887728fe200c1be8b5e90070e943b8888f101a116c248848d085a200c58981590e9e0dec1ae91e28e7f1244216805106d618f405583cb0292534401483c5074a1cfc43b94f106fa2dba44dc0951135460636b889124611cfe0a3874f20550db63ac947e86d70f2c0a480ab00a20f141b694d1074a0dac8c0842d0c82517439f8dcca3030dac401c42d074a0df239fc45b0e7d0db602880ab0796052401483c5074a200ca7f92b106da1d6c32094d129ce07645ac8b690eb65172401c0510c8202ac1e5814929a20f141d28425100653ac3ad945d29d2539a401c4250e9e02ac0288493074a103c9b083c50f1e0d2ca519192815702ac1e283cb00520e94401950528b1200e05583cb0292521a3c7c1a302ca0732055c02929f6014431e85f100520f2c1e2874f0156051c9ee88511de2202c453878f298a066ca5d81b08f1f0e9420c877d28ca40641b7878f0852401c15e8cc681570e945ae8b6d01561064401848d0922478a401cb6d16ba0cfc8c08447174901460a4802907960f141d280511b2e2e8471c94fb0bee051c9ee946b100501460a4802907960f14a68805128aa066ca7c8d910eb60e946e4819b26e23884a44c64728b951560a483c500a236440148c2b29f648cc6e4481388421c0ca6f40519026051ca2a83c507960524a8383a5084a0142a2ac3c500520524409945529124ac46b254a78b5a04d2a2ac74f028e529c1d29007298210a43be9454aa0f204c0a3814900520f141d294890e9e54146b284190efa4064214900728ab51546625505833653e2a44c75b1026051c1e5814929a200a41d29488a977124c8155489a9124fcc31d94f2a9131914a4454a788324062954c1a3255148ce0cb84190efa48ca409c3cb029253f45b583c516b61d6ca688029074a204ca5d8b0f0ec2203444794a6aa071d3c8a454bb8336540c0e748138e9e0f14a7e83cb02922d6c5b580c710262c3c01494d10eb6540ca5d9181088e2e8aa81c19b074a12340da863b28b94606915918102ca0d2a409c4451025540621494ff833606c2409c1590ec2065c40987d5038953f601494fb834253e621281b0a9eb059497e54df8ee20e6c3c854dd833606d2920c5c128d64902a5dcb5b067e2daaa57c6d300ee51d63d9887ea8df018411b5469834618e22acc5050ab14e760b4939ca8c703840e75233867e11149918760a2f317d42ff8b82988f118407081d0922f0b7c92f82d48ebb20b427246e78c9251a21b4c0f3039d05261e5802928de05241b4875d0dcd2456256881b988e16f23b0c15924651d762fa875b074a1914a2e46e7a8c6192ca7983a50bea1d6c3738b030ee2223c969930d16dd1b9e3ad814728e50da632589450052518c1b48c2f079600a4a318369161a192ca79946f029205545fb861fa986519a1b4d46f0052192ca7983cb078a0da42488493036a06741a5861f067e111420c917886d3192c01494f307960da430fd4df16d10da6325946f02b205243ad83cb074a0cfc0cb844506f6204c3ea81c506d20754065945317290da6a37844502b205243ad83a5067e0dec97988b315e61dfc96341498052518c1e58149279252ba0a4c3cb078a00a4a3794630c9653cc1d280ab0bee51d20a2c19d036902ae2d994bb122e24545b68b11067e065c22286550c8a1df420c83ed1032206c40a880725e61f5430f88a128ca0da41bb837b038a1e3c0a481450eba1d8405580530d3e1b9aa37c3c529ba0f2c014946328dd537601494630c9653cc1e294dd1ac62f9ca7a8491092636543a7844d08324712a7ac3c50052518ca6e864b0376) (q (ReplayFast.packedGroup 6 0x1a343a989f912aa261c507895f04021c0c84c49558cf651b434687530cf6004c94786890e221a3401280212a2620444aa84210e06477c8dc9165213210941ab82a5053e0d4487a55138cf6004c9479105877e0de24fcc6830cf63ae4371491f8d1a19ec3a98791004a0d448c9868d0cf61d4ca894791923e050c21089f9139a441432285c11de2229c3c886fd0e06576c4e3546d894a12a432685a70a7927e60a1946d144e27e43238641141254ec51149f9987e22a405189f92792288a4fcc5fb0cbe15c4ae689f92a5e15fc50a940d141151b6322877d109644162f885f50be628bc9c089fe92db17c44a6c6451097212c2e0491f8286247c4bf896d0efa10644a6491fa20a1a24010891f0542004c33d84292b4e0b5495d80912be944163448021123e0a84009867b220a10a424e82d507964aea882cca9028625fc4b689830c7a17c44a8d46d0b81247e0a1891f081e10a44bf896d0efa2536322878b1152213c2e085f5130d247e34480210d06006cafb9105053e569cafc849509324e241e383cb030608d4396886112be25344a89233123d57e61838131025a060c398849cabef004c33d928f2576569c1e58091093a57d63988134a20b1a34012835105aa25b420c917d067e441422e8968ab4f004c34480210cf610a416d82df05424aec1e580912b4e1252af9c6470f2257c620781b0abb71934aed55ef8d1a19ec3a955ed916249b43c355eba4da1f8a9a5c4a509524d2aaf4c4ad0e063eb2af3c0b90a6557963c28638abc717cc2ff8a26abc354b4aefc8672bbb49b461f55db894a12a42a155d98b4214f2aebc35d233d5756a83901306ae3fda8d4d1a911c6075448951a983b2077445e4eb98b5a5732430ceb92352218481982511d99574e25284a70c1213f2ae8c1ff207a0b1ca9155cf80521272502c147202527de50285750afe27da502ca050af227d2ae6c4a5094e024c30484f899cb15cc67255cb9ee23e441558f60ab9316b404c51a99d723b8c82b823f215545fe0ee88d6a0c30cfc8305083a352420c1ab917eab8f284c50184ad1455571606c85130ad14fae2f8865e87d719149f585c087d30fac30e83e88f131e243078790ab87570c65780c9151d570e06780cb15054afe2fd92beaa8702bc37a9542ab83077451e545f83c6295a99bc60328be4cdaadfc453089a32e2adec5811bb51c760ee8a448e331c7438c8692ab7711c4110839eab73533cadbc1dd03b2294aadac1dd154d56ce5618445156956c6005800d01fd56be6fe87151bdd56b625d853c895f07f40fd840c83e307c425755ab80b60262ad4c1fb053e1a2401355a7860e04b2ad2c1d703be2ceaad1ce61058639b2ad0c38908e5567e1c4959d8d8a08c2acdc6570f3d56663548271007e083aacbc441086a2fcaacac2a92a99564e22e8494ab231b1411a558f80b6015c18c556b980a12b45ff4e5994da10cc5614e57aad6302a727c44d1ab9392e7258e611c9a08f472b4e4b9c9e392c1278e589c9f090c11d8e4e90e71a74439558d80b608d2ac5c6e905115626030822eab0f11546d44d319a62032c54e5585807a0272abbc6c52aed560e02d8232ab03016c117557f8d8a08caabec103009a01d21f0c3e11772113c63343e188aa11445d543df87be0f82abdc441087610d45f05579a91e02eaabbc23300361a4aabac7bd017555ce2268c82aae310d45dc556f88a6111c5f7556d809e5572ab5c4451b5155a6363823286e70dcc10d421f809e087aab3c6eb0511559635b86d2aac7014c17e955caac3313c62b844d1751557e2208c74aabb1aec10e555b815e48daaacd2d30f2d555e3699555903e1faaaa2c05701ed2c9651d8bb515f6078c52a4a3b964a07640ee8a3a964b2c940ea8a7c866302a417395450661554e6388bad03b22c6aaa8c6c7256947ce08e954ca23b018407f42f786c60d9483e42f185e2452487682f722d10de683891b504a644ca178c2f123e60ba488442f185ca0bc488e437786f217441bb554f815e0c0c14e40bd806e127c41580bcaa9b029caa3554b806a487aaa4c4ef2515551e37582e9066a55163f78288aa83014caa0554386160a72aa0c6b905da0cd494f821ca59f19b4967553f814e0b8c144553d88c2518aa9dc60725f554e638a8796aa6f13042bc8556aa6b07640ef8b76aa67181c0c7553186ca0d648255173a2e60d941ac9064a2e741bc1af917280b301640bf8f5e89971c6c265856689e713cc3538041097514ce2f98532aa5f17e42bc865e827304e40568026aa5b17e4a95c6410cbd54a62cd8736aa4f05ac22f81d08b8722d445b8841014615542e1865ea09f3dcc82782c9227d549602086a709e612e2a86c3a907562c9a878c21708a242e258cc3bf075a0f0458c4ec79d8e2e841d58d969d8f0eb41e08b5a9d771b3c4084eb99d76094c123825f1d713aee75d825904823b1a75dd50d1d7541e682f82c51f0140e682e82c51efd3e0e7c190791f3a0aec89e4f839f063dec15c8f4c9f070b1415f90569ebf00f404f42ada0720ab487882c51ebd0ab615682af1f0540e681c906305663d0281ed525207a3d8c1588f44a07b0adc81e55259f3e41ec1579102aa47548c15982c52089548e7b482ad1e9d4416882910907ba4712882c3e307b64412a4fd49f1007200ca90c1e303b2297283bd0771f360aec89d503d8592) (ReplayFast.packedGroup 6 0x1df461f945d1142172c42d85030a0a38d42cd96812d731c7c072856aad03065c6ac84492d015a56686969519415ade0ea94cf0eb22bbcb5ac3c12c155ace110828d062d5ac60e18ff0ad5f331421088a31b315ab63678643095a4e5ab40c77d0c8e3434b408d58ad57089401356a9a62a4e6ab53c0af06392f9e078802690272f9c3ad96a72d520eb42fd863f2d42204c57e56a9ad420ed43ad85fb0c7e582c4098bc8ad4f2f9c0ec96a10eb617ec31f9667111e4b4c98683ad10262cfab4fc57f0b06291ab44d2d326192f9eb44969f17ce2c1cb4b8b0c97cf2f9cb4fd68903b25a7ab52c63f16c659845c456a384420c5ab50c42903615a7e2fd863f2d3e15fcb4b865f10ce49b461f94fb16d15a7e31f8b892cc253ec5b156978bf65a3e31f9242ad135a3cb4b8b132d122c32b4ed5df0cbd5a263ac863f2d3a160c51c961115fe06c420784250fc65a24581569d8eb217ec32f92bf10ce21a4936885f0fc60d8cb165697ad1e2f9eb4b8be69c87390c61f569ba8ba200ab4bc5fb0c7e1d3c1e09697185e57c445156978782582c0a381ef0ba21d64809900710a21b5c1e287ad11222ee40be825f0edd2f9e1e0951f17ce051c3a79012ad1f5a3c0ec9696ad3318fcb488b991c8722a42ba8e42ad2f53ec2fd863f2d1a59845b481b1081e1f8c45188a9077e213c58d85bd0956226ab46c63f0c9e2dbc5cf968d2d215a561009693884241f2b30d661187d5a4661f8b6ead1f07642fd863f0c9e06c4212842903ba200c5268a3d187e065c3be85b32be62284454885b0a36213c2de568d832e1df42d988a11152216c051884f29fe146c2de568b864a45b2b44cecb28755a06b3e841b05065a02b43c44b115959f63be967cad0b1c24349568383c629b2b40c81d07dd59fe2269280acfb106c3d153b78e064edaaf9c7032be559ee52d81d9148159e638180b90a6158a62c99628acef160c4565675a8024d02b39c0e324a959c6a26932eacdf1dec456566d90d2217cb33541f8eb617eca0f566b8d5a532ab34d65f28e5571626295c4accf1d6ca0f4f1d80b6027228ed26d0dae191c2fa85bd0a3a3c7248fc703123d59962028383062d598e12c876eacc322842269419a5a64e6a28ec51d0f0d20d693688350c8e1c0ca0c565f828606c23b0c3ad0ec159761d69496acb71b3413e565985060fbab2bc44d029159561e2930aaca7068421381b6aca30e6c3b755fb887210cc6b4557baaf657ec5fe564f883a1e2a624c48b18921e22b26c00b001a03d294ac6050b224a52b25c39b0f0d15b62cb871f0cca17642b656498eb61d646bb46bd8342109c35e5647833e06dab22c29f0cee4a3ab21c4a70b6e17b29cbc5f5272d5906b2091630e5e459ab20c7330e62457ab1fce3b03be30ba9fdc5dd27f558f61be8e3aac7746c48dd852b1f29545ea8b963b057a0a9488c563ba2ca0ac48765519aa321b0ab1cc6770cfe1b8a0a0c15d02814d762ed935cac6f0584034532f8c12024c9979416a993166ca644f37833e144c05b4f35991232843ac96189e673cdc79982bd1e6946860fe81f9073d17862f085b906a20e7a8cad137090a12248a15137a26a121c8d04481a32a12142408489226d4656b1b912d090e4652b1bc48308fa44aa4fcc09313f2574aafdc4332bf558d627f84f92c671a9c25e56318c1206340c78097079d58beb1781db03ce30aab17ca6703be2bbab16c5f50ee158aead3877f08220cfca4ac8b1102e0fb2924c5a90cc93c762d9864310b11dde2ff8647095a138e78e84e280f717d4a4a8771028622440c686d70bd2492203cc079000201ea3b7c76f0b8a1ddab14c71f2839589e3ac8647083a3b52b12d2d32b4d588e4de89bb255958863cc8559a62e1562a19cd7d246636ba9cbd3970eed4c6e0cb94328ec31d6c98d8760ac3f058c048961d87920642494c5f507d5249e4938929004d586e0ed8af2ac3317fc48a5617810e01f49cf560f886a1054b07561588ce48d2142c6770509584e3ac84411da94d962fa87590882583c9cd848526c957ce32385fb0cbe219c93692bf028657cab08c57f160e15c42ba8b0b01ca1c7c278560f8eb2190c76a560d883a228a48ac6471229582e30181472929582632384ad25d6581e9ab85bcac0b1764332560382d611a49155601865a104c24555ff8ca64b4c42986152a2557f62cc86650bb217742b48635039516fe32185beabf710bc21a8becabf357e40ed81df149d57e658781e7147157de06e807f025955de0fc9576aa83091caa053ed8eb24fb21b6c5fb06d9540619f9500aadf10ecab7553f855254faaedc165039552cea6894b2a5eb108c97a54138c9a504a9f5c63d27d54f763bd92d0a2f3180c8bc53c58c9a4f120f7c5f727b900ee0f7803a896300dc2584545860a151297ec15f25f9569e3bf84352a271d643ca54638af213042aa45658c7202c42b248a38eb2228c3f1535f834e072a8acc15f03224b7462051118a0a54da87ac19b28c542660cd953c92ab10a416d491fa222456415391d28f231e4424e8425123e1e46346867b0ea6004c25484a700421a0c00d8955085212540d887912616116c22c823721324aec16f87250e62159c07f8130a13302449af827c92ab1a3433d875300261a0c00d928f12aa0244a0182750f224c2c212823708b212524aac67b00264a3ca3686890e22))) (q (ReplayFast.packedGroup 6 0x228c8b680a11e5205d40918a52972b1d3c8bc86471d1640ac8df81772d2222844548839109e2e54282931b165e59e4521531b8caa4c6a5cacb95263e2e02995d4df26555a0e2fa85ff1c21537eb5081b10e9e1d6c323840f2d060e94249848d23ee111466a8dc90e0617d4a6f56838316500c043820b0e9e48cc1d68aa11b92114cb32c5f52d6d58469198c70a6575a843a79663078e058cb08818b2b26500c0c780872d8e17bc10596951f2e4cacb5b56638c8e5b22b08c40f2d42191c1e381630316500c0c780870bde082ca67caa111463e5c995c3bf18e12a866868ca1102708041df90708dff204c1a08aa10dfd32ee28285750e2a170c3cc4aa1954232ec99581a1084a0dc42fd8b13075a5adc9b0842d08a210849aa8aff051a2bf2995ccbb2656050c1da875b299d4cae3ad8143076a51cc6174cbb8bf618fc65d8b030eb60eb4a2e4cbb8eb618fc65d814326555046377829aa65717ec918889901460c3ca7f93ef160315c49804aa182862a84580932b2cc62c4a995c5fb0c7e2c0c589932b1472160cb4e532b8eb217ec31f8c3f114222a496980a3287653fcb088afe95432a8499587590782582ca0856638eb24c2c1d294cfa8e650463ac85fb26c24fb43b884210e26226405194ff0ae215fc2ba8bc91822308c9b1d6530c4a5072995d683084a050c4a08bed127e4c2c22b9655074a2ee49da8bcf2ca630eca66936d265630ba550caa10eb217ec31f83c12c1651745fb4cbb8bf60f04b4d4b5187825172550c14317fa10643be896d185d200e9b181348dff2c3c37f83b50eb60dc4301864728ba48c45fc888f112210940d092d324da30cc9cd96af08a210b45e58b5117b51bfe5f486ff028630cc3ac8457084a12541d2947318551bfe58796bf17f10d0640988030dfe0d0251dc57529fd244604a8cba8dff050c0ec85fb0dfe24362298701875a5ada37fc75b075a525c5cf434190060d0440946738d5e4a3a1a0c1590eb60dc43238a3b121a2444b608ba308a64c343bd88b1116649b442f92f31d8e0df43b7837b06fe1e1c2ff83410d721c0437f867310f21b4c11c8217048e0f4c5a58459225928ee3ad8143076a51cc918888f25a64c3471d480390262a8440181d914752d461469354947728ec5af84250bf618fc0a1951f092a10b49cd88b10dae17045ac4a3b96a23e5c5af480390262a840ec88030286504451d930a9693592c3b84a3b8eb20e94a3983c508ae10942fd96b70ee24d849f684551132108438980a329fe15c42bf85830aea2d2451d9665147d2d26a6792f51691533e5958b33166e03942784a3b83ba28ec51e83bf2769504622b814326160e941e28b29276a2cfcadb891b123a10940a19653187653349b68b9f265704ec01392bf007a4caa9dac4212cc65aba401c1d910060e94b4681430eb251cc7cb8b6896370364a08480383b2533cb46877b0eb217ec31f8f971006125421696b7115a0efc2b8857f16364ed4b52568d8bf65a32a67c5fb0c7e103c2149691114222a496980a329fe15c42ba94cf2736113422a880316ce2d0cb4cc0e502615a4661f96af165d533e31f94cf02860efc59f96912cc70804453880706dd533e2fd8b3f2b6e2ca4b5796991152166c051813529fe02542bf96a49543204c5508b5b17461d640a18f9716d64c2c1d2949717353e5e32396609543204c7cb96631542533ca50864708b2109430183c111464fb4210871303aa2a4c9859665851a5992b57c70308421e22550cf972cc65abc30183c12d6e11540ea8aa0ad5f3e5ca6796638c8e10940a986032cc6116424a83a525ea5abc97a842508b212541d286470c06050cb2a96cd0eb251ccb5d8d04a5eb0684b29862725e95b3632386030286328471d874f0b82214436b87ad112205f43b7806b00e61b3412f82591c3241742d692a709f5598e30196631b32346c1e096caacc7054c3018143261659541d296630eb251cc6a896cb88aa5adab31c603028632849b68e3b0e9e170442886d70f5a22440be876f049a097c12c90ad20ba08cc02194c98cea4aea359c6b325754f7e6e88dc927be4e6aa3ec73102613e5e32396c928fa5324ac983c5074a191c0a981431f2e598c3ac844d2c163722b31c6031ba2328461f84191152229c187880710be05f4b31836ead933594b308d98a9935324b638f97874a191c0a9860302865adc6cc8dd1078a30fc20c8f97194222a4453849107120c3c40390c902fa08fc1b74f978c8e195428c81970efa30fca2e84191142172c7cb91c510b64b1428f91c0ad8f5b1c22684551a4d5b1e6e884491ab1532624a842d0c060f04a6484191ba25ade3ac837ca9930f04a44c74f233d51f60a1840f0852191c0a986030caa0f044518dd12d02065ca2e877d187e172c45088a910b60c3c282817d1c6a533c03594c89027204cb5b947d161e30cc323948929e6189c918888f11224b4c936939b276e10b42288bcb0d7a2f6aa44cbf9076a180c3ad9488a8fb5adc409947d17460dc4763875b08a653441be56c58e9e46faa3ed47d076a1d6cb058e3aad8713342b756c1a4662daab5bc8132d6e2c3c1e08c330eb2582c61556bf87825af630186470832228c61956b790265adc5ad8ba30c8e59845b596a126162cec1d294d12d77108445156b79026180c32a86472d6e5a840d8840f084a0f044518dd1032e) (q (ReplayFast.packedGroup 6 0x1074b094c3da70230f27cbc85f27a930f661e96f11f2e5becb80870316724d9459f57018c8e5c042209690ae0345e43238b3f2d4a2e7c20f96ffac0e1e227cbcf9716d24d945b74f979f2e45e45c49609173d5a8e2209626987b4e0461e53bf8aee155a61ed6f1277e5bfc5b08a450c8e2dc42ff85812e022df43ac877b2e060a345bb84ad0b7a211c42686d725a620cc448939b261a1e4c61e842d16a61c4cb518b1cae075bc45b885810b5602e4381853316ed4f962c0850527c95c06b788b4516fa5bc45b885ff0c8e1d643bd84550f2a22c436b931f16ed5bfeb7896fd9f2e2df29dfd6f102da2dc42ff86470b5e2df43ac877b16ee12b49df85bcadf7192cb2956f78b9a4962b78c1d72de25bdcb7cc1a127c15bde9c096f1081e109c2d583c10c065bcc9ab96aea86f0054006801f299a4e7a2c8c591098a1814a1b9294ade3075cb78456d81ca15b2805c71f0e6d36a66d18da920163672b79c647114637dc98f8ddeade35bc437e96ef0c8e5bcc32596812dee103c0db81b1033a053c02182deadef180cb7ac14710955bce2d587032de35bbcb40814712515bbe3bd877d1b515a066d18f971bed59f63ad83af0ee1582e323967ca7bf110421c8d98844b110421e8d5880d301a401340df842a037c5bc8647083a584c5d141678a4616f206fc1d7042a4f7c10a8dfb0eb2582c6f9406982ce089403f80df099a01a2b31c84110995976b2e8da508823742b2ec433089a37eaafac41d08323692a67d0a120560d7c8c95423842a508c20e94ceabcb19dc38682a105b10be633a82f8a99f508c3239613286b075c5d154239b4a3e5c6fd53df87760f045bc53b5a33e0d9c83853558efa4caea118c3e8dff57d416c42158dfe147c10a509586f2425411e90d6a1971a0c34687672c85406e34686890952579243ec4a90a264ab228fc79d195109ee6d78f971c2908563a7821504f61bfc7488e8d10fa050c24e83a507960f1c0c38183290212647949473085a326428f916d048a1164b6d90de9d0315bc39585689cff02e47e04215a036068437f82150e9e12441e383cb074a09eca40887d0286061c0c1935528e638ec6c88c99276a114c6828e7f1d024524786828d048a5b6c865501b8dfe08541e3827b1dea597c28f4aa182c60e82195c655032e1df428e421584f60cac24a842d08b2115ca4086470dfe21f40a18aa1273622c445986d710be4bcc5ca8d511b2205641d6887506fe5adc3b78c992d060854366809704f92a86a408e3b2cba366243ec27b03610cae3a7864704f60cac216851f10fa37246e885f527365adc45883632bd521f60cb877d187e1064450919f102a50e228fc6470a3e17d471d8f971b91147e9ef877d2cc210644258e3a8657125413dc6ff0e9e09ec43e83cb078e12348b691f70852109428f9663088a2afc66a832b18e121f613d874f0dfe10a4212851f10fa050c7e28647081e45b408e8aef157e17d4b67487d831640ac8df83ad06b20d94b319193214200fc24d916d0ce6117443e938d2436437c88f870305c632ca28fce8b0c8e109420786ff0a324cac0a1814d294e3f14b4184b72406147c2958789286a22a46e4884f0b8109ee13d848f09261d3c2148425081e191c37f96ef2036533c0a1814d04162a843bd8f971b9217d442554cf82c6191c9ae818b031e0e842f7860900b6027401f94cea0371bfc0b18647203651340a1814b2d06421411096c727be5984b40508587420e643b18350a037058c9ae818b0742099411096c72356406c1b29084addf598c77a83ad235509ee32384930dfe1e443a78429084a103c9958143029605340d794a72d0609ec1058aa10ef63e5c4258dc884f7024409a812d0e6609fc13e827b0a72018433a96e1004e035c930961f046d529e04994a6addb2c8c0388a4c92e3011c4b856eb896e01140d856e9896e12d494580410d4e09faa03d40710795b9e02192baadcb0c1c92f56e3808619cab70c6770cf21e12b6fc13b06a15b7615d8f9e866f180c19b96d8adb708bc11880650d915b66301815302f95b5e05a82a0adab1bbc14f56d183ee07ec16a4ef59dea11342228d989deb37442298d649d673acc77a52f18c964bc25cac5f50b811bfe37f8b948abf157c31c56b187820eb45af55c38086053a37fd6d10e9e06f437f864b0f3a4e044a294532b8610a4b238499005202840de8f2922da048c014936d2a3e03dc1c4845d1fe2437c12282ed14e1570e0de86ff0c961e7433385d52da22514a29874f0cae5ac48f181bd299a4db4a8f80f71fe2070c8fb845d22da064cae182a7223d5ac60de848d299a4db48fb80f72d615b4e214879d09395b463a781bd0dfe192c0a186470f3a4e044a2945322f212742078425299a4db47e2935b01ee46fc7f88f29020a05ec5218a4d2d9f1df442556cd8bb617741ce56ab8bba176c1cf91a12d551d063a08784ad93192cb60c42929cd5afe0658556ab6756cc2268453154d5aee02b8098ad231decb4856a5973e12b45c4569d8eb61d64633569b8efa1dec63a4eb382ee05ec759500b8eb224527fad17320223fd41ab900aa86b1df498d9434ad2b1df43bd8dd0ad2357b49cd45d78bae18e2b46c74329613bd680881751de9537e0de8340972b06c40de86ff0f3a1d3c9c0864b128a514ca7986690ae240ac8bc8647081e10a45ca83a50052) (ReplayFast.packedGroup 6 0xb0c871563f889a5adaafad42301be57d45b08b7916e610643be85fb16ee58fcb568b70abeb037c30181d91b4a1df4afa8df329bf1914b7a53e78b4e19349f35423a9be508ab7ec42d081e1252a11c0df28465bf45b0542383b2508a452d2bf125215c445256b38dfa504ab40c7590ef65a02b56c6410bf625b43c581431152581c05185712a595a8e2ba8da0ad03206c48a8b498a462d22b1fcb6116f22dcc5bb877d0c8219342d09607028625b41f5840f0dfa4ff417d56078c9a06c49b8840f0c6a14f43c584ab2c0d586e098813501ae015c01355bb82da192c2d293710c6a504c29e870b0976010409a54098bfe5022a32c5a702694ec69d8853ca86f49f43825435ab760e72a15c67b004d4ee621e8d10a753169c09853658a16163c2a05249828651ca671cb670ae62d8a41dc57319c50df60a1931c844b1b3c3b740dfa49220ec06f81bd03be08941be85f52c5e17d4b418e211f2f024ca32422583be076c20e924908ee20ec3cf83bb01be06f47148af7146228cc3a7963f237e08948fb8f9707925204237947303424dca7cbc5f51f8a19346508f971ba2169c9d44f97a3ee478cb2983f31a1a447c1948f96844b077c23b81c3044a59747f881a101ba035c9569370a49320eca68837d03be50d243bc269074520ee41d88770c924924303942aa49316748bc837d03b6075c52948779076037c32588770c0e49240ed8ae515a617fc1be487783b6075c524483b877606f4b0d859d0c921694a9d92fb22f2176c2ee946d286e075c1be8b9f171219145ca93a926ca1b3c0d08b2926e24ee40a1936d026203fca39887708c620ea1bec3bb06f9586e62183bb01be05b48bc81d706fa2e4a9d4c6450b664bac45088a92636213c28193a8972b19143b79397112212ac36b853d172a18d49b9560d8b4e14fa9f3d371036218d46b753d58ede0e6c3c447739036134c3b95265830604d2510ca210aad480632292ea9f2f0adc6244e4f8e6e13cc29f4da98c92162cb0293949adf10ac63dc70f0a81288630c860d2c9d278632089158bf6288241dc221074604d401e926489d3171c9ea42158b8e3e5a06fc1df122901ee48a84e9042a5a0406f807b0c0e192c33285af122a085427480df00f6181c3258665159627846b8875b075a4e046ec883b0b2e37aa4f0c91509d2085456580df00f6181c325866519524e046ec85710b2e1cac6fb8deb0eb21dec9f28505098220ec41e884127ce0efc41a88b50e2a31f42d5939b1a6610b4b59491581be01ec303864b0cca16bc27496a32c35154e2298e4e89d3085448a84e92c92037c03d86070c9619942d785a90b2e36a4b8a960d0aa622c49868d6f2e0235aa2a9c21500f6037c303864b0cca24542d7960d09d259246d486430bea1b5c93686c306c61f8a274c0df00f6181c32586650b5e037c03d81630c0e5ab41d2819100d6063c0a68143122a190c2fa864b0cca15c465482150b52165c395874f0b82211c4268ef125fe20cc453960d09d2020c63d84ad09ca13044f089e30aa531ee32185f50286170477888a713b627742a9c7e3255a103cb2344e98a3212dc03585f5013a015cb8884ad1fce480427284e90aa62b22274d3e509d231eab88c3bf18ed5836b068ad0ad5b037c03d86070c9619942d796ad0eb2037c48a807b0c0e192c33282151b53190c2fa85710c9616a43b888910dae5c342568ac528ba5c446d456ad922a037c03d86070c96199410a96ad0b5e2b42b56c215122a037c03d86070c961994b06c5a90b2e377cb808df0922b0eec06f807b0c0e192c33285af2c1a5ab42fa891506fb1d64220837c922b17d40ed949d122a2b72b56c07b0c96037c3039248ac1b037c03d86070c9619942d786430bea037c03d86070c9619942d4874f03b6583448a8759095a1464b568a8107925ba48d7560dac1a2b72b8ac3ad15515c4e28293beae2306842fa86d7106a1b0c2d581432e1d01ee03d81db2e155c362fa86430b793f4e7c08ee902063f4aa27c097289d5c2e10a970b1ae60eb43ad8dfb08a60df42fa8df2ae1708546f985f50e9e5c2c06f86471bf61e7c3ac877b289a31fc1df881b169214ac7e2570b842a376c2ff970d18fe5c2c6b9875b075a24546f9570f884e06e2b86c3bf2d5a37cab85c2151bb6037c28c83c91be61d3c25696e90f3e480ab84c6ad09695c161df8c7eae07109c0d8563d898a1654b1a532f88c61af2440d32f0dc222029efc3c928053cd61d283ad14de058c6b947a38c8e107c3d141ed8c8e4baa03dc2150f3e037c0de8f3503da0eec9ef963d012616b4304874f237e3ca4b85970523ee17d4321807b0eb25204b38961f071210740a18ca121be08fca8c563dad462bda9efd6a31c3107b679a82150f3e037c0b78acd1bf6376c32387590c12024c2d68df30e9e01ec79483bf03da01e43d887d69e6b08543cf80df0bfe5c0c1dd8f3527be5204b0c963c9e6b0eec2ff874f237e0f2479a97091c753cd62688643095a3cd43679396ae17120c8b657098c8e5832b83d183203a0d7c84356098bfe5822b82d6272c7d5c0e26882150f3e037c28c8acd1bf61d646f9874f2c3212b490183a5077e12dc63f814d28054c862ff9320ae03190c2fa84ad280e4f9261ec50310b1037e10a8c3d01bd584e1108278907717fc9f2883b0ee1145e37c85168a5f15dc297536596de))))) (q (q (q (ReplayFast.packedGroup 6 0x23f498589c50eb60eb44099473233e050c21096a119d1271621285fb092a362c216939b2d6e22c41df86d718be271498e48fd884a19042fd83a5078e0f2c5a48d7918be23f450eca1d04492d261d2875b2cd123f62b885b30c8217ec32a8d7918be0894367888f272e4b4c2698d8b273607049de47738c8217ec92188fd26161dcc32f92bf2be621a40a1885f2d42599c65e47738c8217ec92185710ee60eb41df93f318b923f632085fb24860e941e38773257e57cc48a81430eb65a8465e47738c8217ec92187731b061d6cb3394971122050c93696a12d5e33ca3b9c6410bf61d643bd8b49103509ee02080690a361094b75874f0c8217ec32a827b1c021dcc9858d850eb60eb40ac9667122a39bca1191ae8ee717ec1e3832b9b0a599c44792d3261a389213dc04100d2146c21286410bf60cac985827b0cbe219443492d310be599c24a842d273636521a0c45709290cae32085fb074a0f1c1e5827b0cbe2454434875b10be35f41128c6084f717ec2bf8d7d2cce223cb448e1480d30104a53851b0c8217ec020827b0e9e0cac1a0877300d2204c6b0877d083223f442589c58286500a409c5b30c8217ec32a94ec80d319042fd80690efa106461f96611096229c0a1885f2806089464940698c8217ec034865f257e21a40a1885f280608946364069938a1e442b885791b6e204c1df8c6d0122500c099814d0296036403448138bf636fc9b096fd2d6d1dce6d596611c0d0d0632083a5078e0f2c40988fd1ac21dcc1a048fda46630fc7608c5e8ee716cc32085fb0caa3584636875b02b21b3c3b948139b5648cc6bc432b8c8217ec921832b138627046af88132d42050c0a592bf0ae215d409a8dad11fa04c2409cccd2d5e22a4427931d0286062ca01808718d6082c4094d5f874a0f1c6b18d5e865716cc32085fb0655358e3ad92332cce525c448814324da5a84b578ccc84f7190413d8db92cc2389213dc51b0c8217ec0208d6304f6197c432886725a649b461f96af19a610a424a842d2736373213dc57f04f5358e32085fb074a0f1ca19857f19cf197c48a88670eb649b461f8d62921322cc42f876c911715e470e451b8082037c28d864d1212050c0a693e703420beca36840f19ce4afc98e896d0ae23bc43bd88a70f121bf42a0853f0a1e53c43048093111627c49c2488b812619340b0888b14de1b341d28b94a9e315c40a5814d097619f4620813499cf3e5c0d082fb081e19042fd8ce70cbe219c93687e31bed4f9e0a1864101be4f9c95f931d1de2229c61f94a70ae236742bc940d1b414f9e32080df1b4659846fb4ce78ae237642bc940d1bd5242628d937103424f9a440c0a3109e197c2de857119cd146e02080df0a36050c0a58881257e4c742b886d7112224240498134921315c44848dd5044a31e49f9c091026924262b886410bf6490c2ba89db13ba375c098813511fb036462048819bc62204a538dd8910319042fd857f0cbe219443492ff10be089463e8091026a04b42cd80c7222237aa112c3bf0449146e020888101be01042fd851b11fa16ccb8185ab0842190432a89091baa4fcc6b694ed8eb60eb40ac9667122a206ca11c88f09a6214a9f9d3df18f20efc9b08de892135c0c2d584210c8217ecb5792431152229c427885f2cce35ac9ef97112de523f6b8185ab0c82378cb57888111fa22a228dc04101be24249f988810a36367c9198d6ca7e719049ef96710a36367c6ea8c7925eb30fc760c6cf077e594228dc5b30c8217ec9218d9d065730fc19588a11152219c98d884f0cbe146cb8649098c8217ec6d18de3246630fc6b888a92ce223f605194f11bb120a637788288f8b19342d394130a7a1bf425596fe86831d6c48a404181be01040d083412e161f145bc8b8f1017109417d47c581be0d04b8580410342180c3e2842505f60f047108645028e4fcc3ac8e288f8b037c1a0970b008206846f2864d05f64dc41e09653081e050c2d5874f1be607bc4288ef11016229c1b78789057a53b21a0c04103b21f1448481430342109417d81bd11fa0d045c992f5168e11545c6890fa7363b0498e4909808207643e296a111fb068421282fb037a0d045c98b350eb21dec210888d074a0eb49858b568f8b076402080df0f8a050c32085fb034223f45b982fb081e2ddc425877b16f923f60a186410bf62ddc921931d257e2dc44238ef10ae215d496988a716ea5abc2d596530c4a50745be871327951f1632085fb03425c0c9b885ab16e65abc45480a3109e197c2bf8b710e9e2ddcb8684ab0a4a226c1eb8b1d077e3e4a020c0410f8a508c5c785a700821f145b584190efa508c5c7890f122604d4098805726fe4dc40a194d1129a2e6a3e2c0412bea508c3e286410bf6169ca3681350262015c47e877d08325984484814312da2e7a484d3712c0e24249bf48fd8b4e04d4098805728da23f45b4937f05f64dc40a1971708522cbab8bc42112da1dec5b7537f8c9a18d49bf9246ae2b18d4a0957018c6a06dab6cc0a32a5d536e09a805702611f163208b652cc22e4a020c1d92846180ca6d804107821f124a8c64512a11f160a185a7026a01acb6c83370f8a1d6436b931d1c7501069b881b128da103c31a864d0b4e504c09a81310a7a1bf402b80410f12491c4548a1f109e07baa6dcdbb29b63882b7ad2a70a855ab637e95cb056e) (ReplayFast.packedGroup 6 0xb1e163904f05725b72827c2c71efa0b1482742c7858e0b2415e8f729e8b59c47a28f3f0596413a7a2c2c11e8959c682c8f4f057e41ea3aac6c90ea959a623b83bb245159862118494a82b194431f9414aca35a945c95607a05646fc1b290a0abfb16e43a94d9b8eb60ecc2a8461d8336366a30bc0e32bfa189431485690bd317a40e54615878e29ba07ec0fd0f2a22cc45b88570faa185c0e240fd8c3a185407e81c4abf71e6498b855cab5b0e24ad655f5801e00341fb82cd053e1a1c1a855f3859e19caad6c30d04c608ba94dc34b069a005c3408236995732b4af98a830c9632c430195ad0b561e749c194530cd232ac6578571095a4c8403784c1253557ce6568cb7196256b49e485aaab5b17d406f960f1776329c5d395ad1949571665b81e1165611dcae28bbb02be48d4b138cb4a46b10b421a9235194d57162d580df1969570e42585c51da91be637c829ca9cb17eca7255bbab76076459555bbab8656ec65295c52466329aae2d5c32b7632943ad8cb12b8a050caedc3ad28515716a7d95c383be16aaaddc3c70a3e32ccadd816314de077454155bb878e32c465b851f196618f42fa95bb081e25946559243195a1934ae181dd1506169c4e281850269570e658816312ca258c0c7819102864c0c95f8585150556ee658930717761dec322878b114222a4969884f2cfe4c74653814329f556b6b3e957ba62a4f72aafd44d102136866d0844d086637c26d0cda10882371aa78d51f07a12296452957aa96f17c4a5b4daf8be236ba9b7c76326dd53b62fd96828b7f17cc2df547f8346576aa19c6f92dad4ef632993bca81b163ca0653af8ae64ebaa14c5f528fd4b2632994289e3715cc78d48938ee64b220f9c1f311253c662228f18a863105ca1c54238e1e150aa09c7330e5a14fa9fcc70f0b3e15029f8c2db257a0b527a2c2c31e894f9e0128013029d4ee609d95c2990f29ec0378c86a7671aa429c4fcf8ef61e32796cf2d02323f3a9cbca7f00de322a9c2c3b110e94cc62fd94b6a60b15d4b7b530187820eb45a945958b2a57126aec4491ab94bd622a939aa5c7190461f52658d7a16aa298c7030a6148ee2db9430a12b0acc8774f358c821e32760d2470c7139be2be8dd69c0719043f14dc183425c3a6d7c63d0b7908ae11583169b571b8427b4d798a1658a25f3c0eb17cd1626285858928391c2e9908df6899719642658d788967163428584cb0cb213149e78d790e1612cc91d4d798d26493c9824d63898a06fa6afc2d90e6e0c2caf24d3990d654ba696d4a3025931be63788b09287250c2e047758d9e0efc3ba4845908a071265dc63f1975339e100907291fb141447e4c998bb64cc264ac14327f1323e110827498df205c1f74c6d8afe34b2635c3c1077e2c7262ec16d18b9317e1d783c316b531762d282fb0c6a4ec2625c43927712e5635a84ba84330cd494f8218969310ccaaf4a1f80f6323a4fdd2a705bd2726021820a92b307f40fc83a291fb04b409a80c70ae2155a3b0c5f50ec1229622095fa90070914ab6477383fa07ec202465580861aca0dfc0e50e3e21ba020c65510061dcc2fa86450caa06fc06f804116fa56ec3bd81431252170437e8ef12826229c31a87e3081e0bea3b9c6550ee6200ea9d80408f8b1c3c16f4773837e037c5bb4655837e037c020865518862dca342c4c10ae6139232ac0410cba01ea2a8c159089e312a28ec6d703dd06fe0a98041037e14742d786032b76050c1e081ef10a21eb4401451d808206fc2d780df1bee56ec3ac814307824c0419b41bf81be076402085af0ee6180c0a986550d0a1dec3ac87c527361e4c0df93f50e2619142d9888f1122214c42d851d097e140c2a885671bc11f16322860327e11dce03d8de28d0b05bcb788de88a37112469c44f38b5a13fa034c1d916e5010602087731f2e010403487730a361d3c45284f30c8a5a0c3c885a7026a27143e280910cfa1a140fc81f713f6256437186cf212913ce4528e110f22287c13d814b0b4e04d40488c4119324f141df86cf09e646d23b9c041294e146c06f80692e16380c3b98e210c8a380c2ff88fd084a4c2c24a8d871c5210b438048fd9b76598471447738a36037c034970b00820f1c1e58d87191e502444792d3261a38a228dc0df00d25c2c0208de50a363cd42d080931be619142fa864d172a1b3427d84ab10361d646fd451b81be01a4020970b1bca27a44f58df30c8a146c13d8143263a3bc44538c3f1b4a068417d840f0fc637ea28dc06901be376c020970b1bca0e946f9864d0b4e2e5436793f318fd01a602080691f2e146c03480410e9e23f445287910ee64afc0a189c18b4e27123b9c7911016193432085fb0ae227140a1814d0ee64ecc4e087c58f8a04d24e0c9c10af227223e2c14b0c9a3104981850f081e1f12452c5a7114923f628d80691016010432085fb11fa2d2432f886710d249b442f8c3f1b5e0894637809128c92d263c88571138a202c320940d026a02445a48579192a4bd46e04b499b5e598470a49c58c9a4dc40c5827b0c6a021c33e95ac91fb202c3a786410bf60e941e38ce70ae2229693283cb078e202c3269371036218d40ce84930a7a0d2c8159193254e204e1af90a0901706844054773a63a211c2d986410efa4c6c28188a484f74b8c9b840698082529c02080690e9e146c212827b0ee6)) (q (ReplayFast.packedGroup 6 0x2b2a1bdc37b2c5e4bb4533562f955e2af49198af086f72abc526815507562af419f8af3088e1d7ca61837aa92b0cfca4a933aa5db2af43e78acb25c24c1c5778aaf15e62b9e99d8ad791621904aee48598efa106cb2c47d38e2a14142e195388f9f2b5c3e98abd15de2bcc32084150f9e2a7c21f8c3715e11f4e5798ad715de58bc5d396ce8f9f2b5cb178ad715de0794526815f2c0658549768abc8b931f3c3e98859108217242ae4ad795ae299c06f8af095af2bc45738aaf075e4e0456b85ff15e6519e21d96b6a6531304282928295cf2bc45d38af3157a1d64ad388b310be2b9c9948a4c95cf2e9c55e8af115e6569c45a884115cd4bb65578af12e8210bc57991f9116a037c4208a6728ce2934573c15f2dda49542b885a30b2e031c9c08adf15ce4bb456b5467955e10bc57891f911664bcc0aa9466ae832abc57783a715e25c663ad94e4ae2f16e42f6532b8efa0cfc20c932aaddb181c9c856cf955e10ec8fc88b310be2bc42fd967cac6b0c4c39d55df88ca4e22adec16b245502160b080852489549ea66936d01f1548e0b581cca82b15d4a7f941510c94fbe14e8459053d4e4e18186c52569321e9c98c8700e601b456b5393adda2e0a353c6a7097519ae303866aa59317741c6903c8517029c374828aa0fb1c3c29f503d8a6a08d403285eca01b4e4c2394c97ab7a2b3262ecddb0af637b2440c015001a02721aec18303610d6e1ae888118ba0d6c806435d9fee41f41ae906698bb4064440c36706be45f23f5d03d2a460b2c15a8f3c8a171fac3fa8139843a00141444081826a04c40db81b10116020409c44bf897e2c9c2858c9f110229fc0f08c810c9631747cb8c96a2b310a496f4f978f3a514a1b4c46106d131762858c9f18ba4e046454c5d897e2c9c4408a7f03c232040ea8bb719464c1c632875f02aa194c30084c118ba215c45984bf164e220453f81e1190207545db930718ca142c64f8ca30c3a4cec6394c5d8b66326a440c50b193e12fc5938881190205b464581d7176e166464b8f97192215cc28284c10c9616bc3328ca30bba1dec92a922b018e0384216855718ba31527cbc50b193e12fc59388811902075c5db816d24b6066c2d293711ebe04d262ed3172a712c0632296ce9103142c9e48c9e8c2f169462e82fb036218d4022853c8a1712fc59381e5190207645db930718ca078c53f85fd1936051c0f788510dae1eb443393ef16024faa25fd159193e185c5db81dd03be29fc64084bf18ca058c1e38a6f1916326c2f8864124863244405864d18e630fc7cb88a9192e142c44044bfa2b2327c30b8bb703be32040ee8a7f097e328a7cbcc9b0c82152c9f5952f0aea322c7cb8c908a971904aef44bf993617c42d986410c9e1dec3af8453258e4b2445688b1116e12fc2b887d52a4e31cc0cb971710b2031c2a585030ad2325aa93c5711016109464896f70afe322c04986092c69185e8ac8c9f0c82257c4ae815f0c2e29fc0f38c8125fa4c1c9c4925518ca10b464d8ca32d3617c43af88ad0afa16142c18c9719163244077911181d2182432692ad29b9185e8ac8c9f0c2e3204651895d12be444463292fd18e61904b8c9407abba22c2888c15f188e4bf4a034617a222185c64b5407a80e549ab8cc15f188e315497e8c730886257c4ae877f0ebe1e6c38a8c9701c6166cb8c51598c964c448ac8bb7188629fc0ed879d190145660cd86070cca16bc0af81cd262245642488c810c2e325c0e580c70c0e29fc64d942d27023244645850509824efcb8dc83d2b0b1b5cb8d515982be072c303866512be25740c8818f22b2015c2d49584a2b3057c0c89159034704ac0d181caa80f117c0b59387078e068cb9190850bb64ad41ce868106a144464af895d03ca2c9c0cd815f2cea500464d925519164dc431e85f1018e324425694072221185eba0974514fe166464f81e52e8516662cc8616ae8b0784ba1c96f164d5d064af895d01c603bc0748a7f03ce078464f8b270336192c95681b2ae7f0e041a55015a02a0d941af9176a02b40541ab900eae7b08fc12890aeae7716ac0f081e515251c76afc8b050e3a2de227ecf0509be473a263c4c709f95cde0069736acc31164b305739829a5a82b9bc0af27e15cd620c896cae671d6c1d994e4ae6307dc0fc83cb04e95cbe4e889b7145e48cc49c55118bf65442b96c75b13c15cae05782a0ae5309fc13b805b046d5c9e95e82db04155c9645480a327d55c8e0c8818f00ae00f409c542b83ee50ac95d4f0fa29643341238245047647bc78790872e4300fc108571f815e0a62b8ec74306995c6e9bd85beae33057c96e81cb0266068c6205717832e056422281c4ae231934285858d18f512ce32684b29e8b3d1416f96e505a93d1602192bd25760b6c33b80af060e0a82163c2c71e895c3e038858125495a9e14d96a7053d0dce1218372ae1b1bdc14f570bae16419c8be836122e95c2eb85907d06ae467ab85c35506b641c2b81cbed03ba2ad2760c18b032205342f185e502c23b02b7fc65b033648ea830c20120c1418e20b833f0402418ab7bc14d03611876325861ca9bb4e24a6e848d1d610bfe10b82fea60b4b4c97f8715260a1e4ab79c5670ad6133407a56dd802a08cab6bc2532a955a9602982ed04395a2602d8265013d5a0e826906d048e40c2b38c3bd077e2cf2827c19b039d) (q (ReplayFast.packedGroup 6 0x311cb9983a9042e4c8c10a8ccd0bfe5474b5b8cd8aa3b5e3c66c4215842e1df4221833f083208541bb95dd101d4c8e97e8cd72a3a110c1bb9323101e4bcc308926d11664cecbcd573395be329cb998cb4a88f09d4a23827ea89354bc2609448af4b111c974c75f25d132ee2288cbaaf4722d4420883aaf431d7c3ad8d0e847b08f4897497780f625da9d7c7590efe4eba974d33b11664bcc0aa833f25d1576e3ad95daaf3f0f1ca0d579d8ebe5d4abcdd2fd187e3362b15c43b2c555e6603d8a94949b4e04526579781c211b2bcac15f2c292936bca8ca9149a1e742d54a4d99e25e5467987592dda15c4303865d285a16bc2cb8ce9151633ac03d877b0a0a2f0c526815f15be5854676960f19995e569c08b332f2a16ac67981d703c22f0c545864b0b5e33c433283c30c0617749bb96b6a6cf03cc9b35795a7022ccc3259795128a2a2abcaccf103aa2f0c983861d19e632f4a308ccc91fb1a1403588fca56f191c2714af18032007c07b8af08eab4adc3aa44e38be612b42b984c109c551a62dd9468af271c542ae532582b24c92bc1c6452f055e460b08190af1f11442238ca6af1b1a043b2835107395e2e0ec8b38af135004758578783ca2cf2372c14703de0eac3725785a17a094c85457838be61702861c6d7296d3c6e2568f1aa147085c22190a307ba430a858c21721615e0601e814eaeff011425b577d83ca16aa992c33f032e1064992532399ae1df4a8e841926460ddabbdc187030217b2bbcc2312b1208bc341800b02d142c622190b0aeef164ca0e57758d021b8abb9c147266121b6bb88b3c88731d7c0ac843908221dfc19f886caee3078c54a576f8c9619a299ed76f0af24cf2bb7ccef0aea33a2bb6c1e1152d5dae0eb8b3caed30fc41a656f3ade603ea64cc5690e412a8664c8aa0aaaf09340f8c6b909be1a74aab81f0a6f7060c1eb4e07850a1c421fdc3fb0e8e0d42510c0df1842288471494f702860eecbb44a21a6f6389406f8c2102be49540638645142628440f38ae52cea038c7038e1f2a5e13042bc886510ce4bfc9368a20a9ef066ca7b537b81be30840cd8b9307860794714864b26f65da671280df18421914a41931d0eb63bc46c588a7174e48046df576789824e92bb2d35b03655d8e070937891fb130447e5761812204b2bafc4c10af6156ab3ccecb0f2d4e9638a93a4aa6f1414b3c55138ebe4f4a306c5fb0af21834a9b92ff1082219445a865f0c1e544a306c5fb0eb2186430688acaebb495432d801b0042432cb0180f8acc71414b3193bea8c7066c32d85b72dfe0fd480d420588ce08129e9d52f0e2a219497f92d327a6518abadc57b27855d6601f818a8347057c96e81a318815d5e1618f00aeab12b43425753887e32eaba8c6450be6212aba7c83b0aae0bcc216848aae9b147443347d38c7e15d43e951598c9a45629fdd3fb03215d2e326819b280206caba4c44b0e2a1dfc3cd5747a0d642e411d912cae8b1934b2957418c9a5c042a156f9adf211242258bb8adf32eb422a8c74adb752eca734a7194e2314c0ee81e317524e2458b555583fa07e41cc41398d761bac17a81389fcb0874aaa86d09d533aa426f8fe4ad9f191461b56a9812e491217fc32505fd57c60308303045d4f8e0b093e2ab8b0f04a415489a4e61bbc926829ea79b0d5c8c653b58eb649229d3c6d726394d7e2dc8350a657050caf84531ad5e02e49ac8530a5cb11149954897912e4b9240cc15f03950856308821487db1df420e83bb067e1d6c10a86112c9e517445085c7274d08563ad83ed264a085440c5297988234b291ac98701be248a81bca5f00f62b1a689c0b101f1312e4738bd183b624f221bcc4b086e2f842188bd0886f10bc21b8bd2996720ac0614cab8216041474a405d82c20172625c433189502b6056819b01ed2bce15b903695e307e40fd831895df3a9408b8f2a8abf34845ea84451a25071e0e3855e95bf32cc5778adf165650b497685dd0b5632dc65a8cb101be0f0c3ac8bbb2c5a48d4b544aef996a2b7c5958cab196d2b7e303942d195a192c33286670b5e1e7454195c50b552b2e3ac89092cfd2af622d845f06a52abe9da9012843f00bc10f9297243d0fe6b6d838d07f12a461fb835094f71a7c164954a94cf057c9af4a4d8e2a03349e687928f9f4bfc96992590b9a1e4a1bdcaf3066f0dec3e78acb084a2a4419b864b15dd0cde57885fb066e0dec3e78acb0e9e2af452692fd14ce573c53d83bf2d6e46fc22983c7155d2af657883370f9e2b2c0b783c1237e2af4a784a91a9ce0dea19bc7cf15960dec19b8aef084a2a4219bd48915e217ec19b8aaf0f9e2b2c1bd8adf25fa299c57984532d6d52265788337075a2aba56fc33706f61f3c5658a4d2d9e2bbc0ec8a67153f53c422d930895235be41bd433786f61f3c5658a91174e299c0148af12e8229341e081d915de192c03d8af329e62b7c3ac81430b3a321c19b4a91ae821f3c565930714ce0dec5788a4d0782115c5488a9f0e9e46ac22a8af295230dec3e78acb084a5984548842129115d0e1e3930aae831f3c56583c726160deab67c7cf0f3a2b2ab2cc79d27054bb63ce86e69d3b17e42bf960b1d3a53fa55ec1d9260e299a1bdcaf106f6299c55e92ed15e658be56b967ea5db2bc49768a4d0782180cb1f8af2a5db2bbc3e7851f15950dee1bd87cf260e) (ReplayFast.packedGroup 6 0x2854a39890f074a10b424bc79d092d212e50a80250d1a0d444e58a1900261a0c33d801b2bde212c4d983ad067e45d40148957046a4aec85a90670476449a425ca190bea00943468351139619143be841919ce34540a1884a9a2b57bc009867b1a224a3c214919f20320d648be4d11aa0e57541ac835f20e1339e4e584190efa28642fa83c729be241a657c2712e4127de9c4925508c203e2317c5712b9a27da315c62f0c5617b2656c08b0269329e65382bb055e439a653cf75054a3d925cacd59086237425a3c70d2d092d0e922860926a12d060ba84e495cf14ac7d14abd84da1aca537c6e92a7d269e3209725187d268e0f1837a933f17d4b3349938c8a501a4c8c64b1f2d263676e896582223a9a10ac7010f3a32a410a49479ee23d0c1528f60842b1c043ce821508c2066c3258a891f2e177492a9527036523f6bbf81b2905b130425685050d0a4cd42ab470188b611843808d2708c2116c695845f042a10b4692863d1a5217ec688875f15361dec0f1890f2d6e22b45a18143074a161475886091a451c06380845f08c210b44168ad72502347c1d68a6e905b356c5738d1c8e03117c230842d1a3635646ab8d5106ff17d4380421588c20dfc9e48d5708c20dfc9e48d59042a117c68d842d0c060ed4b5b45d38ca20ec626085b3095a214c2e9882d108223f210ac461042a2d3c22d8b4308be2d0421684190efe4ceca4a88b10c2257721bfc21508b61184216837f0c820ec45a18b4f280e47e21d8c46108b60dfc1d88d2b075629ba1d8c37f085a47e445886d708c2116c0f792e91a490dfe10a845f08c22d042fe8d1f08b634443bf841929be346210ac46108b60dfc6948d2b08be34443bd821486ff26340af845f08c210b41bf8d1f1a3a263c92a96732cea4b840638d171a2a183468d437f931a0ec4230842d12ca356c3af877f132218f42f8894706fe22b24a3c461134a0f2ca008946932311849708d5692cb11841d6896525c229bc6ac49658efe08560af845b24aa259424683cb042a3d14b5049658eb60ec42fa842d06fe259431e88ac931b0ec422d845f08c2269c4c68991134617d499d93152ccd0ec6230842d0762264c1d2899e94df5c646ad499f9aaa354c2fd96b693270ec40af845b08be1184216837f132617e468c8d551a4a1d7c3bf86411159264e5378d3e876311846a883b1092232a21d8c65b08c2117c0af86072196266c0af86070322068c1d8496582be118492a879107ba267ca009403128f5a8410a43dd8c0e4bdcb76437f82be29bc230894707ba0dfc4cf89a11a8235342b9974b1a910dfe0af846114de251c2b8845f06fe04d404889650af2085468b496588c2117c10a8d14928f057cb3943dd8ae20ec63ce866a86ff15c40af8a6f25ba116c230813502620244071837f0762251c1ee89a1132e54ec2b98998928f11840fb81fb133e0b54247866a87bb15c409a9789030a5a821d8c0e302be116c2308d4d0cd654cc2478f4486ff15c409a808714de0dfc69e857f1a8a1c3c1d8853e86ff15c409a808714de0dfc1d8cb952bca12ea1bfc5710aea15e483e8d3a862b515495d42ad83360bea10ac45b08c20694156821503fa07dc4a3899120c607dc0fe848d20c10ab6230845b034a19ec01080250d1a1a2400989931292083c14c8abd055a23dc1d88315091a518cb56946d0e2206bc8b99010862b118422d8993004a1a3455e9062855b00943468abd08c2116c01082990f221234156421586e2118492d819b08b608540af974b280259d496e9673062a009c0a0834d0cf21a0434387110e421b8c0d8848f0e690c56b7b8087091a062a156c33f055908560cd845b08c2069418a842d042a10b417d9371091e1234021837e862b116c230842d034a0c54247848d04160dfe1bf83dd162e0ea467343dd87564ba48398201189d0dfe5a78c5704020eac83943158336116c230842d034a0bec10ac315042a34aa18ac75f273222c436b8315168607bc69243158ebe4e64458926d2c164ba45a342159aaa2d3c32285f7028e0eac92041cf8be222b20d2c21506fe0694216846108b632dc59592e9194d06961bf83dd042a0dc40d289650a0200343c78371039e32dcbc7819b084a0c54406d253053a1a1c1a74315884a5b6a0d2c65b01c24da4a9e8c47062a18c40d285dd0bd640f433f86c7053e0c6a0e7cadf165632dc2fe875f0336073c0718caf25d2329c320877b115a15d44058cac862b03849b4953d062a0c740d2926686ff0f7410a881106e20b8410b837f2ef20ea440683d321712036408837f06e20f74170977907521e3c10b844308a220344c58cd90a02069c006842524a64acc85f480d842a0dc41e9437f90220854216845b101a0ea41bf50a3807e027a406cb2f19b205549c292f3116647e21bfc42d1022085c10a90a3167e0554bd08d0f06fe180c406888f27e9428e2168811042e4cec45992f312c70cfc1bb43dd842a20444798155076226143ad90c912c6085c1ee842d08b60dfc4c494c312d50f7686489631022085447983b103f607dc0fc81fd214625ac1ee90b0a14743244b18811042a23cc1d881f926461dcc24990f113110f761ee84432146124cba350c983f607e4070846106290f7610b8443218242dc85390cd07ba1234864532383f220449b4845b12c626242288f0e842b529c40892fd02be)))) (q (q (ReplayFast.packedGroup 6 0x23b22dbc5b70e0248cc46647018bf651b475c9233136a26c4b4789ae8b6f147c519453b866e0ec428f8a3303ba026219bc3b10a3e02640de836d0042006c29d80f7066e0774065844d0a3e1a3433d807b141a34744c1874b08363f8c7f8848f1fbd14ee1d8851f013206f41ec946d1d721e44a7683c72e5e18bcb3f92d707a90cde3ac877f032e129425488e3066e17ec31e85b32cae5054b3f857111b622c4326853b24da227204cc3b106da16dc04c851f12721c04438c57d0aea2304a3689328e0324dc28f89a71271026e3ce9310813316dc477860307620db4009868d0cf6006c38088c103c624e404c879d1262026c3a58c4a8e0351b449986472792390c49c45b787620db43a889e3260e16dca7888708b6f4c1c0cd865b07b216dc80d863b0c9a53444818701092a0e944788907136e111cb5b4907ad6e111c4da8d151361240e4788759280e5d22478c9bd146624745098d251455237e13796e690e31a3433d874b07b200941a9801308524a3c9f38d108ea30f64012868d07624c1c1a9865b002619ec9c4815f13ee1e448658029091a061c95d875106b51dbe0f288f08a97339c2fd80930c5e574c36683bb07aa21a442f876e87ab53fc9f58a088763152c1d8890306da0f5443888df120e348a478c1e71179237e75c85fb03ca350451d88652c4a2472438c54b0762240c47883df11be51b450688711465237e48188f107620f7c46f891291e30f541d8890327023ae447181db120e24e21eac54b0762240c1ea88f10c124e0475c88e3142a196c20948f187be26dc4898c5f0eb60784471946d141a191c5118bd125d521c6b078a2287bf05b404c43d58a960ec4481836d1a360f540f288fa87ab10bc1d7875b0bf60f64012868d06a619442528683003607940f388bd113616b46a0823507aa23c4282863f0aea28ec8b89511217639ac4328871048e0f7c9604d1b8762240c3048eb91a76348a04cc4a50026129c00d86051a3616a404c4bd1873658b22a5c90317a228bc1d8854b145e3ae469ec1e711cd2f4648183b11a8a24640b688e71a7a2f426a2c903076205b46ac4d3f90ce49b4b27441382be432a1d8c903076235142094c4b80de3ca2209c64b07b21a2434687852dfe104c625864b0d1a0f6434487852dfe037c6a689328827192c34683d90d121e14b7f85a31a3a5bb491a84131232037c4774413882634fc6acc1e111cd34fe0eb89411a7e24da6aac8e703aa24f26a2c5af0cae0f642db8d450c965bb480d819b1aaa24640eb893c9aab01046a6c9372c1e25026a2c3d90cae16dc325946d2036283c020819b12653506a3689049a7f10d4b674d3d8c0e34ee0af975c8763240c1b683b113fe27f42fd8a032b4e22dc0518a3b13ea51b40f388d88a97079448c44e58a9628ea1d8c36d09ca0ec2691c1df03ce2302410c0e112dd13962bc86412bc10ec61d88a0d28da13922abc5a720f913965068a2f1206238c2ab84e51a462082272c8e3145e008400d8d3b134203e421884e5075e26dc0b181db24aa24e269dca15145e28cc21a8d3b136e0ebc272d60109c934ee23493888aaf078448944e59a3a260a1d8c36d0982240c25285190ae60ec447185b10aae139426f8d3b021a453269dc8e306da14145178d3b277d13961b68a2f0a3216c42b9855711c6129400980210036139404d8007134203e40668ea889cb15cc28284c109ca5afc69e893889cb17fc41f883109ca12b45114d3d82be15cc9944d23a5a6348a2abd2b714450ec62b98505145e130402089390762495406385571a77210445a8d23ab4e28ca1d8ca2f0bfe19440a8816b136e1d6c1d88a22942b076c49c49ad83be24f204cc09909f1240e48189ad11ae27bc1b68a1513d615f44f98d191a7a21949699281085a4e2268ccd1911ad28564f18903935a235c4f7892f03ba240c4f549ad93de26b44f589e31a4526b64f7836d1a76348c1ec8a15135934ee2ba8d3a942b18fc4ef819b142926b64f789f30eb21dfc2fd88ad088e112c4d64d258aea34924d6c9ad2ec6265269ed3eb13cd19ae2d7866a9a7751b44ef4d25a7d621a442f92309a4701044974d1f8f1649b49a349038cba01ec4ef81d50b465bb44814d1d8c9a129425494229a37129425386050b5236aa68cc1e31205345e2f8924299cf1294254864d2bb1285632d85b71429329e915979724a91faeae887ea9437329c828903f05523d1a4fbc15f13ed28660d692a293ef008400d89f6942b193480d49e387b2272e344868d0f0a192cb7f497b83ce0dea49ac1e711d9241e0b580210036580c07c925491bf0784471468590661a121eec155284e4cea1b6ca1b07ba241c1b689e3142a237c453885f126a286246fc36d13c6237c673841f082a25ecb7d89ca99cf285450bc6450fc526ce2568f1492af17dc20e94de91bf0f74483836d11be278a49ac3c30eb258b246fc1e5142d0f761b689e307ba24d450c804103b6237a1eec957142e181c32b815f2c86339c4d995bd24aa5d741c583dc99cf255c50b86570c0e057c1b890ca92af286450a85f106da278c06f8935271210b450d96b7090a5b3a425c65b034e48ea1b6ca1912ae285c67383a5142a212c0a1836d1435212ea7d884a9a2b19042fd968099cf212c212965f1432285442584251436243c216849492af212c50c84250c9653cc50d81430eb2) (q (ReplayFast.packedGroup 6 0x4c012889c81ff0f7c07f836d092e069c3c8802913f20f545118a0d12b627f432386cf09c50f5607f83df034e1e4401489f929da0f1c1d284970c5e0f54434885f0ee21d6c3ac89bc834f125c04c83df084a069c07f836d09ca238c1bd876f117913960ee85b6892f202c04c43dfa5e2026219bc1a7037a03fc1b6868d004219ec00d8337092e27ac3a5804100f603dc46b89df0196168cb768fe907be15ec4ee4497834e037c07f433781fe069c02081df22fd02660d380ff01320cdc24b879d13a217ec32081dd03b2234447f8eb928da13944e14497834e03fc0208099137e069c0ed88d0866f026424b8337034e27444df8ca91239125e04c8337137e077c0d34337834e026424b89d1066e026424b89d1034e152c4e18eb903b223fa2a5c0ff0132125c4e885fb28da1904272c9c72486273224bd3c9034e026465488d103aa23fa19bc1dd11a1069e24b8099066e069c4e589d0834f139419b849701fe069c489854b260e26dc3ad83b51446492424b854b084a116c34694f30c4e224a2a5c1a7066e03fc27289130c0627ac2a589b72cfa55ec519454b974e125a0d3c4e5092e069c00980250c96495a272c4970cb6057c272854b0c0e212a2a5c49709ca4bf40af83370cb603fc4f58a33174e48e44db90cb085a0ebc2f796b689cb125c19b809913a2192c341815f0cb6181cb21868d0ece19940cd815f0cb6181cb218021003607340e58469071603e409593fe866f125c32d80990a961cfc97e84e5138618240cd83368e030e949a244e581321cfc97e870109a2196c07f836d119a066c9838791066e273431e84e4919b27dc39f47018e7e1c044fb48718eb60554429476f8afa15d446d473f8ede03fc1b6842510e2242c39f89050aea22f6b2f92be8e7f51b439f88bd028615f495f4871a60e03fc1b68871136a1d6c1da8641122a15f42ba837b28da2822438c76f01fe1094983836d0c7a17ec0f1965f0b821b5c4488867246228ec466946d13611dbe07f809906da23fc32089cd03364c1c4d5875b076a2454a41857502864dc44e3454b892e02643b789bf11e2026424b876f137e03fc1b6815f2712495421680c70a96270c30689d88a97125c07f86090a9634ea425cba721951dbe32e879f0ede212c346867b0e96190447d81e703ca2e9c4388903131d21c623390f52f2a22f2425c76f0d1a19ec3a5865d0f3e23ec4ca846721ea4e2468c476f8ede27cc51580ff10962884a368934909718f4425877901fe17ec1b68d3f14751dbe32688ef06da03fc2fd876f1476219496988710bba4ddc9cd476f8d1a19ec3a5865d0f3e19344ef88fb1332119c87a93890edd23ee1b686890d060b8438a8721243921c6326887111df27cc509836d01fe17ec51d886910be59f45d389bc90e3193431d862701fe17ec1b6875910e2277c2ba8a3b0ef6219443388ad260a49b42168995276e4992438c0ff0eb218ec31385fb06da21c4504877b0aea28ecba988ad10ce2674216926d0d7a1e8c4bf487181fe2e9c32d90cb02be079447d8905075e345224bc36d092e24e407f80250026006c01088ef124e17ec43889372cda4faa477c497127203fc1b688ef125e25043ac887107762782477c09912565d0c07f849706da24e447786410bf621c432f886910be25043ac93f4892f03fc24b892f126e19144a089498eb20eecb16893d912249b496d4497813224ac07f84250c9624dca7985f5028625044878759085a51c41d28496923b075c47f49078c8a240e20e92c291e3079447f48ed91ee3ae44cb486b8aea18fc2e285cd0cbe21ac92c48c188b24c223e7c63f0a0a170c3e7879310ca171432f482f933212b44cb475180de5d521d8c4a509521694324853c81ff03fca3683b081ff0ec404c89d50ea203fc4178a2f2f2a24f446089ff13f2077c4f783cb0f2123064178a0f145e17e431f9243144d20be417875081ff1d4407f8a2f105f310c1d8466b8f3a19aa07fc36d013227541d88751134a20bc50780210036230449e80ff134a1a34341867b0036077c4f7879100520f1c3a5895f046626e410b8fca91834bf44f78a37174e5e744dc482f818e033c533893c8ea30db404c89d507621d44517891903b2079449e89ef260e1a3433d874b144e26e448c94f127ce051c1d590128ea3246450785050342192cb7d816d130e27fca458a270e0613042b98601095a56149d6882f16810ec604c89d507624bc43a843b18762246447381e113dd1d461d8891911ce078c51743b191ce0ec449e875103ba28ba3a8c8e7076224f40ed851f13dd0ec604c89d50042006c533979501f1026604c83b106da230451788ed127a1d4448c88f1260e26e43be946d2132283c4d284430fa628da476c099118228bc1b681970efa289c2d985f1282a283ca3688ec91e3078c47348ed83ba239a460c3b10a3e026448c83b101321e744f1930f1aa914ee3ac853a8e03057c623453b8bf61dfcb4344e580361a0c11b80130cf60f2c0c486e3257621844a9896112925a749e9441390ce28ea19bd2e7082502661d883d901320cdc272853b25da004c0128701113b053c0d847018d1a19ec3a580130d120084214829f0e224a3ca8b89768a77139419b80990a7616de03d8a0c89cb17ec32e833701320db40ec91a909ca350229dd46d23510cde04c83b1066e14ec2db83c70f22) (ReplayFast.packedGroup 6 0x99c9434c67807e082a62fc34d06961a1c00e829e98b3049c0868f2c98af3e9415e8f46989f426c15e82bb1f852ec60378bb08d931b24ac1440b9952053a202c4052542102a626c6350c525bd2625c0432dbe19e495d4c47875a45ba19bc78f02d6074419b978d256926f6b7c95608887110c6268c4f088e315a221c9bd0896110c63349bd98b2114463a43e187c226f46264bd1810e062a5d4cba904aa096c82b4ba9a25e09448364b7f819a4e924e2d40d13892d062ab8abda5121f123cdc5670ad21c4c06388450f35104e36b8412955f057c0c64a7b842a4e1a51bc95320b243ac1578f7c946719143bd83c3142b1d649a6962c8e3b0d5c850455f8e3a28542af81e303aa301a2afc71d03c22852272c2c909c910de21b855f1466110c2278bee946735745f14a23a266449c1ab905c942b1c7450a81e503ae29a250acacd03b2297a185c30b00ae158409589fd815e03e23e4c0750f9255b24fcc69b04b2487a17ac0a7047e0abc17a49f784ce0c424f9c6af05a614e23f7c2ab021a0b9c2a587ef0669278ea5994d10be217dc5d049d9a0e60d6483449d5a6724c646cd49d1a3ee46ac24991c48c2b058c30a49cb80a61ae41768fe4938f16ec9af47ed8fda47e2341c0150d05270e183971e937f0c0cb8f49bd98ae114c5d449b185de26c24dcc4ef278126de08382f3066926d6123899886e70bac1b946718ce254fa4d8c6bb043526be94680be935755d43f947e785d2559a375c2e90dd60a243f987bd0fcd26a69558802934b200c1778245244526861378210933b09a4ad549998d725a924cbc69b04821ae43694995800a02ea401c2ef1005263e0c1978092ef013408680768baf1a94afe45878baa175a203c49f080e161a069c54f2ac61fa43e180d292c3136c2928a790dc22b4a15ac2a71f3d0ace15989611eba0ad47b9496185960adc87242b39efa43ac159913e92bf5ab4ae582a921f9256eb56913092a7254c15d82c3055241124a9c9471e9e0a947b4494785560af479e4943924a37a2061c87910f64aac3dc938f0002030a4a0d0df242e093479449378036008407a49358be64c7a497c64d276124ae4958fb123f6149c8ff45638cb2177c2b18638925724ac90585251f8524ae291852b1f6d24965108e2a91ef02bc07a42f7955e23dc17b9018923b17fcb5b48f7955e0bdc1b08ff691db1aec10f48c989a22f0217ac6eb05ea55b4949828888f71d8c23d482f87220c3494d476d928e1db482682a920751db615d82af21c5164604c85910eda26842cd88c911ee24723b6c591134223b43b68995105e079c46448ed935216444d08099094e12a42b3871311d9233632088cc8edb26a404c84a70952159c389859113421db4476c641134a23362fd94bd27951db63b6882f8b22268404c84a9094e15a40718925094a076447692ef0afe26623b6c92b0b23026425384a90b2e159c38989a90cf626944ce87590ef64f2c2fa8645116222cc36b926d10be16f43c3876d0dfa1b344668591105d24ae4d088c911ef078c0ee88f7124a249e10a9388923b079c4ca45eb8bd64b222afc4370abd244eadd8ade8f2719143c9490b805655f222fc2cd02e90496092845e850b191c1424439874e10e2482c3ad2e31240e15d96d691ff18fc68b45e18b7617820f9c2b703e5152e155854a91f70e04bb448f1807e5a22477c26b2b3d234601f8abc90530b444144517816a145a37cc0b50df123369a58098917b0c9c19085aa913b0c0c95a867f2a9d224eaaa929c909717d44a1481b8eb257fa3c9c5f510351dd62ff87748f03180c9fa45e18bc617820f9c6e903e51dbe3228c3e8ecf0eec63545538882154a39fc793262e5d7a341c67f046d18be3c0936e8c1b193425e4311862255422a5c2e70152562a272c4e5291e29ea272c0350a4e042405f44e3a0de0b0c7a142498492138c775825d04b63b32271c2491d9242a412f90bc849309242718245048e3bca271c2491db6093489742498486092c1248ee2847b138c11e96830486092c82b44e389c65e1412782572155138e818902d04ba40ca11ec23b048208f224bc1fb0f1e0d4cad48299003603b40b443df8cb618e42f181cc87ab1bbc720435383f6003401080af02d105d6106820b0cee003414f408f885249cc32d83d50f1e0f7cb8f80af01e603b4070970d053e56a433b86870dde023c1a98351033648ac9c485e300521d4c31c8d110c9a011c01f827d09ca1b842d8854b0c1a138c759817502f2125a306d18720460d648d944e58f1e02bcb8f80ed2b520a7c343835101e600a433b87531a2200fcb8692730336196c91585e30c7219349c49307018e1b84272854b02ea0f041d58d8882eb05d4809454b9dee3ad41ac8eec89cb2dfc5ab8b8b17222e3c5b28b93088e1832271d69f149e16045c244979e72149c295901e86a7196c0cd922b0c96178c31c42858aee54da047c42907be02bc14f86ef0cfe19dc1ea878f2e3e03b4ad49543011e124c3438677260e0d4c142820d1a21023e24d8735011e4c1ca78408f82be1b8c304808f0319117e09181171ef10f7e82783d588520854230845f091a123c14d971f0532543c33b8687001a00741a99015251e0f5481a82ef213d0f56816905b05fa3f221b6c30b2ab50cde0b59084834f0ccc94f821a81ff116c07180aa81330cdc07f8099084a))) (q (ReplayFast.packedGroup 6 0xb441ea504780c256b2481c69b120514c6323853081fb194c07e50458efa4c920e3c659038d40f622394949e1f08e47874fe582de5bc2438c60310e12e567f28b949c0f1aac703503b8bee537a81cc1472b8940ce06f8a388bcf1d942f3876327a13abe420901e8a23041c75742958e2e0a542884d399a72407e282901e9fef19ec3468ff68bd3129c25485e8a0631cbc09a502d8132166c764501f8ae64f0a80dd2ff2e25406697f93c2a02b0d649aa50138e2a5e8ca9c482d8be615cc4164abd8aae167455e501187722c4237dc6490df540165e68c271ede307a801c0992945162e38f858a9fff10d42208bfa9ffb0fbc17487969ff31824a274ff78e3212a4a1f80989fe70cbc1938c52996f3fcc193832d196d3fce54b831f15493fa636a947500f13f9621f84351a4d299e0718a669f930224a234fb19b1612b46c1419182c201f40c84fa597e212b45f9458b8b164e527d1c4692a453df66da93531b7d3da63e180d09c4b524c2e04e23895a3052710c8ff1b65380633a86df2e5131567008327065e3152700caa3064629fa6f1cde3064e0cb465a4de395460c7c54a4d5d854e450a671d23706da35725adc3a716b531ee6718b6481df2cc407780268df7168c63d45598e2a15dc2ac93ca8a23144437d4db98e063da26c2c609012658f265dc59b2d7130e67c08f31022a3eda60dc581000d2e3601f82d495af1d7c65d4a2b826a1cc416f479b832e1dfc226879a94131d3c8f14a07945628a4013488b8aae4a9c3e2461386c633822f4c56f013110be014849486570cac6f18e250bd20cac6f18613183638942178e211b0a1d7c32081e5171a079c445837a86572b5c60d832b1b7210bc71093071b0a2414711488ba71210b40af8e25065636e43bf842f1c4228245038c392cea59cc44588ac95af0cac6dc8e25089a10bc7108e23153f2b5c9404555889a065c3bf8fa2865710bc71085550656306c5d392fd153d351e0ee837a8657351c212832b08ae0f1c24a432b885e388471185fb0655351e2178e011c4115566f1897b0c26306c71293690aaa351a700c1d9171910be7be8c1b1c4a10bc6f192e1260e18745c68d852f4a36e2217ce231c4a17a46c293dd1166217c9c08e010bfe599a1f6c42f07d93df63098de31efa147c5c64fa3883252527bec6131bc607549e4837a9873282450385f90bfa3804b3a8b8c9117222c70045e9987217a46a34c3998720dec0ed9603183530e6bb18c389c3b07841bd45e98bd230e660d861381be388a2f4c5e9171a1dec2aa837b03ce3884b76896f018e388c9c085970eb2380470e87150e7d17a60f081d706f6306c2aac5550e261c542f48e1c8aab15543098e208aab28245038555171a181c61c96ec8aab166470e816d1c0213047d188b510821dec30085550ae23df27d1c77b27ba1e5c6c28f8d885a56f27bed6ed1f1a2e341e18e228c271dec5048a070c8207945c6815f1efa59d4b3987971c0238742add6d9116d15562aa855b0c26031c9f4925502d636127c6d3ed1c453df62168435247236e27b7c28526b21e8a1cbc30d25690e561ca83970ea90cde5d383369edb0e3c1c687549ed31decaf692c69ecb115406793a49a27145c31c45df8c0e2aba2b1c0630bbe18e42b18d129ec708f4124803f257904ce72381bb02653d863b383b9076e2c9a437c1e5123517a6071859b0ad621bc31a85e89ebb18a42064f57a2da42841288f289e9f5a4c7a782b905763e827a7d03922813d0e7a18f41057a4f327a1c3572a291c7638e91929e833d0482582c320c93cfe33c97749e7b0f2ca01471d8e3a46fa779cf6f21c10ad63b682b514453bb6ac4958102590ad61ab8d3a83e33bb47e082ab1d2a3d5c7bb8f7b056a07c2776c2a9056e45924ccc24705da0ce44cc4eeb809e1ae4a574e478952391a153c2a7220e0afc7b642a785520a9c7d14ecd8e320c5a66dccdb20e6417c12d8ec499b7336c77c824f1dd1336e12a8cda9d93129c254856701313ae675c8ec91ee20b047c84ec985960afc8984eb9a2563e34161919c9d67129c25480990b363aa62b38ea7aa861c7c37c85689cdb02bc09849358c8624d235fc7390d7e1cf2735d33d19fe33d42bf8cea9c8f129c72380989ccb399483c82b9057e3d52732cfa320fe0aec8a147198e3e026438c4e439c865b1c5ed844b186539866a88e391c7637247108e2d275e384215ace951eae09347bd42b38566398473282a9056939967309103057e3da2730c2c105860aac7b14e5f8d521abca744e518d1e1d8c01383470e913936105803f0259391e2cd85689c875b1c5fc4dab82c6227c1108953a10a0e8409d935c8563254c1584d5d8166072a6acccd3089a2f226aac2a9200d353687f8fff06b243da6a2d0ed1ed6350616191189a7f0aac7e0421385360a6433b821295e719cc4ad495f9a2e57d4947495b92be256a51bc2a505763db2157d05f21de0abc7c042b1946e0ac41648af285633cfc1588f5c9a773d4c15490469a4b349469d8e4693b340544ec8ff89a7734ec15e8e6506ae39b269dce6106ae397a692d5a31a4a39441618e4c9a4b0d5c1648e648d831b04371435f9a4a34ec802835f224134ee1b283572005349682695311fe5315e62b8f749a373d5482f82a92091138e271904c9a330b0c8374d178cee19e49c5829e9a2b0a0c2258ffc98d7) (q (ReplayFast.packedGroup 6 0x4fd61dd87591ade191c451945d16d135be451832a927b1d642078d6f174e59a49fa860328c6191c49e8780a8c7519c55553f59492518c5204d6f881e35bc30183c327ea10d4b5b53f58eb22ae43c08647291935be521903d1491357e3ac93d122f210b49fa46a7884e35bc38780b10a7e06cc022928909761a9c6af5477a1764f32a3acb13289f078453653e9a7021e7432e944f27d25bb430385710b4616bc2cb894300f6305c5368c290a0a08942988bb9179e109c5fe83ed17da51c60b1961ca7d3513c06f93e9289629b29f4d44f01be4fa2a27c40f289e5bb42d185af28ab165ca2a80df0776103ca38842711462fdc81e832aa8e31dec451832b18463dbc5e454638c8e4b0aa2ac3bb11460deaa27d44b0ee13876323832a8ee3037c3bd87592702103c1dd91790ee2224493693cd1c3a2c32a25c5af0269510e2fa8e258c8a3892a1fc11502423a4a795c11b1e5550f6322842b20722e9cb24542780de3bda9dbc759276e4e6aa11d6cf06f550565be96cf16ed5036605807b1bd148ee91d8b04a7fb07845d2446588ca59a29d2d3a514a14fd69cd88b310be4c9a9f4c1e116254f46325922b0bba19929e6c6450f154efe0ea8b7aa693192c9a48664a76f22cc9d7c85f0f014eb670d85811c554e5e9cb93a583c2076c588539794a2075c535539583ae28cc536538b9466304269bd5af1a6d4e166018c0b0e2a2f529bbd37700da01c45c3537795b601cc5285239a47228e29b7d397164d4d968228c8c9dff37646ef8ddd114719142fa88a290f7029c43d4efd9dfe3bf29acc67526b14d7e915855ea6bb079463b53598cfe1c427e6cfcd0afe15d46eb53558aee160c6f64c6d9a5e31b469a51d18e4e04c28e3c03f026904f609e834a9dfb474477e84df238d3d3e01f92ba8d571aac7a753518c9a53ca9a6c01528854d2e007834a9f374d2c9a6913b1f363bf29a6c11b02423b729a5cf731f363a627e6cddb0ae637b22a2c54508ae546a27ac26709ea00fc78e498d8d8e5b74a1e49658e7a0c2c39a433985de0ce4401410b931a25940858fcc866304341985311809e4c429a3c20d041619dca3b53458c524ff2642d4e7190948de3269364a39330eca734c85ac8e48da58fca79190a01bc58f4eff9dfe47242708efa9dff136426d8efea67b0e0423653398ece251c1de8b7aa3031ae434d86d12302552a99ac4012e154ca635c86d0a64b0054006809ea6470a8c14d531fa4965d026d0cda118054c5e9ce9254a62b31fc0ee8bae9f37049c08c8f9a99330db437a94331931031601f95aa818344e42958f728007030400180c4a57302bc02fc0f700be4ae2988c02b00ed4c2608c8f9ea60b06740a752f999524e0c050405f80be03da09cd28502712596091896491df0c0447752f78252474a978c2ef2ab94ba6326819292ef137c4bb40398072523caa54039806a00e296ec66f2a7d1bae05386eaa5af041caa0450b8dd20b8ca25850aa593060c7af529984c60c424fcd2991e0921ee017957913f11f6e12982e30d361ae44cb887910f64aac3ed821d0002487a4bbc0310d3225dca3a9564a58f0b8c35c86d3103e142a959c2a32495337635786ef059e1c42659c0370242149466e80c4893f00dc659849ea547010c0d840bd8236149405e52a1854619ca94fc4ad06f54a763129700a533048c8a15011877640421cdc39b2c9d4a4e26885b096b70ee45ad45d38be6174a933c6d7126935266a4807b1aad3f860888fe0a4cb4aac94c52598b5a04c292bc6772dcd494e34c9564a3b7476cad3524d87760edc64f51db9172209497c44fd89fa476a573cae7239d1bde37b972aa49303840984d31af4a2ac258eca4516e201c458e4bb197622c1c0388afa976301b45d840c9a49234c406480cf1591492652f8c03019a2f52922ce2900f638fa921ce290aaa361a50fca1f097d490603d8ae09c47307c7118c2c9f4b3e945fb523b96e601ec5bd523994a201ec524523580f62b92911cba11c7e373cbd28d96a4171bbca19924d054146a68d4807b28f546a657081d5171d2b9e57391e0a30f01ec6fc517f83ae076c8bed03314a145ce5b981d5158d45c621a8a5ca2df191c7e7512b889a2d8288cd1191bd210cc6df5121928644645f9843518014466220844d1b3d1f2ea1987caa20f2e44584967f16c9440e37b8784a1ff1d643bd8d1ea1fb010458250f7aad63002286c5570b3a1c3c37d93a925120b6428680e12e5528563bd8da3142a369a878c1350e620b1a875c77b2075439612290349a330aec68c50e398ce082c021818a9d973b2c8fc50e19f26381c7c850c988a247e285dd357264142e63818532a16b42d453b8073158942d6037806d18ed42c60b783c1245142ae45992f310e90d0621183409f93002c1038fc8a153116c24a50858ef61df46e948978896404a112c897044941fe38a8577019a588283ec7152bf541e6230836901e65382837c2c922cd41b606f8bfc9c03082470044f3812613ca834c59b27e5419e04c906581c6391a5e0cbc105bd418eb7491b0a0c30034287505b8e5604ba82cc2212cb541362fa8e248a1f143c9d8504b8efa538c61f504580de01c4594503d886a589a3e7c5750f9d11162229044843f08fc10f4f618efe40f24a3c4771ec117ae161894689cb029427245e38bc617aa7fbc4a71fed27e601789f887ab) (ReplayFast.packedGroup 6 0x1ca46d38128cd2bce2078af328ef4e24a17842d08cd2bce9c08ba70c96001cb34946727a210b48bc96b68edb2bcc3b654678336519c00d9764a8cf066cbb2934d0016006402b93169abf2cfc66c8d5f1a114f46827812b27a1518e01e949aa8c30f046f3544f9bd243ac195543d875635b26bbcb7d075635da1eec65307b9509e81d8d06a81b2c4c03d8b92a7fb4c0491453e98782302287ed0fd16f53a4e32290389957369c6af8df4912f1dfc44b4aef9d2632ac5774e938246044408e8e92a78711342258bd4a6af50346fe4ee19bce3b84600511d815e0c0c88e5171a2e22b4274dd357023a048c74d53af975e55cc63453579eea045c76f529f83aa2df2941cb0508a62d4a74bcd6f023a048c74b51718ef645c28b9cde70082300281bd037159d31be3bf8c6e9caf45cc60045538aa6395c6bb51a1a00a2b428b8c37b20762912802d00514bd45366fb8b7d2dde40ea895cc05089a368a2a9c5532ade2f8a87fcb6d01be2c0a85dc44122e1344e0b591a101de072a1ffc3ff1a2542c6546979914ad41660eb944e9e3705ac23647859e3622c22b1c0630ac6133c33f86810f093e360f08b029e3749b48b74eff8c8a378a5afc0c727851d561c78754923b213c99045df923a302a1f6c7251d91001e1f6879d081e001c6fe877b1dfe30249c08ddd16be2dec2ef81432ea237d2082cde71bba37d478d810510593bfe1f6879d000e37f42078b5f16f65bb49c085a30b5e165c6ee8de7159e37bc32393e52bd620f25afc3ed0f3a001c6fe893d9bea1dec207903a800f192c1f6879d0cba001c5af8b7d2dda4e042d185971bbe50346f48df1033625bc063893d1bed2d7e32e840f16be50346f49381192b377c6fb93210dae3bc444888a724624f346bb8ba72ddd2d7e32585a3123a302c9c093491bee066c353943c923b07540208ad0800f0fb43ce840f000e5bb49c086070b462d7c9c493ff085a0e9448e8efe96bf4e0432e840f16be01ec3238bff180a42ec3f14b5f8656510c64a88a2800f512c0034b5180822ffc6028c010ef651da003c3ed0f3a103c0038b511e223e342138a15a76e10b4ade8b5f076a518450a8d9f0c86368a7c6c79d07da001c5a88f112702103c2d58f8d081e10ac3a78ba707a22d7c1da94271dfd3e363ac8ac70e0645bc9d788a69e37190c78d4f11a7021d642078a4516e22dcc2ff86471e2216ac2138b61187e517445083ad25a62d4c7c6939a9e231c0c8b788a111524b4c41c939b050a10b45ba859727a12d4620785a327a210b4a0a85a327a210b49db40078eb20fb43ce865d000e109c788923b0c063b846008bef0c8e2d42788c3ed0f3a103c7888b0520271dec81d8c04800f0fb43ce840f0b56001c8098c010e0645bc454884f27022ffc9908c04a0271974770c07b22e5001e1f6879d0eb2103c2d180071e222c1452f8bd50c0622f49c08bff180a01bc32294431dc243fc0bb84d90f253c4600383ed0f3a103c2c581d5153a1154a11458b968a1154a0a40078b460fb43ce8f11160a297c9c0942d17fe1764037858b000e15ec6014f1187da1e74788942ca00b113455b4f118bde103c4ab84531e2207541bd83c111453dc689594149e232ddc5a988a30c8a0e943b3905921fd2d7e85888a31ae1255e9db941487db0fb4325895716be5bb49c085a30b5e165c70d8e2b15f238dc0ed8c35033625bc063893d1c792d7e1f6895727fa512c57c495787da103c3bd938112ae5bb42d185af0b2e02645af938912de177c2168143029a052ca458de3144a0cac7098e2f2816404c6a94de38ef6570a5cccb9915b5371e9c4842d081e10ac1028de3091657ac4114b5f8c0e103c5af84271b8e3c44a4581db183e30b47b7c7e326ae24d2788c1db1829371e3bd8a6b15b62b042aa8ab302c606340a18b99aea20dea5afd6ed0ae21e8e3bd852d8a5a076c802452d95b62bac5718a950a0a191c3d18703115220e494f852c92af512c4ab4b4d970e2e5c5a690131721255e5af83ed0f3a2e640f0877b12ae0dea5ccd3810ef6103c5288b871732168c2cb8b91172e191c7b78b3d084e2db421a9013169a580c9618b5c97334e045c3819b0c962e745cc88fd172216042568f11024645325ccc64b26924e045ce819b0d4e241c2158ba716b92d7e1f6944b272d24f6b8d901e87371dec3ac839b264d0fb63ce840f27024fa41f696ed0c0e4e244b7942f0bbe4ffc2b885af0b2e10b406381432efe0e943a78467128622ac2138205196e31248a9852b1efd22ae32388ab127a1eae6e68e311c2a30fc3d5901e927b17d44a6931d28e61df442385cd2036371a455c37b0bea22aa233d6cf2c4e0caa1f6c93d27d24e043ce83bb08ce15c42d185af0b2e1cc44a183ed084e2e9c1e88b4f0e9e46e4381976c969f2cfc5cc8a530a63141429843ed92860eec20783ed0c060784455c64715ba2b0c5768c3f28ba130428288a1293a4bfc0b5928287db191c1dd8b6f17122e641f68c3f098214145af88a11156580cade92ff104a5d3c5a744678776066c9c0864b26924f443a78f71084e2e9c23383d1226604d465b4f71881e10ac353894316b2078409a837b1db72b0c6afc77d20752d665b78b89173e42ec3b7493da8964fa49c0840f1abe168c49e9463174e59a40f08b589adf3b6c08b8f7096b335bc32388a325862d62a31c1e122f2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x367a142cc0114be2ffcaf38c0483e702b43ce84270b56001c21c96ed061e26e4303864b0cae197420793810e9e165c39881f3206e4d5c3bd87710f16228445488a725a620e4427885f07b24c34142807b07e6058c6b642859bce0a146f743f380f61d646ea832b2c5a1c04bc143d98a1a30020f9c1a107b225bc9c4815f2c2a015c1fa83f301f2351405886391c923a240f98e8288730c3c1d880ad0f3a001c32e846724750c3e1d880ad0f3a001c207830f2a762dec87e83ffa7a210b4a0a430f876202b43ce8007081e168cb768b7b16fa0c3c1ff89571ee2162c5bb842d0a5a4a0a1ffc30f16090ec61d8843902da02b43ce865d081e0ffc8b993570a1e01ec49e43ff887216bc9c885d5076205bc056864b0f3a001c32b840f03364f442cc842d036600f41ff914d12ae32aa1ffc19b084e2e9c1ff876d0b55143e9ab8b5118110ec621c80ad0f3a103c1d880410a6237f21d8c4390b4a05b432580070762081401e850f035a1e7497d85d502de02b432b840f0bbe4d2407086a725d216ac2158ba70edb4ff41e8876c8ee3191470e45dfa026302a2cec6030c8a1e8a21cc00702de119c056879d081e45c421c81d5202514c68758df48a5b1dec20788a3279a0e943b388a10442227c96983f726864f2a286cc05126a2ffa21cc5df1bf90c4e0b78ee0861f192c2ce9466840b4dc41878635001624ba056c0ad0f3a001c035840f0626181cb769381285a15c42d785971372250c102874f0c8e10e46e68e3d1c2a38c461f80df0a0a228461792ff16be25ba21cc50d15f2386c71b84ad087220b2286c0df0a1a2ff4b048c168a1b5bb42b8864b12de031c1dd88ab02864e8221cc11122a50816056879d06265bb42d785970c0e50b44a184270ae208146878af90a6238da102c0ad0f3a0c4cb7685af0b2e181ca168943084e15c406f8205179e30a42988a6c840b001c05683132dda16bc303942d084e1d3c1ec89b9081e08149c48cb7085a0fcc1dd8f7f22a631240f990ec862702b4325879d000e01ac2078313087205b42d793910bde10ac09880c7103a250c3b8852d0a191dc6323816d0c96066c2cc81b302861eac3b890852ea2386a3b8c64707761dc45ac4439800e10e4233c64b29190c4e056864b0f3a001c035831308ce16bc33285ef0a5a30bc0208e3c8a5b19142968c3520222c4c3d1c1470ee307bc42490388a5b01040eb8ba48a1b2e7c6178fe51c79119e1898439815a45fca3a4313884e0684056864b0f3a001c9c08ba728ce0f44b3493d1085a1e8c0d98d0f1a1205969da8cc8815b0594056816d08ce192c3ce8007081e16bcb76852d08821dc42158131103a4f04189846f24520f447c791a30a1a4692189c467015a16bcb76840f02ca1e7429684410872001c0b6864b0ee210ac098881d00ae1d3c9c8831310ee15b62b684708873075c48c4313a91604c402b80c7081e14b4220806b0132393c0cb843911423f3c37e887708e20c1c18982d9195e1cda43bc5dd0bb62564478803d29363d7c43b96cc91e306cca43894707ae46aa40ec70f268a1a9a3d1c427034206cc01e876d07e644b47c782c30576469c4f9906a8ee3103c056846702ca16bcb76877b0a5a4e442f7864b081e06840d9814303ae1d564a68b9c8a5b1dc4588450d8a4a075c5c844398ef6194c3e692d3273217442e581c510b6309c2828c1e861f4dc431a937f002224ba0b2c0ad000e0594b76812b12dd059600380ad27a210b42cc925b033605b4233864b0f3a01ac2078439084e06cc2d78143007a526c0a78f5f27224d2428681650bb617bc06380e1194e393c3bf8b4d29160c3c7e786fd08ca0b6428b86f70b0d119613688f1073d0c3e45088a925a60c3c9cc85d1077205f221cc0ad000e4f440cd84670c961e74207842b174e11941f983d1036600f43b68b3d21d6341a1fdc28f1e6d0fbe1649050815b352c579860708ce1e7420793810a5a3ffc3aa8143015a11c4a818c5507de0fec5358ab308722b021fdc32703b62f721f7c1630792063a056c40f08ce352c57993812dda168c2cb80070a5a15c43d187550286195c3ce864b0e561cc4056874f1372181c57883fb07de11ba3aacfff0ef62e6477f81db18590fbe0b18fff0ef6103c0c783c907120c6414081b3032a12fc3aa8ac106f60fbc40e92008eab1d3c0ed8e23065e454a1fdc0990c0e192c3ce80070cae0c7418d805b059a0a3c95681b3273e18c40ce808d07f60d2c1e78d1087f7058c3aa818e815b3ffca45840f00ae02b407d9545003a0a3c058888103660b640c1817f04ca0c5c23785e10c720feca1a87571da914b62338d4b15e64e04b7685a30b2e1dec2b884270a59352e0038af312de031c9c4842d03365bb4233864b00d6103c9c085a30b2e363c7278d4b2c06353c9ee8907116a384c7178eaf0655352e0638d4b0366050c77f8e131c5e225c1954d8f95e6119cb7685a32916165c9c0896f018e1e74003806b084e2e9c6e383a71a9f364c6c48d81105a363a6a5cd4b1aa6350c4168d4e9c9f372c6d98dbd105a3712579d49308ce4e5a3b8d0eb1859119e3b896ed0b5e1dc4b76860708ce103ca1694548ee31dc4003840f077616bc9c885ef19c2224493688a327da1f8c3c487130c8e1bf4727832a8ee31dc4233c40f28ee001ca4993d1085a2bcc3ce840f0856143423354938c96) (ReplayFast.packedGroup 6 0xbec01483a52dee529c0c08183030e052c9f88135025a0a4c2b890cb255a2c6c03185ed0eae0fcc4f08d931b1223fc6c043f387e6278425f43f3ae5a0fcc54c8c2d183e23fc60a4a998ef61904229898d115a17c46a943f39c3630d471e8e2b07e638da50ace1b1c7a4d4c71543e1957a00a41d29745142a0f845a68a9918c92d368fc88b310be507c5db81dd14fd28561d28a1515322bce5f581dd15652a6632085fb0eb2338448a888f25a64e6c54c858303ba2f9254cca9908aa296a50ac3a515e62d3450a8b4f8e9e11441929149092245b25a6caa3131a29aa579c75f0c8217ec5788af319c22454447858325a64c345eb4af388a25ada578c75f0c820decb3287931396245422984510a462f5a55ec029074a2af454081dd17712af6ba29703146e2a240ee8c3495131d6c4f0858303ba308251bca6d15f22a941bd8d9b2632267a50ac1dd17b927f63a78217064a42b24e5c7590ef6592cb1649c182b2114ca2b930c937317ec486498d82b242ac98649778bf65b2a4b0d23514d9113e3ad9667089e4c4a4acd7571db9255e5848919160d24f64828bec925f112c52c491d876658b2406c715297d0a565a38295101924662bf952c91fb359c6948db31ba6544c6e248f19582243c56148ed94ea29cc4828a7e91a73d14096480d84121a4a202c80d080922ae9458bc09103220457c48a599a2333c2c48ccc91032b0499d8ab28b3b0f042ce4877a176401242cc2412301212611c9338817b136c05e47db854a1f6a375c2a90dd520e6b3493fc8f07097c4bb42958f060a52279c60909e520b60038abc8bcb0c144c640c584ca03122f1c5e50bc5207600381b08d231a447fb411b823625823f1c24d1dd515661e48daa819b03342ac47ab8d1a39423d1c2391ec51db6a6b8d3a8e17091c4e5423f847e23b2380c0f30132502a353d4d92daa0b1a30dc57f1589178638797148bbf1c7c83c45d3a82e27022d2c61b2eb5143e2d6850f2c3516660eb8c1c8b17166cb4c446783be119a2b1c1e715b9154e2be8de08a67160c29d43ef85860fba298c2a3055e5044296cc4f213641bc7c042af855e28dc68d4511886a4f0a287c5ad1959143692a8f1b209d119e0f28b028873077446943f5832e0fd21ffc5850b0637521fac44910b1023e431808e87e705642e943d98e063f021d8c1d515890c4e3238f6e820b144475140ad9e2a3a8c2958f24800f001c987840f000e04140568af919522944875837a815b0c4c0038425270632a408280ad081e4c3c1bd83b11db6294a1d8c3b10c86228ca2187e302ee22a448e8a46876343ac52443138626001c6548105015a1974207930f24720dec9ca91708627001c9878007151217740cd81cd085a1814056864b11fa0414207837b0e9e480c1d884ad2d9e250a142c75928b904160038ca9050a0414056840f084a10a4842831307b202e41fa8b9d07e64df21fac0b90e06001c32586690ae24e0c1fa83f303aa14cc60a43f3800e2a242ee93830c9604049839467245653c410a832107e50fd62998b8687e735bc0bd8e9487b3509c59e431397220cac6de86e51b124c1ca564285800e32a41ec8313020a103c2128429050a357a1ecc7590626001c32e840f07b22a2403d85dd07e6228445392d310be4e6c216922b0f022c321f9c6470fc50f66189865d00f60c4c3218007081e1dec451904d0f16228445492d3109e4e6c990842d27062a242ee817724562c1a142c0ad000e02e41424313815a0c4c1ec81d517250f6618980ad020a103c21281bd0ef61dc43c588a103aa4b4c8834313815a0cac082831318422e4c98384251b161b946df4313815a0cac207831321d62c22189c00715121774325819b245610b40d98143121d0a163818fc51c0e3f0a082c00719520f6405682851bea001c9c18ddd16f617dc037864b020a514c6f7428587b20a145be8101015a1974788923a850b040414283d9062602b4003865d081e4e0c1f98c9526ad0fce080828507b20c4c7f280ad081e0fcc50a8c0487e71d64080828507b25ad4189c0ad000e19744a18d9f0eb20c4c544819b0bba0734195842d250222cc42f94612c590f661ec81e1015a040400393a51722192c544819b0c0a23f43a78b9d170e12b490143d9850a078432580ad000e198c1ec8b5914410f66003864b0cc645e4056840f27e90a16056800707b20a146f384272ede4e0c2d585711bba1c0c05c83f2850b001c1ec80ad084e5dbc9c185ab0ae20a145b98b7716e202e485c4285800e5dbc2b883d9084e16ac05693830202103c0ea944f01721c0c1428ba726020f4487043f38a6637d21ecc10103c20f649cb8ba5173a2e9c4838b5c87b3001cbb78597015a001cbb78571084e0f645a78a2087b3001c0568771270645e41cd43b195b65b3c56e430f914a154a0f9cfa923da04848a540ad8dce001e0f9830f081e001c3ce80ad0762310c32e923b07fe2dea0f9c1f308725bb4303830f015a192c3ce80070cae197420793810b2e1cc421583f326ae1dc43f188a111524b4c42783d907ea01ec890939a87eb379c6ee89351be90fce9c4842d0ee25bbc3c588a111524b4c42783f307ea119c6fe870b1bbd119e9cd91f91ae90fd69c4842d12de015c0af819b2c0603e44fe856311020b640d983c904ca050c2f085ed0eae4e646fe931d1bed0fce6f48de72502)) (q (ReplayFast.packedGroup 6 0x148c571890d15550b5e2f88ab515f22a940ac95db075a575c2274231864a10a424a842d2cc24bf4ba297390aa20f8454482d703ba4aec33a82310eee47e4459885f283e2edc4fe8bdc87c31dc41bd83e10be21dec59288b1116622dc36b926d10be028c6d7878727d6148c53c8ae3269e2aaa2a8c9770aa22d3e1df83a91b2d0b5e1928429092a10b4ba281dd05ae1dde5d58beb0bf61dda16bc77b0ee210b43a791f9116249b43c386fd266a0b5a544c66703ba30d45f68bb907662a22592d1f927362aca1f0c3e115012456899812912291f2e3e582a096475c2c96a82f695f7020cbc84937894e12a404c89371d0129fe6b283ad1b9d27062c2952c92130efc6704255a12e46dc12a8f208eef0efcb5b4773877e53921bbc3a906ed1d563ac89092735199e9228c32878b18fc31e832a864b0f1498383250cce53c2192c02906490f4e56096b715850cf62c189a6864b10a41e29307067a0c941e945c78ee62c8a192c51f271212442168927074a2d7c3a7832518e25a2c55f43258e9e0c94639968b15810c962fd96b7164a45b41928ac2878b00a41e293c90b8e199cb508429067a0e94aa9888b12ee1d545cc8afa8ccf10a4b6896a1067a0f2cb7b814b0306199c9f8812d026a12641b697370e6240b494b82a124ae53ba333d6a108520cf40c188d2878b171c3bb83c508520cf41d289c10c963e5c3ce866725f212642f7842d08ba03ec5928a7f0832042a53fcb4f14fd2c9663996b718e927062e38777078e0f144e0842913f625da4e0c65d16491dde01485c7067a0f4c28f877712c32edc5da8bab120a2eb23bbc77718c6584464f477783ba23b22e3c5c72d42050c21493c904720cf41d28777078e222c3aa89c116ce25845cccb8d0b4252146164b8d8b4230ba5b3cb11162628dc58649c197f62ff451b8bf68eab4f244f1814313821d544079245089a1684b5b8e388eab4f240ec814316ce11344f1877d08325adc3aa4b678efa050c5b2cba50bf610644a68b9e93832e4c0ec8b6d16de28dc5b447778b8e08e43bb83d292c330c46198a3718551dde21496d12d4208e419e96f70296060c9f8812d026a234cb9b95f106da12648168733252e218492b82a08b8f1ddc11c8429067a27ec5b283a50b8e0f1c4b0841913822c444fcc5a11859270611c91a92cb21e7497c89c092c3258411c89f908322d9cb2c879d25f22ec47824b67961e5af460e49f984722d9c3ce92f9083227e25b3c1d5101d258611c923912c22bd4b2c879d25f210644e0d3771e09258630189610eb25adca2e844d0c8e298a2e3cb6504720e941e9851f0b8e365c618950b138238fa2e3c51f16ce2fa42e38c3296cf01ec9214b4d969a2bd25b2c3a516ca0f1c5b381e316ce1974a3d81d9290a29b25b3c65d16ce51ec0ee948516252d9e528948514a52d961d28285850a15540ee893d983e160c4d38c2c8aab2acc535855515f10a1632085fb16ca0a1449e4b6583ba17ec320949d28b91dde11c877708520cf44fd823902de0f4ca908b932cb21e7405084990e9e0e248b68f29048a437a3bbc33d171a192c7cb96590a3e4bb45b38b6318f62db45b284c10d9e1ddc5b44b8d867a2e341e3949e971b08e4214833d13f62e4c5c695b517c12e4e6e78bf900f636ea5c6c3a5171a26e65608a5d13722b0a5c6cb8d0b060774b968bfa971b07745f949fb8e1e27ecba04b5f883228225a7ca552c7e2a022d0c77d169d020632685a10101051696a814506952d660cb92e496a354245604b4f883240ea18ad34b0629292e5238a4b256e2922565c1e316d9187e3678aca888b1d7c22245c7888e187c2e396b6969b2afc534923315612ca68a4914107b6449a50fc0451155263650f898d2e7a4392593c11f02263cba51bc75928e528aea068ba4867b5b2419e4a1f931a3b1411d8ed0931b3ba4b9e905e8ee72c9cb328b288b3b14dc16f40f5ae6e03d21f0ca3715690d0e5c693f0867b0f8401484230ee6108c19e96a12ca60d0c22b83c71876126409d8a2b029d0d0e0148343067a108c0d082fb12ee594c31186212d425b441d283d32dee052c0c08183030e4fc409690cb0526009c03185ed28f230ec216855192ae16746a4433d867a115cb60864d068600a421185510361255e6188c332cca30aa2ced245131a255a19ec029067a0f1c592833d078e5b043268343101e2d346188a69185601b42ce480f97422c3c03d8b8e867b5b043268343005225dc1a196c1084630ec19e83a5101e19346a4924508aa27044abcd972cca36422a8c9770aa2203e5ed8a6912ae30ca2a8c143074a35242a88143074a35244c68a1f1b2d15466cc8e3f0eb6154471d93a7101d2d361a1974502de51ec0ea9240957b08c4117868124e1287ea40807b28e60caa4bbca1f1769255e5a78be88687108c01483430ee70a3422c94bb1b824fc402182d486870d0c1f0d30725fa547a1a1c95708460f8422b8773078e25dc1a183c728f6078c3208a6d0eb240e41bd497783b2255e1f083c7074a25dc57f8b110bf62c4c3ac93ed19c227843898715113215c458580a32e224d8c4ab497788460f8422b8773078e0e940ee897706875a84b2984992db630ec14993e726da0d0c0138a2b807a010c515497794a629444bb8a3e9533160c48a43f3a18622c21f0c02907c20f4cb2986230c425a8421196d10342) (q (ReplayFast.packedGroup 6 0x764b2891ae813f016406683251e7a0244b988429093a1e449f997610e661cc413e895500c202bc956405981160164066832508525a8446084951e8a234c01e81310b5a0a3c9b6809e851f5a84214814b051d06460b189530731022e19296d280b30334192819108521274b5089fb092a5b44045842d0cce108c1a08f4511a62e4c0988e470efe16b42cd873106860164a779303030a312c73086210c460e541cf875713261e52211c32508521254216808b13f61542118c4230f0d06460668325032210a4b508495011608c41a08f4524b21112045c0cd08525b4419284952d42116c833808a846303347768325085212542168231097e5a7458c85c703b2073c5d942318e9e23c4118874f111523c658c888ba17e44cc11d8245048e41c477b8caf2369064621480cd064a125444596a10f225b44a00847511e20642445c0cd064a1254216849d1116529c22b8163126e5a843c896d11e8a050c4698131260606142b8859b0e621884311839529de312c1cf875712a2258448a8d531c5e255cba44961878a17ecb374951942a32741df89e0926f058c0668325092a115c216849d1116529cb5087912da2050c4698f452606061409886210c4615c439886c927d653bc4328c4b25a60e7c3ab9399257e28520c8c0cd064a1254216849d11160f14b5096f70f22052cb688eed27e20a4c9568c41032204d42f785710e66197c12488651936506464e48f1819a0c9424a84752d425bdc3c8814b2da24fc40a18293188204d4440c5710f4f4fac86188668f0f0c94854477790be267a2f4c5fd2a5515562d08f7c8117500492d94cd11a63d7c7a2808b262d11161a188d287e72d5c19583f326190a3e0668325092a5d84147812c877b03948014343a64a0d0c15086ef0cee3d3c16f428fada24fc41478307061217a4620408199ce0202118d50d077a2d720e7c63d2071033619296d3088a073c9838231019a30c2222c231019a073c9838a6b088a307c2c1947b260e5d0c61689a717f511160e7844f019a4c1ca3d4285971a2ff2118c285019a073c21483252b26355c71f823108aa115c6e781970ef638e43a784190ede228440a92d31ffa4502142c1dd019a073c214832515f21dec118842d08ae2b040cb837b0c821d3c20c896d202a467a07ac3c10832467a066c0cd088a073c983832526162e4c21495931c8603d433340cd819a11140e78429260e08c421686410bf60a140ee85330ef61d6445685830b0a3032299cc2f182e5a5c61042858c8217ec1bd82850ef61d649cd87552d2222b445886d70b7a13642918ad2819b11140e78429260e08c42168457019a199c5c980f5a73622c49368771187d03360e79307088a10a41188457064a564c2168641019a03d40ee81e316122c4c57f8533160503d607a81d914da2a7c52e40f594862a7c52940cd8bf6073c9838445085208c422b83252b26127449b842d2e72058ca268609010a063c07a874f028615540ee87772c8e2c9c31292bf0f4e0cac6178bd9019a308a3bbc14b28564ab40fe970a8aab0dec4a888f0888b10a4222870f05be4a24ba0444f88520c94b9c8554888b10a417d86350c9a4fe21f0c3c12d6d073e19296d3039d0cf6228907e850b2b9447f8adc820b3f4c082810d02323cc2118c3250929073e1188429064a1254216844f039e116c14282d79102488a142c285078a1ddc16b8acb08320cf487583d3af4a364a19ecb9d067a2e4216bce2b1c7a0cf46e9428593c61d3c1e982d70f0e111454f96b0839f10a41188325089e125421681cf08b20a14a3d874f07c1113e17d870f1a3a06c4b68974126da011492341cf885a11d4ba281cf050b199c1bf947a84635ce4214832504620a1424a842d0aaa113c49ec8811c7e365c71c8dcf132647e2440c74f29021dc44408419187e467c45083ad25a64e646cc48819ba229fcb328dc8889f0c9421497390aaa1254216844f078a1ddc440815f2d52245449e895723f2364c19e8d8892af22c445b926d01461dbc19589191c2524f671e93ad134d24566e58e211b7922061e2877716a22bcc5ac893c8eef2204a038ac08aab0bec3878d1d2da2491cba082df010a4a22227c74f064a10a459183250852125421683e122b2057c4b896a907a60b5c2228419153e47347d88d94888b19042fd8d691ac21dec3ac967687a7113c2fd8905075a0f4a1f0c44505ae0f8454f81dd17d91116222844f956a2a7c5534445920a26e21f0c1dd17c10b5e3208776850b08c42148325092a10b448a846113f60a144bb8b930cce2d3c4ab837f088a365a142c2d716a215540ee896117d60ea414242d7892a0f1421682d703ba113c1f0491588520c9424a82312e721d3c23a896f2e6e2c8c95d867705425c9a3c3d6b7233e10646b447778eb60eb448a42d78bf623b4a4e83bf29ca0f4a118c429064a5d1497e96610462125421681cf0cce0b5c1bf8d971aae389c71c91f90ebe41fc4588e330dae3fe449a8e1686ff4e6c459885f06fe01ec5f4899f18550dfe6c3899f06550b5e1bd8ab106fe2bd20e7c2d7078a07741f0877b089e2fac60f8c2d0ebe160c0e7444f8ef617ec9cd8759116622b442f858319c20eb45f243e1986a2fb4610875b075a2a6216bc37b078a1d3c16b8a5b14d629b41d68af085af17c416b877b164a22c445b86d724da028c6d787870cbe) (ReplayFast.packedGroup 6 0x26a0b2c7590be218f42d9864f296e243c42592bf0382135c423409b84f6001c0b285ab013602ac1e981430452243c51b842d06fb0e9424a422984f6026c05583d302864c74426883306fa08a40b285ab149a192c28f92ed1f2e2cfc67d87511a050f4e40e827a813709ec0b285ab0c960f4c04d8b3c87a70f4c5e681d504510f4e055827b02ca16ac0cd92e125ce187459e8cc70dca335a1bec27b149a17cc055422984f605942d5864b128a08a413d864b000e4b7c858422984f6059497685aa82cb09ec0b2822906fa2a542d796ed2ed50df60ed822982ca2f341bb827a82cb08a41e183d306fa33640eb81a104f602ac3258007179e2e9c0b281b486fb0f4c114827b0156192c00381d724022f3c454819b109e0df40da43d384520f0c0558a3308fa5992114c22904f60eae325800729cd08a613d80ab149a08a4303942d07562494b048cd8875702ac322894884532cfc5978435082a08a21d0c00727c10e662d08bbe84f709ec6858399179656942d5807b19ee202c66a8b3b0c060f04b1f8d0c87330e640b58cc504f62cec1e083a10286530405543a1833609ec59d937119ee0e640b58cc50eb65ad40554399a45610b413d8b3b276e343213dc399152626044c1827b2e9659d44b78cf719de031c07180ab19fe407c933883c84f7342c1d0840f17960e645498981130601ec0208cf7084a335405587610efa17d4662894d078e050c13d43a197960e6454980ab1a1601ec0208cf710160e8466a4399884616ac1cc819b07560f4c21181011302260cb9d8b3b12de057c9c380c708da039c07680f3255a33fc6858d0d075633541e98cc5267622d442084230b5658c4b1585a519dd0f4e1d58cd5084616ac686843507a62f2c0cd8fa31a162b7cad383bb117a22e441284110915108e1d58cd507a62f2c98380ab198a34341f0c99326750f4e1d58cd51a1602ac3b788a125a659fc68643ab87562cec1f083d287e7115448743e1a5fa2f2c21281a105f633dc03d8d0a87a716ac1cc83ab16765e5456f88bd1a1a06849c3842d2bbe33142d583a7083a1fb21d5cd0d1a161d64685878111221b5c0f780aa874306c40a1929d0efa5acc494439983b62f2a1cac44d18de4a021bfc6412cdd0d0617f881084535b3c055c341045202ac68283778c96001c96f43418156341468480070b56192c5268d0709a217fc1a08bc90c3a4b840cd930719a62ce40da8cc32676050c0aa83b5266e22cc36787c7102205f43ce92ed0052137c831434181563414683807b25da0caa114cbc901be341a055c0ab0b560dfc1bb80ab868208a45e492fd1672268c1a082291792116c055842529ea4c1c0cd936901aa10121a0c34119a50dfe0f28b3886830d0459c977d1a120d0459c822917924c1cbd28cc286830d041bbc5ab12f608a45e4896f018e25fc4be96752e96038c676832b078a34e467e434184522f249c4842d02be4c1c4938cc31a124cec19f88b3116e4bcc051834119da0d0c408821706ed0d0e01496a8868325f44bf822917924c1c661832513820dea192d4011e7a0692114cd071a8e34240de80410452114c6ac8cc32e865e2a114c0411a1217ec114890d198508a668481d916721d642fd865d0682185411483c51cd60c921a0c1bd1016334c6848d59153d08a61e38228864b59bc68442d78c96001c30b42299a0e25fc4be834112fe25f41bf82d7065633b41cc814d2802052c1ca8bc91636133403e834300f658dc661857f04520c94658439992fa25fc1bf8ced0d9e17fc16b832b031601acb0b8d050afe53fc434885f1062139c2e68774872b25f44bf837f19da0b5c195940110fa2f2403d857f064a32ec658437f810a505c2ca92ac868713442ff940905ae226419580a329f201ea192c97f12fa0c941a0c8111e7a05340a58b1b2ec10c962fc84d112fe1b3c4ea8cc3078e0b5c1e28a1c85af163c4e2424b84964ca2147cba706a10a163b2868107420e7c1f896de846311742ac40f58596459a066c4552d21027e925960c81174d94540405981160334192809f08525a8424a96d1085a0d0402c93d9260e08c404c940105ad016621480cd064a027c02c808b050a595414783411726203c2d0874f01ea38e21a0d6d101022d02147c059019a0a14b2a83250852564c24a842d2d42050c04f808b294e113cb0f8667172617bc834877b083225347304285885203341928495085a5b4404f805901160a14b9784752bee1d3c5918207248e0bec49e4285885203341928495085a5a840a1809f00b2022c405866706fe38e44888e171862365ca489782813f10a40668325092a10b4b508143013e01640458641051e0a149ec9099260e45644f1891106820d0c1f088fd0b420f4a1a0c32500b2033414291592d4210a4488874f051e050c04f8341142a155407a8dcc850b0a3c2148325092a10b404f8285072a0e642fe83e113f22fea1cccb11153e2c0a1cac285064a10a404f96a1092a0a3c216814303b20d0e3bd834316da5cd45ce4343953e243c5b44285851e027c1a081d905090d06b50814316de1df45b2428f885203341928495085a5a840a1809f00b2022c40588c12caa594c1188fc91c0218343a789e312220a3c1a0834307c22fac71183ab235d0d0e588890f16190d063bd864103b2531c1f988ad0afe2e0c5aa95db170d0a3e50a85332d62)))) (q (q (ReplayFast.packedGroup 6 0x3fe114808081d309ec040c16500124c1c5e1809b179a1d640408425177e1dccaaf839881030024983816517862f340408a57013603a443386d70226026c1e381630c12063c0a1933081d34c1c52b89211246026c9f581e30b0615f457e8bc5178e0f1c0b186090c9a48fcb9181b68103002498381651786185457e809b179a0f4cbb940098012109404080e910ca4b4c07f930d23f210b424a8429005206945e640ff81d221949698081261a03fc074886910be219496980810ebe002421291f9085a10bc408891d1799044e0f18afc81ff002497e80e901fe10a459e40ff810203a4434885f24625dc404d40e98012059404d865d27d6044c0ec81e3101603a45e18a8b01fe39aa074c09b0226078c0ec8009084a06842f8815114ae2a34a7a845b209e28ec54785df01d210120a8c0810136044c0ec8009084a17c40a8815b08b610bc0d2415b81362f145dd8a3b1ac62f1a0a8d0c90a3a22c2089c09b27d600240b2811302a24bf40ad8a57294e2f0a0adc08108a605440b2800901364fac08985f10c7a056c545897512e608146748cf107a6059cb48415b8102114c004880b02a20594004809b27d6044c0ad94a71519056e0a881650012026c9f581130be228ec0ad94a7151d056e0408009084a3fe44088157152a0eccb324157adee36120a8c1650012020404d93eb022617c451e8b3310162cd451d8b371ac603fc5958afd219222cc3bb827a8227068404d81dd0b0615f408992fd11ea23cc5998b3509662cda089c1a1178e24845e1892309662f12040c081150a002404d8113165a4bf419241138102113c542408182ca32f400494a7165a5d344058cbf013617c451d81d9198203fc5de40098012020465c8151088a044a0a8c44d08962ef484c8ca4822700240408cb913264e62040c11307c21dec3af8165013617c431e896b199a05444568575199e0204a53840f21d62cba0a8c4532f1e42645df411382ca026c2f8863d02a2197c43292d3267633342d6811282a315c40b283e10227026c6668cd125622efc0ec94a7165d00260b2809b06d21d7c0048ccd150e07745df815119a2177cbc781570b06333c452923f0e26031c3cc88b50fee0d040894157813617c41bf41518ebe026c2f8863d0afa0544228880c82a3026c0ee8bbf124e044e0f18b2e80130da43af809b0be218f42d9864f2676111c45988b5116e052442f92f31082044c2be82ff14ae066c004815102ae249c211415782ca2a2c0ad8a3d02be055a0add2311529055e1a18811075221d20a8c1510b9e072c0e680c72f260852004c09b0c7a17c41b4875f088e0524089857d0c9e16cc99d88b705fe295c2ba8a8d0c9a059454588c5118622cc23b85490a120f7442b8a3d03d205440ad815712de182449387d70686537417080091022562496a89c9067e080c10b902e85ff1f540ac8197038a153442a4113813618f42f8875f088e05242b8933b11621dfc0b285b30c9e044c5478a8b098a0bfc52b8159032e30f43cd42ff82ca2a2c99d88b325e6111c2ef8a8308463fe440883a9042e258a089d33b11621b5c04d863d0be21d7c223814902ca07740f18583022633ac5e38b3719ea182432693f729b9044e04d863d0be21d7c22381490b064cec459885f02ca0bfc089899f19e10bfe4cf8cf88227026c31e85f10ebe111c0a4811303c6077499d88b50fee22cc42f82ff133e2cf217fc5890e2635e47fc834110220bfc5dd4341924e3fe41a0436982ca026c65e896712d232e454281dd177a0da49f581e30b0615f45968cbf19824f8c888896e86d321949698369194a50ec222c759198d0da604d81dd177a066c1b48cc10afa269a211d7a514790c960ee8bbc82cb026c2f8863d02ca0c9421188ff08524faca9783d30b7a11142558b3525de2cda1e9c759108e1b5c77892d31122229c1e944458ae216cc98e85bd02e2134c9de44298eb22194433886925a649b442f83d387a60e94b164423813611142118428889f078c04d4429888a0594214809a888b0c940b2809b0be218f40cd92e7088a28f459685850cbe219443492d310be4ceca048b2f1022109422d842e888b026c1928759039d10a6ae08afc88470764a2f4325864a0594436809a864b026c2f8863d0ef60c945e6819b25ce42646638cb50ebe114445693d30ae24ac4680439987322bf2192c16504f752a404d416584f60c94222842302ca0c94222842882cb026c2f8891302ca11540a187551e7a3aea222c32504f6134404d83a5078e23fc222966508a656fc4058cbe888b261c4c2820519f1108e192827b1182108c214c79109a2026c4c2820511fe33e2211c791013617c40b2814311fe174c79e8ccf0c3e2042192c27b0136077419243d38ef64e6cb7e93cc864b09ec1928a85152a026c2f8890c864b026cba18a952c5e2a1a13dc27b07a6066c97392fd064a2a14543933b1166217c4cf8a94864b25bc0639389085a249c268809b27b2419c3bd88ff064a25e42bc9766864b066c9738325040a32fa1e9c4d10136295c4908923040a23fc5e242058c9a169ca32906100fa4ab4102427b84f62f3413d809b0c7a17c42c2865f07a62ef43bb886887a709ec04d863d0b0a5d0c04d8bbf179a1d6429d8bbb04621dcc408427b813618f42f885850cbe2194969819b25ce4bf449390c9197214ec663422983b2) (q (ReplayFast.packedGroup 6 0x37c49f4011863e0eec0a1840f0046004400f801905ba275c5d38a07298226ea16ec31f0efa25b451442b385660a940ef893a85670a943208283081e0c8415983a705ba109c004886f03f607dc21d93dd116222e493688251f9e17ac24542dd85660e9c1908283081e109c9c49795001210b451a93dd120e22e416e899a85670c8417f81430506103c152801f00320acc51295df0be23894b1142b3854a2e9c159432185fe050c141840f054a274c3be896d14490bfe19082a503be0bfc49f4321854a0bfc0cd81e703ca008c008801f0032246c474934126e2281c50088ff14210bfe152831f0ef60a0c207865d04f61a3c0fb867d03fa1d4c512879f05fd0c7e32085fb07350bfe4b6881323250b7618f92c085b75d1400442b383ca23e2153c41123b50a9613d82a513d228c40fd81f705060a9c004842705b2273c159870f14150ace21a962714590a9e13d82a503f607dc3cf82ae854b001c141c1fb03ee5b44a6c800884f7004c345802304f60a942498011003e19f4347848f112607ec0fb81f903fa1094141872d0e4a09dc3d1831712ba253c2218c4712950a9602c81470d1e19f43a681fb03ee45b488f82a521410a0e02c814703f607dc158427b83f607dc13ac05929b2051a114c6bd0011085e3af833c83d3004c0fd9440832b54140d241658026001c1d081b1029a491a05cc427001102660098059040a4d62012c27d276609d2010c0131e7a02440a5814d1a59006e99d88b1102e111c02c8147082e0cfc00d83e9032a0a0c53d401b882e3d82009c0990026165cbb780130132006c2cb83ec8037006c04c80130b2e3b2438f80070c96321416d401b8026001c33d809909521a24253827b0e22165c75481a48027026425480b903d2059400989ef13ce277c47f89dd04525dda009c0130b2207a404c84a7037e1a446914013842e05940f480990026037c49981e720ca236a009c1e9042e17ec320809909520a9c76497770ae2197c43292d3056607a400980250042006c50388ff14050ace21f939a854f085c05c82298e261e7c0b281e90d1a19ec3a58099094a480c114920f119a164cae34229894a1a3433d874b240614947e2421783d234f404c8e4701c626b20b2c1650b2202e404c84a525de5c44004822906420c7c46b41e9817207a44f580992e2205940048591063e08a20f4c0b903d2238c4f582170d221644193822981721a3433d874b019b1e7c8b640b9817203340f4d46d20ce085a066c27b0172238c0668059028e1a3433d874b0d1228343888e7e819b01640a3870304f6283205cc0cd00b219ec04c84a90d12008405c9629053a09ec38881e8817309ec05c8059028e1a2433d8711054e12945138a0f0452239a153c2a706f65a5c46d42a7abc619042c2865f10ce49b4153832b14264afc9958e02854f016441a8146817301640a3868d0cf61d2c34488d904f61c444fa80b907b10336a3684a7013206fc8338591205a1c4c02c8eb30b36051c344867b0e220acc0668a0f0656284c49989f50bf60f4c46684551b5e13643aa40cd8c8201640a384a50e0603342bf8e9d054e247c21289cc85673acc346867b0e961294009889b041e545a153c57f199503364ff8a03019a24c213dc099094a12a42c6864d0a7908a605c95e8839b07346ae4217945e16dc49c4215842a121c244919c842b44fc24291308407136478541e980b2051c009867b251e0ac20e6c2a7212a3e020d2c2b305b600220b2c0990b1a1c7c7644157890e44ca055c2dd0fd6002204dc09b17a634ac2208d208137026c21e958681372ff421f8bee8013026c0a385ab03ce02ac0048a96828f055c055800901364c1c54b8cc903c62cfc97e814682af02ac004809b02ae077454b415780122f3a0a3ccd9120a343a055c09b0156051c2d581e503be002404d898b13122cfc5e7974b2cea33ec47f8cf2828f02ac04d86410012051c0ab8cd90ede269c3be88a90ae25cd4051884f028636bc255816519e61824049932c82cb12ac004809b095a54bc67d92ef1a05055e004809b015617c4212880b19f623fc67981b102ae050c6818413296d051e055800901362cfc68781d9028e2f3caed93071991056e1de812c82270f0444640e987825392004c0ab013600242d5815b022603a45d381e5120e2cb2089c16501d303a40898bcc82cf5b3c242966482cb05940ad8ba7001216ac04d890703ce2a120b2c15b03424e1c2169795174e00242d5877b120e419c4b780e30136259c6528cc12e961f4c65f415b813619740ad816502ce25bc0d28985130e073454a96752e96038c73589a6839b00242d581e7013506960ad80090b56569c458926d2401059e00485ab02b603a404d85f1179a0206ad388b310be02020b2c0090b56056c21a809b082a5b3cbc3415b99ae044e00485ab013603fe2f8863d073503a600485ab03be026a040c759264d00260748165001203fc599400982ca03a4040800901360f1c678811326163332074c0810012026c07483c702c651343048615031e20440a181dd152a1d641df942881d3020404d81d901d21d640408009013618f40898b2f084a115c21788112ce2272c51b879313c2148c0a19351166905463bd85f10c7a22c445986d724da217c99886130f15044e3ac85f10efe065c226967f116222cc40b86d710be4cc4b1686132871) (ReplayFast.packedGroup 6 0x5352265c2a3271912ce151886289530a8c29c44a7854649da252c82700111246151927288f70a8c3e8447585464892169c2d30011081e1038008889f0a8c94742d185a20022167c2cf00110b36166800885230a44004420d85460832107c2a3041d0a661518298888f1c2400444458e1e0022221c2a30e210a7e151829e853b0a8c14e42df85be0022104c209001110fe386800885ab0b5400441938546064a215c2a308550a36146800885270a4c004443d95f605921f7c6450882378a190cc5707de0c8221ccef503ba56ca217c01104b110a62bb907f0b9a2dfa213c26f04da098c151924b082e124421081b129aa5b8c8ec8f032282431c8e291cd23be0bacaab442385823ee220bc4211411104e9bb936e82734aac09c4195a68e06521cac1970729004e0098be6852b004c14a4405802653aa1f6c0130a1d0fa60098d1287c3004c98b43df8026179a1ecc013252d03be00980ee8797004c23d43bf80262d1a0ddc01303750ef600993fa8347004c0d1434180264e7217fc0131d810b7600997228593004c26542b58026521a0d4c01303510a6e009850082d3004c0b442978026500213ac0131881096600992ac84ab004c923420b8026493a102c01324a105d60098692804f004c013414783625b8c98f41138eb21dec210811281fb141449a84ad0e064eaa010c15901f9005e00b83cb0041005e102866b002e0084a5383c7074a01640a3877102ea4bf44bb84bf2d3a082c1958bb318c236e464e420bac5a224493684211c065abc64941758ee210840ba8ca31936322c1898c9082eb5a6ca76969d28ba22346384021804205d412c40218026008403e801504b20044a00814d0296095400b8059028e4a5c096829900c200944e4820b0561008600982590022052c12a8059028e4ab4102802124e6145405897611c9a0ac43888e410cf20d440fe4021802609640088205255a06b4a00814d0296095400b8059004209ec1a0820b077a04c405b8731052e0f543888d170e39082e02c827b028e50442988059028e123c4de8a1a8043004c12c8011255a053412a8059028e008413a9761015e0ac4105853884eb09640a5825500b2051c4e482b1053619dc34383510ea60aca010c01304b2004495681ad029a052c12a8059077a008472680b70e9e01640a382b305fe5452102c0130022529c1024259802606c45e88011031601f462280591e7a438c12a874f1a22095c68b82591522497402c814705ba545212cc059003a5b5417f82c884af01640a8814684ab10940d8842502eb5bdc24a849d00b20f64339922521c606940ba97608417004c33c86750122500c0a596df0416506cb5596e12ec206940d792608417004ca01814b0122016401297611a5a51ba0f8c25503e2095c12c8ef883e34ccc8394175815e4fba04cd15f227a0b2c7bd4017802e0f1c11c805921c60f7c24d874f028e02643988141856a545204cc017078e08e402c90e307be4c2c0c8874f028e04c444e8150810f30ac03d8e38802f08e402c8017010e5bdc1054087802e021c02c8147013212641ae90f0813312441f04087847201648718098802f10940088059028e005c13a849302ea07c462f85310026124c02c848d0472051c1df898d030601f40439247028214b40f491d106390efe18185e527520fa436283be87d3563409641f182ea005c13a849300b20abc0a34175802e09d424680592712124c11c81472496082c0ba9505255e08349438e4d18ce002c33a8e5f046a56c417081f11a8909d611c805904ea05d40ca427584ea0f8602c8e65028d09d602c8147058e016439882751cda5b5204cc49d07b2125200bc3e104723bb40088017031604b40a6814b0779005e11c805907c214d400b84f321c600440a3958d0d020be404c834d0565005e009823900225644ace800b002a005c94b43e18026016411c90e3047a0f8430496390022051c1f482b10d46081438843e98472438c11e86092c721d3c62f829f015e04b40c28d1087c3016411c90e3047a392c0088147294e0f841f4872f05621d3c62f82b287d3004cb1c8059028e04c409a80d7010e4a5c14f85bb02ba0ac435186c087c3016411c90e3002258e414d83e10d46026437143e180b20ac40a343df87b201640a3845708ba14c21ecc48f00b2051ca6c82c70dde1cc473693ee877f4d6439a43a987520efc6ba43d38a22146c60543b38ece251c640439b824256521ccd05f226a0d5c894437f9ce2394c1ab8e66817b480c7e28f29241e447c35080a701790da67a983539f260d5c7c443479aaa3ce21a1cc6b062d0d0604893f30e5e09fa19fc2b71efd0cf68dc902706b24632192d02906b2463a190d08118ae0aec8a3408f9e82449415d8f868047109402c819b209e4c1c1a98023035e023a17fc0591a2e49ac16ec059056a051a16cc6210c5a06ca164c0591a2e317c0a383470ea6545215ac2b505760b248b242b59f820af47bf42b394463d0c68c8f92854b3e147c783571e8d09ee4f997590ce507f615a8ef282a31db4a5c905c804749cc4e1970d07bd006616c8008802309ec008801913d9007e7658e02803309ec008801912020f04152865d03ee07f4a7e879f13e2516c2079360803309ec00882a500324e2421689e513e205449cd401984f6004449682a5008210e2008c2a505060bfc1598011063e))) (q (ReplayFast.packedGroup 6 0x1d0450c457780b24de44b783d109e30164003879f05a611a63a7871c811b02341e741f3800e01642be81f308d211142e380b91b760cac3b788a12c064b4c71493dd1b0d11a60f9857d004a19440f38469088a298a234c1f30afa194437e840f088a02e455c877d1e6a2284969960315ca4f7455541f38afa009432881f30ae2004423485770b0615fc278941d247a03c4312863503ca28e443e81b28aff15dc2ba85830afa009432885710dfa103c53280b90d1e580c2e48673155915de2be80250ca215c437e8007081e01642bb85890336191c05c8abf0efa1e3445092d30d224f747d18ab08aef02e402c80070aee15f437e840f0afe19e471a864703363f3c45092d327ba3e8c6c6457f88d215f40128007267e2fe461984352c4e30c2234c57d004a19440f982d1000e15fc34985810aee304c70580b901e636c470c831b12de11a45c297a51afd1a4e328857d000e15fc01281f30ae20b4402c858915b215cc05c8ae9157e03cc348831b12de11a46988a4e8aff00942c185750afe2b5453080f312de0794523457d8ca2001c02c857d0d26186e64b85830c351a4e2be8059000e07cc32886fd0d262b342bb8ded267e461c603469380b215c42c185750c7e2b24a0e850300b24cfc52f840f01722adc3be8f3511424c6c2d9837a8afb01640038651088a379456383ff0afa378499f81dd1801194600380590ca21a4c35384451bc91a9e32886930ae2001c0129249088a3072349c693004a19442b88007017249245fc86a7026a4924012800701262c3c2d08c2a8d4f15c402c86510d2600949248007182615ccb4c86788d2715c400380590d265a647e646938ca207cc2b886fd00b21a4c30b873a8d27001c20786cd0dc237e4b8293d48ca319442bf85750ae2492400380590d261a9cb4c8fcd03b2529c5ba46a79806358c5ff4693a49200940f28131026a03946078093161519462b8924900b211143288c0103ca2c24a538131181a03942bc8c188ca3111402c80250082379a0f9c71f0e2615c437e840f00b2111405c81f30ca21a4c2c18575159237c4b77916f249222846d095588d2719442b8840f1bc2367c6f4857d0efe2b1c79a92491142300496991190f2d19462b880250ca215d42be869315ca49246104693881e1dec79a88a125a61e5cacb843524922ae2328c40f0d26387c6db86410ca11a4e0128571081e160c31f85c90d1e19463bd86508d1f2fd49248aba8b932bb49248c2883e702e422287130dfa001c20780590e461c940f985c91bda370c71a86472d2a194621a96791f9d07ce2b88007081e171c7148dbb1bca49243bd843515c21e5c0f988b92c6a11a44128c3912de2d6c090848a8b93001c05c87130ae201642bb85050d1e3f346d28acd2dde191c9248c07032e597409880c70b9207140a994a716f1172632885c88d1f02e437e80250d221dec3474691800e30cc9248af68d1f0094003840f22de22849698797085a10d455f90f517f11a260038bb5004a31fa33cc007184a00946f645c7800e30740128de48b13001c534802515990fbe1fb858880d301a46f24329961a079461543239566079c6cb4201874e0eec5f5402583be0092066c2210631009606f81bd08ee001c913802508ee001c3a780cc804b001c33c8d970d1238e4100840f0646355c012877d0ede22a442794a71c2e5d4449a81431c4e171c9b84323800e38e41918c9f2c3e0fbc9ef4025800e0ca464f83c900491a2600381bd245d0fbe2f78143081e2c02100c00703be0fbc92681df000e037c71f868f0172077c00383ef01be327c19482010342103c220848b1892208c38188051c4e4dcc1b743ef8d121a441e4868f03be11dc003840f0f3e1d3cb6283bb1c7e38e422083ef23ee0d641f891928d2319e400381df01be365a347c1df000e19ea346c08706551a2600381df03ae037c5d0467b81be373a33cc1df01be001c71f89071c7108ae00882d104560efa339c7852675187e62c8f2d02063de219fcd45067e459206dc5a701b604c2071c79f0e71036e32680e301b64a9c29d40db81c6036c007861f0b4e129c29f461f8d5e083c22240db81c6035406d85a703ee009c023853b09ae14fa071c6730b4e038c39b827128c9038e2d38673013e038c35f80590b761e7a071c5a70c3e038407187208c3f035406d86f30de2187a339c4450b4e471c950466b8f3e073230fc65b28d207dc01380470a79187634c84df0fc5185e003879e8c2b1d7c83e42a3883a0fba012c09128060884012419585460652004d32f001117f6151895e8bd70a8c934434385460d0a0a3c2a3028d0096151802484f70a8c13d43fb87f600222f3c2a30d4d027e151809e8bcb287c00445e1a7f200222efc91700110a5614a80088b3b1674004405980b200222e9c8ab0011173e15193588b8f17840044545854615122ddc82d001116de15192d88b571bec00445a585463a9a2cac2a31a2d164615193b284270a8c109458f8546546a2c4c2a318bd155e15194888aab0a8c4e14551854626fa24bc2a3092d153615196d4877f0efc00445498546272229dc557001114e61518e068a6b0a8c9f7453385465a9a298cf45001114b615186f88a3b1f14004451b8546534a28ac6ff0011143e15196e28a13594c004450185465912279c2a32b31139e151954289af0a8ca8244d38546) (q (ReplayFast.packedGroup 6 0x61c0c0874f0022019c0b4838f045a18ac3a483be82d301641e740ef89e20d3c09c81810e9e0124008800700b20f24077800b00c21e7c80681690af903be278834f02720f240248237030e1b2c363803b011a00e436684450022001c02c80b904b259ac263879f029a052c0c083c90022001c39d85b10ca203bc4214139811a13c4003805904420f4201dc08d09e20d3c01e8183133a00e409c84f1069e060c046874f087e1114168803b0e4a08ac7e280390d72094c278874f05a2016448187d925560f441b8911f05c6086a115c74f21bd00ee01d90a51eb643740538379120500ee1298183007a1a6c02c822b0076552c7d78f6b115e13443ed422b8d721f643f092ab103e26d436984d107a24f6c1b889b11fdd04e63a780390d360b4411590ed1efe45a4856824102721f64aa5408d89e20d3c1de822b011a08e412782d105a601641fc424f877a093a115c74f0e4a45b2046c0390d360ef4222843f069e02342d688af04561f7c3de874f02020b448768f7f014e00d405d408d80721b34046873a87f34dec28a43bd877a1d3c0468fc4877b00e412981010e9e1a6c168800700b200d4aa587df0f7a02ec053879f223d0e763cf871c86f34b343f3426ba19a21647d4422b8076552c7bb4039869e01241698059007208ac1ce874f04d50be617c958284d709ac11c8e8522c20de4743825107f23c7c0c283d6873b00e4115874f073a481c3989216873b00e4115874f1f7a45841689115024256549098725242d09ae1ab9188849f1d3c8b642238c5e1d24315925508e2088c1ce422b80221b141df85b90e5a0d3c02482d300b21d3c38e8e9104d60fe4111c18707ad00e61a7804905a20b4c02c80390e461cb4111824f0e9e08aa066d1b1019a3e52115c0070e3a437c115921d030609cc1778c5318a2079458b424f84461cb41a782d300b208ec1278239131a4dec860422384460e66396834f05a6016411c839926f62632111c72d0e460d3c22282d121de42bc8b5916d02724b143ec803b22a900e61de834f088a0b4411191231ef643a41ab9161225e4b148a786a10a4a00e4169857f80b215fa111c3bd069e11141698059044642cc7ac835721ae42f496290cf019a15fe11c937b10c1088e1de834f087e1114168823b0b920484066857f05c60cd43fe87f924ea4a1411140cd82421494066803a8b9308ec1a7844505a23d9c7de92c51f5652943ec81391f761c947df43bd8b920ef47d987311f7d1726397872d22ba435439687230e5e0d3c22282d10476483c9069113258a04e48fd87d929490ef637e83bd2c82455a1dec3bd21a61cc486c43bd85a208ec1de9209222e1c9c053811d2a8e48521dec7310e4a443c8f99204871b136434c8cb286cb046405d434f8e9e0d3a084c11502123a52087c10f0c3d049e79681271e550d3e02c82d3000e1e7ca674319956e2b442258a9c85eb026c1e98511086200945ef42a5aaf2487a147c8fb0f1e0a3c1a7427f87062af2115d21d223e3f1486f82f51e51088e96e954a84430e241c6935e80bb053412c805d077907ce3a296de8093111402440cda91e000a024c0cd087e004402487190e861c9c392872303e60b84169920921223edc8ae82530b91012611080cd05a201241c18381062d0126066804900b208ac02c80cd04461d0c02480070f3e47dc05c830e84570fc423742238442033421f82d1002201641df88fb1d9a08ac11183ce8443033421f926b019a07cc16982a50e621c9418c813b04420d4491083f10455088611082d1054a1c9416981f30e620c6406680592b3602e413f4319a11e408c1b291b284ff563c008813b007a09fc01342a5844203340f982d105a60044b038e91241e04ec01e87272b1e009c05c96df04ff1d1c2dc92d5143202c418d83910631088606681f304421cbc396920f04d310fc9354221800e01643cf82d304fe336c02c804903e602e42e340cd8baa033439882d30e9e533a066c2210baa1cbc02481f305a20b4c02c80b9019a1894152961304d10a9639882a48c4b060c3a78a22819b02e42ea872700920b4400380590c4a563c339855f02560c6c066846e8ce700f4ae48f5e8c4b08842ea873105a611a405c872f00920b44169805904d2584c1eb426980b211bc18790511dbe3dd487391451d3621ea110c5d50e621cbc02482d105a6016405c82690c4a09e411086518e9e15da312c05905a60b4402485d5017209a439881f3054b1d3c7ab85c684d31cbc393958f04d20a943988468854b00f496481832b9109a600382a5030609a418c812b0abd0a9611c8cdf061e11bc84182a5023a565487d903f06ae43ca2eac74f0ba9177608e95948bab07cc00380590f3e483a2e4c11d066a1ff493a8903240d171e34485c7004a31f44d38c688b8f2ecc4d38bac8aff532c886457d817215de187846f23ed039e12f8ba880930124169800700b2039c39787310172580cb8e834b25aa04f43c7947f194e20bc07985b12c6215dc1e696068aef0f4413b40e7809207cc04680b92c065c74907408d800e01643cf404980b2185c2bb80f301ce1bb41698059088e012404680b90cb6580c1e888391cea15f2046c0e701da00440af960304b24aa40c7818d011a1c02024c0f301ce1bb4076865b002217542ee96152c0615f41e8818904b21824954970900921c022bec9d90e3a) (ReplayFast.packedGroup 6 0x16bc9c885d902e2001c0b696eb039611dc1208bfb182a30b471184152382339423881bf184d090600381cb018208ac2d7816d02e25bac120864b08ee10540eb8b9d170e33942568b970ada4702120c1d716d908ae06081cb08ee19749cb807b045610d47c688768457072cb1393968183072c23b81712dda4e0439985970e620ddc060822b061e11bc3a78007083a4712115c6070792004421e40c1800e5bac11583a5090a085424480c08457001cb758477045611bc1e784808457181c3a7800702ae1d3c0038657083a47648ef9141239a39f429484831eda431c1238c37097d055e0ab919e8447189c7ae41cb82e20ddc003832b2cbe072c1518c1e8397243ca218479146d0706008819b103253341f0417182e20b5c1bd92ed039605c416b8ad1159e1d6474981c083970b5c0b882230396107c3bd822b29ee50b40a1837b0bde2532115c22b038205bc9cb422b839607040b88223083e28cc1bd41cb82e2088c0e08af90786107c11594f702860dec98e94731de252744538ba7039508ae82c81c1845616eca1792ed038205c45288377206508aea1782d725da07040b88a5314a2107c8be94f70286510c1bd41c182e250bc16b8a4482e7377c6ee890f1bb105c61bb81710dce168c324936b0e4a36a20b8c5a3000e5bb412181c102e24e04115832d083e44ec0b982410af64e2c60b4241985228cc611417384822c2a0b8c1c125da090c60185a32dda4bb4582860318164e046028bff0b66191426093bd02e605c451b41c18b465bb49768243049e1dec3ac81db03aa4e045ba8b7716e245e406584c10b66191439f93bd0e260704b4893bb0ea9093e0ed85a32dda4bb494f42438b465bb497682431812078458842438b465bb49768101272e4efa120c57b160d08be0d2850f29b108ae222822b25120b7a116c53b25121472115c4450a7d088e003929d0b55088685a8b1c843f100c88141cb86f6285c9008ac28253072c7bf81291f69072e08f811d22b5043e02b81e882131ca433440e7821e4a940738108837306e46ad413d827a159a084c1091d49071e10382de83732f7c03d8924824f01c460d410f821e049a0c1d35b037105a663b858118f104f62ec93908273013c3ee880281cf039c62c92a482433e2c1ac8f3a81cf3164a1f40cd835a05acb0181cb28661bdc50c40bd89ce04c2058c8490765023672a83571cd10126b858039144641c415d83528077460c80e8359235900e601c94c50076012402c808d0172001c17a879f23ed023601d8039017248ac0b5813c80cb421c13591ee808b0e4494d403b80b2001c3cf803b05a600e402c804907e211b41c0839104ee11c40cd865b0726271c222826900ca581c3a381af1432072c05885650dda071c39d403b8072012402c804500760fc499e403b808a004407383bf0e5a1c8c397803900920b4402c808d019a02f41e882d10e461cb402c80490072004407383bf008a1cbc04680cd017200ea05ec385068a02f2066d14b23da47d47d4839b2215023611c808d079a0e141c183451e1e02f691582f4811b08e41e78383068a00ec78740458072004407383bf0e8e1d0c3a285b90e5a1c8c397844500920b4416980592c0e3a4409d80b9035a286496a80cd08e20e4c1c881cb011a02c437683e9007a011405e40cd80720b4c396801101ce0efc3a1960700b2012405c92d5019a0cdc077c2f523ed0336169872d0072004407383bf0e86581c02c82d1009211143978723241e45b421f800704721b8409c88af019a12241788c6c81cf1cb401c843f00920b4c02c86810db61d3405c8065adbe0d34b0383d7070247dc01dd38905e900e601d806502d21b1c391872505a600e407787270092111c3908547069e11140c1871d258a425c7aa90912116048426c80370d32087a032c059000e0b4c0248039007603bc0c1834f087e111c11c806501ce088417c839c84433b0c12e8ebc80cb08e400886c52aee55fcace92b500ce01941e5874f044505a600380590f3e0b4c1688169007241220b4c03905a6088484f82d3007208847a8834f088a427496280ef05a21cc4396908d02d2424a110c03905a6001c02c82210f3e3d52110c5dd01dd087e292840683070e9401c834f02861bf4207836f100e229c3c44169871a0484820954d211103be01c82d3000e01643cf905e807700ec16982d1007203bc09cc72d0e463d54824905f0bba427a077c03b073200ec39687230072111416882d31eaa412484f898d023a029c3f395250fe6422c3de8037017500ee169803b01de08f201dc03900760b4c7a69057023a0b448219595212e1c9484940ef85a615fc1a7408da0e640d47aa904920be427c08e82432b2900ee01d83710d9a00e41a782d105a6001c02c808d0272060c43080ee8273016404683d7047200ec1b8803905a20b4c00380ef8f3e40d47aa904920be1ae4171811d24ca086a046c03b0d9a00e4169800700b208f413b808d01de058c1d940ef869e00441cf82850ec60efa01dc74f0075023602c879f20e500ee003805905a60d3c366839d079e0f440c1827880730b4c02c80390d9a13c401d808d04f20f3c1b8808d007200ec3a7869b000e01643cf90df0d72087c794408d811a13c43a7803900920b44003805901de04e4117956907121e7c8b6911f243a094c1748a70827303bc278834f0272))))) (q (q (q (ReplayFast.packedGroup 6 0x1bc528410d821a0c7c528410d88ee197400f810d02264e24aef842d06f6059c3cf8b5f1581044e0ef831f14d504361bd865d063e241c19140e9875e599200fc0e9084a03a4086801f02a2291405c8113159d0546086801f03ca056200fc01f02a203a4086831f038a577c53541c5821a103c00f864125860c7c559401f82a203a4212810d081e297caef9389155210b400f4151821a103c70188a901462284969810d01d2109401286410ef6001c2078acf0f3e17ec3ac93cb2a56347c38985710d9a1cea074c10d081e194c07481510efe0b9c22681971ec2190411a88a111521f3496980a327321e5c2e885c50b961c4c0e2952b10b6031c2a785710a0615ac55642e781d20b9c17c8a41021a0794554805902262aca17cc0e905ce296c0a8810d271210b454f8ab285cf0544207933b1ec222c4308926d046b103ca35415182a2290c11a82e714b908d60748aa708a608d2173d389085a08d60748aa7021a103c00f4155916249b47014151821a05bc0f28ab702aa0162074c0e902a22adc086831f158103a60a8810d046a0b9c3ac80e885cf04340f28ace846b0544003879f085600e4086864102b2058c1bd874f0be21dbc4d3921b115215c442785bd0956148c11a922b085a2a7c29f8ae2846b04340038877153e48b20acc10d14a20c7c522415182a20dea0aac10d1486044c5604151821a4c1c20785f121d6285c45088a725a6217c0a8815502b21134497415994ba2a6c97a8ac082ab10b40aa844d14862b042ac890914e9055651c8a6b0ab2242452a4151821a1d3c2078a1711424b4c40a877b12da4c1c02c939b158229ac0cb83f528622a8c22e89d0821b001c207810d06f6285c45092d302a22afc215933b15624c1c534967f15e905461bd8007084a2b342c48907174e2ac2086c00700b202e455f8acd086a103ca118af4811b065cba480cf1089006e472815111aa23ac086801b011a193c2da84a306f618f40aa83c702b24c2c4674159832e1dfc9d1967e82ab02341bd88eb0bf6006c25088cb02b2114c40d888f133d054600d81df0119043600d808d03b222ea00dc08d003623540868151119e23ac0aa88dd117e1284251938912de577cbca842d018e232c30a88c682a3006c46a808d0c82054445d823511d6006c46a815511ba22fc25084a312de031c2ae8715118e0decb018907119508d641e926d25d5054600d815111a9006e45f88e5011a17ec11a801b11d508d604693071196066c32785b5094229ec45d8871111e48c20aac8eb011a23942fd88bf033616d42508155118e03cc4b781d31176232c1ee9367119d0556472808d0bf622fc00d831f11a9006e04685b509424c1c465801b02aa22ea00dd30711964bf400d88ce82ab0554327875f08a250948fc415183ca0232086c1e51175023647288e1011a0ddc45f408d811a037c46a408d91c201bc472404985ce152c086804d1ed21fca007c00f0dde01640a8842507aa173c2f584430a9a1abc35185950092124c88194cf00b20034212848d092e124c057801d002a001c0d792630052053c4c780172f3e2bbc11a8b4d128223b2024c00f02a2109402c86ef0886165435784910bd60f54024837f1a2202348818a1882a301640a8800f0dde1aac2214151801e1bbc17c8058801f003c02c822f0362003e02c84250bd6054435789f30e9e135c227800f00520d446a6834704a60aa489383592265094e1cd8f9282a30164129815087373ce41ac8f8887331a2c2214393a2760b1482a42f785ee04ecb854391a9563f121c7c2b91e910e265518ab315f22bd45758ad715c5095e3a7825682ef390ca4f8389071e078c0bb8a6d1a2a29621c7cb1308962bfa1c4c44d2b6d0e1645480a32a550e06042825886a7192c1a983a086f3193417d8353a9ce067c14c434fa546083a1a6c03d04a90cde326822a85471abc021820e80df1e74003849d0e9e00a4b2c879d02e24f244c8851f2ede4be4151806f066d03f6772807185963a52037c571005201643b88f2900e201bc6438b1f01fa2c8219bc2a327921e7401492f90a3e192c1bb874f074a596402c8007069a3c0c20d94e7066d0d3624c842d1762321cb3281d517110cde5f881d516c50a8e0b8879d2cb200a43a793c906ee264428f837b066e4be415186cf1e5201cc52542a380b205c43ce96590e9e4f241bb851f00524be41bd8337069a0e941518adc869b0d343818ad2869b1c0c52480731e510cde32e8a7900f62952196c6ef05f31abc22140f5a28603d47c042e98a1e06c216fc72f02d90b4e4e385ec85a302bc2db42c7ae4e090a158c0310c390aae213805884f709ec01c42a7886a0a9a151c6451395087e3a3821e850b17f416640eb81d60fea135c54500b109a6158801884a714e401c424f8a6a0162121d4d905a909061c39478845709540db41cb802222520dfc2ab0a15060e12392c682072134342884d106e211c97f84ad0c8614bc081901e81830304987837719524e5c060864b0cc64c3c1bb8ca902e219743ac818324720f0c0eb8a6314c258641bd418383b603041bb8ca902e2060c0f08b03207a2c220c1c0c1261e192c331841d1952192c00391430306048c7824183a28606840c180571fc105b616382de81830eac1bb80c102e208ac0b681bf088210d47ff8b031f4a2fdc3ac83c30f2506fe0e596270456) (ReplayFast.packedGroup 6 0x11d425481450a02008c248801d2dc2161c0a7801705fe071413281290e5614ca0fec6170926123c02c827b05b2008c3a781fc85b309ec16c82e78c2e124c02c800f0e9e0aca16cc61700b2095c248827b024a06bc24982d90a860dd415942d98c2e095c13d849300b21cc42a693c5015e0dd49d48a2306d204740e2427b824a185c02c88892dbe4b54343930704ae0a7c0a080af001e1cc49d4812903890496092861709260164047874f02a2016410fc26902fd023e09286170926016412b814100b2023c93583f70b29023e04780588067185c24987310e4a00cc688800f00b2095c10f83f70c9a271c16c8556824b185c24987310e4a00cc007825710524dc2019c00f0a32016413d874f2542003401f813505ce00cc212854c806704947508ee700663ad2173ce9705cd0496092817b02250c7601f92a0861f271c1c9430d8d6652c4005868104650b4e16983a285e34d546f242e78e9e044c502837a85bb13340d442d58e3e54a215ec70318390a162158038827f04fc150428381462022134c3f7050909361948c0483e74ebc01280cdaae22eb205ac0a501a1017602e817708d1017605c824d2dbe1d1c4e381f30276222496a81af035a01640bb8011000e103c748863904a60a04a1980cd016a017466d8c8f0d123cfc17c81e507da0e04afc405d8022518c0c2805c84a700e400c424d82ee581c965817713b1090634e852b03731c1493e800282ef185c0bb80590926109439681b904d20acc692808f09221a942eb9421143106e6396849300b205dc3a7859102a105de965861700b210943968177050a05020bbc6170e5a123c212849300b24b2c0038269195e1644959847b03164c1c4ad87330e5204d41a18177037107ee12a81b283730bc48f491f1221221cc7d341b58482503a03ac02b00e90606015836482a30cf412982c302a244ca0bfc74f028b051419f408f811e0d7a0b9d43d16e505960ab816185861d3c90d41578e9e3f12047c08f1fea138c7a082c306b23cca047c2bb057a3e441ab808e82a3401c1ac9126828b1d3c0a28d3f0e9e35120a2c2a91a81042e1738025038903ee131865480d301a460040c98c96001c32b8509036e18c431b80ab2546001c32581b7050609542d794da81570b54905816c8137026c1e984310a2206e2010cca92dda181c32580070b5e05c439987310b2e02ac01080fb0a2e20740a6874f02a2539c0db81650c6e067c57d850118960bfc0bf82dd00b60324085914123b23f7c86392d71f4103260ab913301923f62085c355090a449c0648fd481f7001c65496ed0e620692064c111011502ae0fb81fb015500860b8800727025bacb76859719521cc4399872b0b5e0ddc303864b0cae19740c0842d01920b843a780fb103a050c0a5898f1e463b9c7818f271e263c7c72282c102161adc243964709aa1374045935721ee0444756830d00be3b3c3ab82470042069a07dc06b030210b40b8800727025bacb768ca90e6616bc303874f028a06340a180fb021605cc26f816122c105ce0b0915282174e0420e817281f705c49c0874f000e5bacb768ca90e6616bc8a091cd23b2048c26f808b01822b72064c18102e2001c9c096eb2dda165c65487330b5e0ddc07d95a10e9e0cdc0da824d061e032408591d90562431a187cfd11f963fac09182b0849b03ec12641818c96001ca738180849b3c0c0648eac836b03ec7f380c9239906060c0874f2dda16bc1bb839f103a050c0a5898f036a398c0918e44836b5bb41bb830f079205c49c0874f074a165c65487330c0e001c32b865d1eda06d49ab93af225628dc12684191b4d06d632b96ed0b2e4e042d78377061e181c7b683c9073e1d3c654872b000e03040da80fb062e4ae41c3831d08662ca41978bb8863b41b46e941b582160c74208809a83035bb42d780070e9e20740a5898f1e1a45248e281618246121c04541458c96001c0b18161030206d40d08255028a4a8c1ad4393843e18e219bc00706b90c666d281dd17dd0b6e1c98f788117022c32e82db02e240da16dc37701150886b7b833681170b9c0d88acf06f6050c98e86d71122022c089855f24622aa45d3960315a20c64487408b82864c7477888a70dae224456692bf0bf64b8caed8ab71552022c16d8ac70c36513453b890915a1022e98e8ef1114e108450b8ad0806700cc79386eb1dad01ce33b829e80db0884060808b00e62b740368b88873f21dc72c91a080e7022c822807302250e76649858119190e6e9ba9290849b4764781824d218d0dfe0f3837d83ca04321a8c1db03ce2ed21a3c347076e0eec1d38c64868f0ea464083ad18b50c8e62e85851cdd0be66408c83175e0e5463442e7803e2b420e2c01f14d90566003801f15ed055600f8a8082a3001c0b640c9883a0322089ca5302a2291402c842102a2291402c801f022605643818a4902e2293c0aa8459038905560a88a4500b205643818a4902e2293c521815502a2291499d8a41260e2944b3f8a3882b30544522801f02261e2445092d305ce290c99d8a4108ba0562173c11302a2291422c8151148a007c0acc159149e0716528837d26c105660a881591489044e5298113148a054608680c1149d044e0a88113149d056602c801f02e21e74524800f0e0647820a8c059084229445298a3f1c06228496990c925ea29049838a388227)) (q (ReplayFast.packedGroup 6 0xaa401c80a704da006411c8caf002e001c07a921125ae1ae47f6814105121f9c337921901861464085892b025615842d884d10da621e440f92ab100204fa0a0c7f1250a1e943fc813f84360e9c19940c38d72030c19981a70ffa0eb40d5824a81870eec1d380c30495042e01c8caf002e1464aa4873c81eb03bc17182a904da00641328239195e005c0768a6f0fe21fd494287a50f521fe419983a7043619b407992ce81df0aa401c826d0032099411c8caf002e436486d86970dd203b407987050f52200407740f38dd20adc28c852725165524268920921aa060c8ae40ef823a122419d40ed995e0adc00b823904ca03b48aa91fd21a21a5c53782e30fe24a140d587f904960eec19940ed856e1ba434e927e8033003400b913522020aa401c8019237600fc65791b701da4aec9538675236221cc17182e12b064302076d1bb0d2e1ba411c826521821ae40c181bf09a21464945963a816700e400680172436447c7e292030dd204741204065801a05fa02ecfc500770aa48b6402986da07441848ce2801b00a405c800c806b00dc258882b0175007601a82a4801b1d3c02e8029059a005c006803b035e0074b03403b807602cc09f401d835e03b434382a1003a0d2cb9f8b1500c903b60148059002e23ec14780ee807703d4a19830e801b005c01482cd0e9e3a3402e803900b2533c38e8e91035a06bc3e5800d003a02bca6681c1131e00ec7ab921b1f8a42847f883c909ca171a032c029059a016400b847105ea47dc93d970680bb1d3c02e8029059a00e402c801700ca03b41b88e8d22da486c850869f01e60db418187350e72487486f8571047e08ec79482730b8d03ce00b80291f8a0b3485080350072486c34f8e9122da01647f89499014a042c05d87bb24ea552c11c8f5704760f5c0c4809321be162c7b640ed80ba01943a7802900b2005c2bb4065805201640cd806503a625bc1e840658cb600a4148803900b2004400b8007060e0db4076830301e64e2439a83d707a21b7c37086db079605ac30584cf05a5017601482cd00ba050401482cd007201641408017081e1cd41b68305047a09dc82781f305f246b41dd8064828300a41668039002e0c2402e873481eb005c74840298e9e00a407a842a805300a4212874f0a9a0034af9801722da428400b82bb1f8900a621280170e9e00a4246814108ba0c241f782b302a2164439a41418996084c1594029802e126c21281410052117a07ac0f5059a05144f98154828b05141fe937082ab005c0b2916c828b03d4166832d002e3f1407a82cd002e05848b640f5802e02e41c8916c819706c498281b6811f139c82d408582ca03d2033c037014e0a2c29589ae8077005c235843723ed00ce00b803a803f007c78491e509be47aa00fc01f1e0e13848f3401f89b6080a00ac79f001f016400a801f001e008e01f851a801f007c02c8017001e06c4047842122820b0c7d0401f802e003c0b64015802e003c0b6801500b2152400b81b0802b005c1558023002e125400a801f025a04d4057824f0cee1ccc02c827d069d007e0338aef002e016400780330226062c2c8801e80673ae40bd80330109019e02c802300ce14b400f8017092a02bc273855508b61cccb794067802e1254011830715de01640078eb9003e1aa4065803300ce044a019c17b00e200cc092c2bf1d3d01c616080708197007c00b849500b2008c1838aef001e3ae43548067022605ec042c9591d31019e254818a803f005400b8495085a008c140805904fa092400f830708ba118422c8aef14ea29545408a730836065c637933a803f016400b8194802b016400b80150d52099c1a740158046005c24a830100b20de40118017092a0c0402c83530046005c24a800f04d61cdc0118017092a032c577812d00b2003c75c83010a5a09ac092814508b60054127867f046e019c2b785b10712021400f401580b2005400682370cea113a0a2c2990d064c8a092c023002e1254180805908ae084a065c0590aaa115c259408f80b2134c21091de80673b940bd91308047005c0d2800f802e003c02c81b105f619340d086310c5a18dc2ab822e803f044c1da967b2941005e30b8059003e1d3c0118017024a27cc0218425028a533428040238046185c00f874f0926123c047803300b21d3c10f8150811f01643a789f3028a09a402c854913e61d3c00384250426227c21c91f122920b0c7d3401f8c2e008c0de8007081e095c140801f011e032ca3d8425293e0e54adc40cb8366185c12b805902ee02f421285a705ce04ec93d8140817b02f439b401f8c2e06cc01182570926123c0aa872b084a01642b8801f03ba001c20780cb1c7e373c2268320819707742b88281037a032c1ca877b172616342cf8dc31b62130411285ff1eca31c44868d2704623592065c281037a01643338dd10b1a167ca808e351c3236640658225032232843a7855124de5b1c7f1401f802e007c0ac8af9084a19042fd8ac3070a08d20aac61700b206cc12b8493091e05dc39b86f5084a05542c782e703220fba0d9c61704ae124c0bb800f0e621c1c0d98155802e0164212864d09220a7c29e800d06ea4ec45a180970252055400f910515f106ce30b82571052003c3838059084a193414f94cd0365008e30b8425024a185c249848f00b200440d681af03fa1d3c4f980430a92) (q (ReplayFast.packedGroup 6 0x1947ee812b1f3e069405e838d23a5019600286990202014c17689b513321c2c3f484770f863e7c02080b480ab00140b68005218a00bc6578f00805f00140178245227d00be0028035007600bc02a84d100ca472c945816c80cb001408082b109b6475c02e91d2805f0014018802f00c90156002804f006a040403b87b5103e01548eb82b1132e01968e592a720f50156002810123c2001439491dd027244fa01ac005006a05b2024c483238500d60028101006a0124780806723ae015413180652189019e00280491e0200d40d28f9f227e08e401d81010dc2099c94590c5239601748e9812f09b6139c98891dd13521eba02ec0050e66478202ac00500923c0401a81a5227e00ec366827d00ba3f7409785ad23c24a2c047805480bb139c25985510e6e2e9c2cd911c8093001401a81a5227e0404132827104da43148eb804913323f74273812b0e6d01260028214806b00140d28f9f227e016401a8f0104ca09c413690c523ae4b5c7ee8965042a012201ac0050412071c7cf913f047200ec080806706761ff40d587b1013e467402e91d7006a478202ec05d00f20f0436a409f800a08e4137826323ae431402e931080cf00140e3913f00760404033919d04de098c8eb90c50562472ca2c928a80cf0014104823907720eec8f0803523ae01747f44065800a475c15892b32395017600284d109be12e48e54055a3961e0c8ee4049800a44fc080823906761ff40d581c7007651642e991cb00921ccc395812b23ae477478084df24a501260028f9f23a604d429282711baa13648eb403b800a00ec0b64045800a0ab201dc005013e14ec02386b5257600ec04a822c8077001428c8101013e3e7c06d913f00061eec3d892370a76011c35a92bb047206942d391d323c23c04a228035223a475c86284e1262100e6002824504be43149c991d6806b001411c872904de099c8ee919d218a2694177804f074e0862019c00508ee0f4489b4025800a41dc00282db05720afc7a5401d9b4a5a8c6cf4019800a05b200bc0052e15003600292a2800f06c4002c74f0032001402c800d002e00ec88f40058032001c0198039003a050c02e8005001a005c20780251db23ca405f80a711120dd47778f15015a3ba434e811d093e019c01a83e72ea1009608b80f3004a007400b8655254e02cc8b6402581e608e43a7800d002e447c8b6802501ea46fc3de84890ffe0cea019c039000a005c792803322cd00e602e82848067007400680170232001c02189f300ca446c90d837501ea19548ff87bb0f6e08e43d287b1250a00cc86d80fb04ce46ec908817b09be01e2019c04f05c619c410e401d803a03cc003874f004b00e4002800d002e447c7948fc522da486c05380f50f6e4a142a58a6f0fce3fc486f92992439007602e842b000e00e400e800d002e011402a8121018603b405c8119004a00cc1ac90f9014e03d43db928514de1f9c85b89f7232100ce05c8039001a005c800900f027e02a413386c507c60e5c019402584b600e4061800d002e01241ac9001004a3f1a024c00d002e43e47eb80258dd20124012833080ab007402280550d5249aa02ac039000a003400b902b223e3ca48b68fc5243605e405380f504b61eec3db87b1250a242c53787e71fe2437c4fb921c808b00e402e8005001a005c022902b1d1e447c7948e8b22da3f1490b921b06b2029c07a826123261edc02a87ef250a437c7f8958b105e0b948fb4045ad1a005c09080450173001400b80ef1d6d011605c80ed04ba00e4061869702320112076c01720120d6489440c3802e0c92022c00d002e030c1ac9001008a4022061c00d002e43e489480458dd2011408540b9802e02e48124045814e00ac05d87b7250a562c17087bb0f62146429580450072001400b813f04fa4a9c0764045802e0c34103804502f203b403c84d10d6101164b89020803b0174002800d002e46fc77c91011ce639dc079803923761ba47ca80a7003a44d406180f501521edc3df87bd250a1ea43ff8a6f0a961f9cac590c11fb646f417082e5062227dc8d68239236e011434b917706761c141f283e703da191c29094e2803b005c01c91bb20e61a7c4ec800d22023e5405380051df249ac08b86a503e2007209fd00920523fec37480f5251a54fa085d43701eb029c0c040f3885601763a7805c81df001400b8ef906b23bba076c01723620d648c240b9802e46dc1ac918a80bb003400b911f00ba02e2054c0a7005626ac145404981520122061cf951df2046489a40bf800a003400b8ed9056e3c9202ac6970dd2097417186b9028206fcac582870a0e0664323904a800b001400cc01702ad001e0068017055e094a002c005001a094c002800d002e0aba002c03f000a1acc0328039002e486c002803f0d66005c8b68007007e019400292bb0d2a047400c852b002e0014953803f0d66480a00cc6e90371001e01f80050d66003400b911e800b00fc0328039195e01ac0068017047209b41328019000e445c72d8e5d223643bc85386970d720474244833b0ffa1fec0d587a50f721b4436983ad0ed61da49c78001000a015426180bf10a6149c295875c800f09b400c8265047200fc0328039195e005c0039163215e459c35c86e901da1a5c07987051106221444392ab03561ef436883ad271e000493c4065a5420192003c0ef05c6) (ReplayFast.packedGroup 6 0x10b4a60966513c2050c2ba9405144106966c181671af9068e1bb80c1182d06660cc8e0b03460ddc60741a3801e375c0cc8e0b0042075c5c04199801e068c6d68dd70332303c7068ba71c1235ec1d7804f2981068e0cc8c0f1c1a003c6eb80451c1237fcb078e0e8333003c0ef8dd680b31cb439780588323137c06240bb8322428202dd0d909be434202cc0bb00b2136c02d419581f6003401d4193801a08420c8c3672055062e09a87270069062600782f10b06154a0c1c00f0832368a0adc15b019106060ae813482ff003c1e7409d85860b2c00c800709a602720bdc67d073105e6090856682ef189c31b80a881d7003c2af4013829a052c07580132d8609620aac155020d00160028efc81970014065416d800a2d7a055c0050155059600282f682c30014115415d800a0b7a0acc00506b9055e002822e82ab00141114151800a47220a3c00505d1051600281468283001427e413f800a591a09cc0050cd504de00281948133001404c4121800a4a7208fc0050bcd047600285e4823700142ef4119800a1672088c0051f35042e00281cc820f0014a7340fb800a0b1a07ac0050a6103ce00284ae81df00148ca40ed800a120206dc0051f05034e00294ba81a30014a2d40cd800a0812062c0051f39030e00291cc817f00147cc40bd800a465a05dc005239d02e60028efa816b001489c40b3800a41d2056c0051d7d02a600281b6814f001420440a5800a44f204fc005233502760029140811f00148cf4085800a44ea03cc0051d3101de002919880df00147b94067800a3b72032c005081901760028ed280b700148ea4059800a3c12029c00523c5013615f82c30001003e0078005082e0162024d3af1692033201dc005048500e600282fa806f00141104031800a3992017c6ef088500b60028171005a1e7403793830a3e573cb758ae315b60dec20980a1136500b6010811306ee022c0609058805700140d881b70c465dea00dc0050109000e00285d315cd00060008003005603040178477003500ae0028003000200bc045879d23c1008e1bb8a6a803700841bb90590225000e00291e1001e00143cf91e08003001489f801b000a000c89f800123ba00d418593091e01006e0888fdc800700147cf811f23a5000600280230002000c8e9801b00321c4c01787370e7213cc1338f01094e3e7ca09811b2395008e002801b218a44fc011802b1e020ce40248005005a000c862913f0046006c0158f01067211dc00087131cf239ec0188035800a0692018c0af060e064c39c864b0f3d00b600290c50046000c8e9801b1fba014c0528f9e8057000c00080190e2613cc39b4023800a44fc00192f68003001400191d31f3e047c002800100464312000c0051f3e006c89f82ef066a1ff43fd87a50f724bc400089948047001402c80030e26069402e87368007001401180031e0244fc2b8801b003200bc0918037007200ac53b8a7d0906077c0f291c314aa044c4b7904706f643142f8863d27d600d4433802d00622172015c005003615c40018023006e00e4780913f024600aa01cc0051e0244fc091802f233a08540bd8acd0226062c0a1837b257e2b3a01bc00500063c0489f8123004600bc01b919d02f600840894037800a000c780913f0246008c00d802f006e29dc010811303ae0ddc52a4037800a000c780913f0246006c015c01904de098c8eb90c505de200c15892ab23961fe402386b5089e0cd2011c0050045000e00280030047003c8f04003800a06940028019004600dc8628003000a00aa01bc00500323e7c01f913f003600bc73c8e7b04ca016c0628f1d09ea182426884ef23ae472c34c9565103e20044db8fdd03d205740324003800a008c7cf913f00721f943dc80371fba041c0528002806f00140118f9f00724aac3fc913f05de467400d803708fe470a01bc005227e00bc01b4039800a44fc17786bb233a006c01783732ac6470c7ee8037860e085408e8a9c804700148ef80230031000e00280190176000c01b85192a92472a00dc005227e006400d8f010072467412e803a8073001400c801b1e0200ae46891de8037001401c8fdd227e3e7c08381a505e608e400c804d04b6097c122802b233a475c86286a90d8a23bc46f820d000a405c8e182390bc600e47ee8f9f014a0064017805900ce0a3400d83830629006e00291c3005e006c8bd81f5026e1e843e080d1037a0e7a033c00504fe0e6c0e8839e8073001411c80671e0244fc01c81a480cf0064002802f047200fcb5d8057013a182473c8e7b227e06940f4815d00ca4314123803a80cb0c0c364405d805e022c002913f042a120c47791c280ab0084050405380a60bf4069404f800a597a01dccaf23ad00d6122804f05de1f22017c03b00ba04bc02e803b005e00d418880550e6d01760028065239600ec7808035020216bc2d6805d23c2475c39584df0d3244fc8ee825f1912559443f87b3001e4d7403c4065800a019202ac005034a4e4c097403b800a00bc01a805b02da00fc01d94c9046500ee002802f03f2019c01a85ad00b605b485181a3007601548e5812b1fba478400781a5227e0c048e18483038643da033c00500ce1cdc657816c80cf0014017805b006a55a418281a4805f001401791cb00cb00d4953816c80ab0014aa4816c805f00148628055000a475c0178f01227e)))) (q (q (ReplayFast.packedGroup 6 0x441d08073033a002c0ad80cb0c620684325863706ee067c01080070816008c01d865701562bbc1838e9b01e20064073805f0c0a1984222804900820444093847d04e1039e2ed87310cc9032e00680210c96032a039c1a1033e001c08f800d0546083c0398034819300c4151801a817b0e2c0bf40a581ce032204fc599045501a632e81e500d102161a8826880ef02f403b84d9013d020604280a509b202d202cc0590101039e07381d703ca0af2073c70301162e3a064c70300d1001627d80050081022e58481df03e900b62d680408047008c0b780c9005a03aa011c08b0192039c08980210046022c558822315ed039e08681df14d9008e0458023027a022c06f80c906fe29b2064c08b0192039c0f2837f022609cc0228ae484e70dec0af837100460ebca4e94c12c32050c120804081cf03240738223920e0dea073c37715ed032606480e70116088c32e837f158605b600a816c844709cc04540e7844609dc073811284ef088c0108277156103265d38223019209de1bf8ab481932e9c0644273827a008a112c4c5008104f601680df14d2066c5d38fa3157e2bdc5ca84152845039e0f280c986ee2ac204dc6050081008e04d80230136008408981d70449026e1128af506fa2be200fc10104e1007600e813d003100763258597027a026c80580c9003a0ddc00f929500ae23dc01a401f819200741bb8597027a026c805964d00424f6c0b8928b00820ddc04d85970cba041c00f40c981ce026c09e82d50191039e00e809b027a165c02ac73709ce00d200ec055005a007404d813d0b2e1cdc38b871f006a039c2d2829d098a00849a640558b2e04c200ec37700a9003e007801c84e3003c72b4173801e05ca126c00f049909ae007834684d3003c98a4021801e0082133c00f063101a600780688117003c04540b1801e02c2071c00f01c504e6007813884cb003cb824263801e1432024c00f0091098600793e884bf003c6bb425d801e20e212dc00f2709095e0078d3684a7003c9ab424f801e48ea125c00f1f99091e0078c6c848b003c4a14243801e3f92120c00f2c6108fe0079534847b003c63f423b801e24b211ac00f13d108ce0078de88463003c6f0422f801e3002116c00f1bcd08ae0078de4844b003c5674223801e2aa2110c00f1bdd087e0078dea843b003c5ba421b801e300a10cc00f1bd908560078df68427003c6d14211801e2dda106c00f1ae1082e0078df2840b003c6fa4203801e31f20fec00f190107e60078c8283eb003c5b941f3801e2dea0f8c00f16f107b60078b5283a7003c5be41d1801e369a0e7c00f1b3d07360078b60838f003c6d241c5801e0f5a0e1c00f244d06fe007846c837b003c69741b9801e31420dbc00f1a6506ce0078d348363003c5a241af801e30220d6c00f180d06ae0078be28353003c60241a7801e2fba0bcc00f17a905a60078c0a8267003c5824115801e37f2084c00f1bf1029e0078dfa80db003c6b94055813604f42cb87370e2e04240fb80550412081c036856905ba0b22036c00f0212026c09e85970e6e1c6c0fb8055052a0824105871f0c6a144c3a7862f08e6029c1a48133025200b202ac09b0b2e01542628605254e13da02ac09b027a165c39b80550e3e032202ac00f0082026c2cb8171005a015408a806d0d9e5c3c6f380c1128501b6007802d0b2e05c4010806d254a0e740608168822b003c0168597004201b47718eab022a3c5a02ac00f00a9042604d8597027a1cdc38f871b006a581464c409b8b2e04242cb86650bb205e200fc00f08e2026c00f413d8b2e5dbc3928597024204f20d2c0390c5218c4316863703464acc01d81a10aad068e959801880db003c03640b78ab654e2013c02703520a4c05b4093812601020ccc00f2459046631a86290bc218d431485430a824a2408c4149812e010207fc579289103a6a3e80188103050439880048083003c0748041029203fc040414981d201042b180e9140201040a48c17000e0a5c0d340ff80422e240eb8377182d03a607483ab033103a60cc8041010203fc0744199801e010406080ff0f3e05b46d9414983be01060078199010237740a48bff03ba01045624149801e37640078ddd1bbe1d640cc808103462b140d28149039e2dc20d2c00f008a37540cc93d91f99068e00781990102377c6ee89db03c62dc40a483ff06464f8c01b4149801e4e242168199010218f43ac85fb0292197c6ce88692bbe217c4cf8d6a8333003c0108b71033237541bb8bff1fca37720ccc00f06ee2ffc0108b7105ae0ec2074c1df01d2305207fc08106fe02040ef80ff0356057cb3981a281ff02040f280ff170503a60f381e5174e2b6c5c38d81008a2084533875f1c0a350cba981988103003c6ed8081034a304a040c0811b6203a45d38d7e81d3003c70c8ddb0876386407481ad1c2d03a60078e17010236c46ed81af1826577c9c48d7f1c2210b407441af801e376c0d2c0df1c2d020670c8e17001e376ca768080834706940d18c13182e06ae07f8c10834b068c0cc81a5035638640d6842d087656f46bf41ada76e2e120d5c1990346069418f81a783ca2e220d2c00f0f3e4e2421681a52bbe069c0d5816702da36d20d3ce111c3236c420a96ce834b4e2421681a51afe3844074c0e91c3106969c4842d034a069c0d5c31f1c29069e3ad83af2712) (q (ReplayFast.packedGroup 6 0x8a040c0810045024e04980228163166c01140ad8b5e008a044c089004501fe03f802281570374011407d80fa008a054c0d90045028606b80228007000c011409f8be6040a046c4490119027626884b48133134425d409789a212da020c4ff0081025627b8040812313e4020408f8b260102045c4ed00810216277804081071b840204081812a010203cc6d90081014636e8040809713240204035a1fe0732015c03502de03ac0159459183a001c020811d009500d60d6841d0412081c0ff8b0f006a014403ac039088a0462028cc2b035a107460e84bd0096010404b86e1289a01440cc8201048217d40a19518809730ac0d6841d095a1d3c0614035961e30ac1038239020200aca2c809103d6307425b800700821f5c0a58059095a1ec401a80b9017e012c03a40778b520102039c091004501c60ed81d5049d01a632e824514562ff41218dd280cb04bc0114035806a07a4024402980ca00a41c78f7680cb02fc05982bb0169015e02b800480ab093411f8b9b03ae082a026c083006d010e0218055009a02d2031c099009a108c062405781fa01c4092405580860134165915080873ddc7d682c1017d00fe32e8031849e03045154029857e0b14829400380c6000a013c031065a006a001c74f0022001c0138043053600a400181be805300fc01a8011000e009c14b819b2772002c1d08ba702d600a400a873504de5b140298355232500fe0088007004e010c14d829703364ee4022800b28b25dfc0208057074205dc92d810100aa098c0df80d524be07243d58157077e089c36d876508ca00540c5803f243a45b44d28f2880ab1abc0aa8055059d009e0059459000e004414b93d900ae050c0cd80a90c760e84022801900761bf401380e90e62497c09a8ba7007a01bc14d94b5085a01a41f5824b0ef608ca013c011000e048492d803100ca51fc1318049007a009a032c03b00320044005800724b6035492f8ba701a204ec91081bb0d0206041b5405780ae018e070813100ee012202bc011000e015c09a803d053604c40398063174e066c1d0801500ca03ba039c00b026a066c1d0826d00e5015e016800703360e84008829700ee015c03c8ba729e201ca03cc04503360e8400384d12efe004414b804300f200d4a6683410052005407789a10e6901e620e805880af01dc024800b000e0114268977f24b6006401d815d0e62497c5d3805680ef001c01e812b0381015e13c8059046e121c34084eb22d9000e0058057034205dc0798297020e533431d83a126d22e9c022814300864ee41a081c105360554b39842d2be601dc20e800280ef01bc03b8135012a01040348247049608cc11582310ef602da03bc5710b5a01a2037c32b042a082c106821f15ae06da034c041296a5e0c42386d725a6219c32f80a723f201b2001c0c700d204d42b885ad0082000c19594b52f065d4471288470c32406470f4003802a000a034c0c712e20254657826d0256010404080770912097c071817306261c4c10580ff043d015e0d0817701e60a5ca6693690842001401e8057038204ec0aa82d1053a11d400c40678c120102032c17f012253c202ec1a703b2071a02dc1a100c9015ebc0800680ab173c0bd84430dde033201fc05b1da100be0fb864d001a0582015c5a7026a07dc01f8039056a4af40fb8039056a313200bc05700d2022a002c005000200ac02a802f0082005c00d809d0e66064405f402f805e04d42d6802e80ab068c002c005028e00ea00bc135005d001602e802f000a005c2d68055008200c49458058802f04bc273873a800b01740178731000a069400b405da06200be011805d024600bc011405d8222019c03c802b05760aa400080ad00ba0cb402ac5370e5e1cc402a405f8b3e010202ac59f02820102017c11700dd00ae03382c300f1005e09780550d5a00ba005c00b002e005402f401780160054003874f002e00f40ca814b021e00ac00880c92d8a5264029826b06c20d5401190a1232609d462583450949017e01580b12d89015e04f8b8e8057005c0ac81c4802f005c0bf81950056012400395bd174e017a015c01700ae01240058011000e0654057802b01ca03c412c80ea805700ac0e2406380325b9401d4057802e01240058011000e015c0a5814d032a02bc88e802b07b2008c042874f002a25040c9898c80570124003814b029a06540f48063011e028408381a10c4200ac0da80bd02a1028608d92572e55015e0e2801780ae01240038195002e017a047c13705a2006202fc55501e9005e0ca805708021d3c02f8193002d017e02b81950092002c003801100be01ce00a80ee80bf1d3c057814300be09240308259016200548df405f885a080c0fe890f03f1015e02b804900be01841358aa10161017e0248195015e015c008800704b202c202bc05701da0124008800700e6017c12c80af01f501ce74b8023026a15c40058007028600343a78ef7226641c4128823d04064afc0fe405f9d2e008c00881350ae203b4005800702860a6c0a7874f0276023c8ba91ab038605441ed8183257e071a02bce970046012406e806101da1d3c85f9133111646ac17581b8809304b4024400b8742002c32580210022001c01e825500ae017c01093810b5e028202fc1310cca1814050400b8742067c1bb800b2896008c577801d01ed012657780228017) (ReplayFast.packedGroup 6 0xe4000822f0b064fac0d44013807200640098001045e160c31f81af0bf6197c41a8866802700e400c81a9000208bc2c193eb10ce49b43b7803900020064117858303524fac43292d302d2004c216803d23f206aa009c0190476015c319801b0e3e004ca28401b8072015c3bc804b009a00640b4822f0002086c3e78713062e0c6c030813f016900660ee8000802f079c0fa40058002000c0418001001a07740994003807219741bb8021006200e4000802106ee19740388377001206bc3018003002e0ddc002809a8007192c0018664802f0ddc00e8017043603046144017802e00e40108377003a19745858b8b00f62e5a001c003003203040108377162600040f080188007000c00cc03900420ddc000801f00420ddc00e800100d2000403b801927ca0ddc01081330c02001200cc03900420ddc32e8019002e093a00cc01906ee05a200cc83f10be01dc0108377003204cc30081af04c2338200cc03900420ddc01f801783aa0002007d71702e900360f38000801307840004005807208bc00081a90c8612b404f85bc8007076c000c035007200240038143001600140018001038601cc011874f0ae200b4023841d001a1a3471384ad018500360ef87a71859002600280030036070a002c0650072000c000800b000e050c002806b010201cc2ff801701be0154990935310a21b5c58787ad11220f0c274817c800b00041dd8023008e00b42b880070286002c00180df083a016400c81ff00560dbc141952c80030004002803b000e002c0148009001a012c9b694f10e9e0594a238089029d003600280190dfa00d401480030012003a002c001000a00d40148003001200e4017874f29e209747c991b9235e14ac00b40058072003401a80290006002437e8cdd000a003e031877d0832000c79a88a111522054051800f026607b40cb8f18801f00e400185e903b215c41178919008100160bb80072936003a000c005006a000401c80270215000601c80290006000401687310032005caa48043095a0152000c0390052000c00580890102108405280010e5a0c7401280391191006e01c800b000e01cc0a681570046009c0168731012e006a014c0390042004400180090016001c0398143004601242b880b1005a00a403183c50bf2197c43386d7296e01ba014c0070152028412c4009806a01940148177001205b401ac0ad0022002c00383a1004600dc1a640298022000c01a81790016001c0a18075036201f4056801d074200dc014825480fb07640d94075807206f4010807328e206dc0d9935300cd00d601c80350466000c003814300fd00d603a8035000d01d601680418082002a01ac143006a000c03a807d00c624649a9886525a606a40ec92f503a5018e03181ac80fb00e401a800b000605340398097004602c400a874f00fa480c256821e810b15d431f85050e2a21ac2e193d680fb15cc260807d25fe219448c81ad014e1dec7b2407da03e20ec067825a80eb00d408481150c7e01d4058802d0442095c43593d280eb00d408a8003035e1154084877b03861f4c0b18221040a23fc01c822500ce0324049814d012100d601c80030cba02b400e864b004200d401f825300ea01f203fc039045e08b41f9832a80eb00e403a822f045a08c40a98759011901d644b821b00f60882032c039027200540134063807208ac03d810880b700540294039807201d2007c05b001d0026004800e80bf5e54007405dabbe003a02bc229001d0136069800e807b118c007401b80ae010c00d84df0e66018a01cc039033e19340838145023d00a6ad8803d00c90096012802909b2036a023c047009a023c026808500fe0174398808b005e041401d80af0166018402f405d809a022c042802f01320174181805e80bb00bc026807f010a017400c4099805e00ea041cb0f03b607c203fc04d0059017e13c800a80bb1cc4082404d808e1ab429b809c808f0064017c02f12e100de03f8022805f00bc01b936d000d00de02386b503ee18344b88445006e07ec0a5809900be072a01bc1f7254e25c402686b5008e017404c805f010600da03ec107001d01a610e81d50435017604c806680970a340074045974e003a020c081004500de0258040806b192c04d8664801f003c01a80c5006a003c0b7837702e20304034403583a200d432e837702e2069c03d81ce806b003c05f81e3006d003e01a800f004202fa007c0350cba003c0f3826700ba01140e7405d801e079c109804f8b064fac43386d7009e52da01ac1cd00ba02fc1bb803480bb079c00780ca806f003c0e6800300b9003e01080bf0006003c5fb803717f6001c0a192bf0ae2008a01bc00f000600840088bf7017e01f4049803717e65a5c5fd400f804202fc0ef800e815302ac024400f800e05340a18011004202fc10980cd000a02a40e7800f26a60964033804b11020242054c0070286084c01080bf007222042229344801f001c0a180bf0f4e15c400780a900c900162108004819b084c01080bf00fa024c01b9353039d032e00184668193019c049818c818b079405f4095811e089404a40bf818a071c05f81e116d502fe05f8bf91b924e242168dd1038e059c6e740c580062fe405fc67b038d02f69f1842e81230104b19809081731dfc21440b782024a4a05ac10101ed02ce08080f8804704d4011402d805a))) (q (ReplayFast.packedGroup 4 0x3b1c0f880150065001e002800f0016001c0c3818500320eec74b800080170014003803912de000c000814d0296004420280190026002c05b874f0251006601c896f029a00440a58701080a4e2421680030002389c7198d570032365c02e80b91c7d006601c80031c4e000410b8e3e802700e49ff83a512de0534008814b0e02101400780030002004ca388019065638b46a88d91042e38ea00cc03912de0534008814b080a050c06380030032361c3ad899f2906223c30792d325a238a200cc5f500060004a4b86c30b9a1d6c423901b1b19004e01c83a512de0534008814b0e02050c0079389085a000c000817f1fe6017420882a7091638a471d88230c8617d49e3400b8292002a007c0030212004c00c806727fe3ac40a48265001d006601c8003041608d4115896f000212b40038143029a052c2df8405013e0862009c3a5000e003e01c8003041617d41158643046a25bc0638001028605340a58405292e08642e085cd2cc50016002800f0002079c0028001001e076c0018c330072003c0018c310776307420e88a3010d003e00180630002077401c801910d2217c43386d7045e06a42f881af264236bc255800f2cce06aa007c03900ce08bc00981790476058c007821b010a05a2007c659012a023c112805100f24f3c1ef800e8033) (q (ReplayFast.packedGroup 3 0x1c008800f00ce002c10288ff0459004601c8010801f00e40078011801a000c00a800700020f143a789e30026219c434926d10be014c96d81f5042207cc2c186130f4d003e003800103ce001400b841900ba1d3c001801500225b140bf800f017609b4557400f800a005c20c805f00ba050c0074011800a005c20c805f00ba057c1d28363031e003e0078010802f1d3c001805a802700e400189e3000e0f14000865f0b06005a008c039000e000c00081890f4e01ba007c15f166202f2006c039001608540038001009e08ca005c00d000f002c0018007174207c400280012c0601145a58ba3064e0a9a005c003000e) (ReplayFast.packedGroup 2 0xa001c0018001041617dc0f786d71122002403696670211002600380030002082c00285a1008a001c0018062800300040f18004800f0024002c039000a001c00883c5001e17bc00080670b0a197c43292d3001a4e24216939b0072)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37790 : (runProg 6 (evenMask 217) (s37790,get4 s37790 0) p37790).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H1_R1_H1_R1_H4_R1_H2_R1_H1_R1.H1 := by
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
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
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
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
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
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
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
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z730 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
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
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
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
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1084 := (m.upC 20 1 [22, 4, 52] (by decide))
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
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1150 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1153 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1157 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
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
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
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
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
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
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1319 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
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
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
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
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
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
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1472 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1473 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1496 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1524 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1526 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1528 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1537 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1548 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1553 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1567 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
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
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1626 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1628 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1631 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1633 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1637 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1639 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1642 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1652 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1655 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1658 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1664 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1676 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1697 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1769 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1793 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1838 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1843 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1851 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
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
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1899 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1905 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1936 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1944 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1953 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1960 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1986 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1992 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z1997 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z2000 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z2003 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2008 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z2015 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2035 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2038 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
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
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2077 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2078 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2079 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2083 := (m.upC 39 1 [38, 47, 55] (by decide))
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
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2113 := (m.upC 40 0 [42, 44, 32] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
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
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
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
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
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
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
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
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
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
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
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
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3989 := (m.poolC true [7, 21] [16] 0 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4007 := (m.poolC true [7, 28] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4011 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4023 := (m.poolC true [7, 38] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4101 := (m.poolC true [11, 47] [16] 0 0 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4109 := (m.poolC true [11, 59] [16] 0 0 (by decide))
  have Z4111 := (m.poolC true [11, 59] [32] 0 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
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
  have Z4336 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4400 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4528 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4673 := (m.poolC true [41, 47] [16] 0 0 (by decide))
  have Z4674 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4675 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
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
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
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
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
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
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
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
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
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
  have Z5717 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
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
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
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
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 57] [40] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [17, 57] [40] 1 0 (by decide))
  have Z6344 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6364 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6445 := (m.poolC false [20, 63] [40] 0 0 (by decide))
  have Z6447 := (m.poolC false [20, 63] [46] 0 0 (by decide))
  have Z6452 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6520 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6526 := (m.poolC false [24, 57] [40] 1 0 (by decide))
  have Z6528 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6545 := (m.poolC false [27, 39] [40] 0 0 (by decide))
  have Z6556 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6561 := (m.poolC false [27, 57] [40] 0 0 (by decide))
  have Z6562 := (m.poolC false [27, 57] [40] 1 0 (by decide))
  have Z6565 := (m.poolC false [27, 63] [40] 0 0 (by decide))
  have Z6566 := (m.poolC false [27, 63] [40] 1 0 (by decide))
  have Z6567 := (m.poolC false [27, 63] [46] 0 0 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6622 := (m.poolC false [30, 57] [40] 1 0 (by decide))
  have Z6624 := (m.poolC false [30, 57] [46] 0 1 (by decide))
  have Z6646 := (m.poolC false [33, 57] [40] 1 0 (by decide))
  have Z6682 := (m.poolC false [51, 57] [40] 1 0 (by decide))
  have Z6684 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6709 := (m.poolC false [57, 63] [40] 0 0 (by decide))
  have Z6710 := (m.poolC false [57, 63] [40] 1 0 (by decide))
  have Z6711 := (m.poolC false [57, 63] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [57, 63] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 63] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 30, 57] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 30] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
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
  have Z7017 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 63] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 29, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 30, 57] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 20, 30] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 30, 57] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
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
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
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
  have Z7465 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [17, 30, 57] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [18, 20, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [18, 24, 30] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [18, 24, 63] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [18, 30, 57] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [20, 24, 30] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [20, 30, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [20, 54, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 24, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 30, 57] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 54, 57] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 27, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 30, 54] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 30, 57] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 33, 63] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 51, 63] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 53, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 54, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 30, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 30, 57] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [29, 30, 57] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [30, 33, 57] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [30, 53, 57] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [30, 54, 57] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [30, 54, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [30, 57, 63] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [33, 54, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [51, 54, 57] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  intro h16 h26 h58 h62 h64 h70 h78 h88 h90 h106 h120 h124 h126 h127
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u80 := (R u16 Z777 16)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have good : Claims4 f s37790 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3551,(R Z7226 u64 64),(R u1 Z3 1)⟩,⟨(R u26 Z894 26),(R Z4618 u127 127),(R Z7830 u58 58),(R u26 Z894 26)⟩,⟨Z1503,Z5269,Z1503,Z1503⟩,⟨(R u43 Z2251 43),(R Z5790 u106 106),(R u43 Z2251 43),(R u43 Z2251 43)⟩⟩,⟨⟨Z174,Z3800,Z7464,Z174⟩,⟨Z1042,(R Z4798 u127 127),Z1042,Z1042⟩,⟨(R u16 Z1631 16),(R Z5379 u124 124),(R u16 Z1631 16),(R u16 Z1631 16)⟩,⟨(R u113 Z2512 113),(R Z6624 u58 58),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z353,Z4082,(R Z7596 u64 64),Z353⟩,⟨Z1185,Z4925,Z1185,Z1185⟩,⟨Z1889,(R Z5491 u124 124),Z1889,Z1889⟩,⟨(R u62 Z2751 62),Z6852,(R u62 Z2751 62),(R u62 Z2751 62)⟩⟩,⟨⟨Z594,Z4350,(R Z7710 u58 58),Z594⟩,⟨Z1387,Z5022,Z1387,Z1387⟩,⟨Z2062,(R Z5677 u124 124),Z2062,Z2062⟩,⟨(R u109 Z3150 109),(R (R (R Z6981 u64 64) u70 70) u88 88),(R u109 Z3150 109),(R u109 Z3150 109)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3614,(R Z7277 u64 64),(R u65 Z30 65)⟩,⟨Z967,(R Z4675 u106 106),Z967,Z967⟩,⟨(R u62 (R u26 Z1537 26) 62),(R Z5291 u127 127),(R u62 (R u26 Z1537 26) 62),(R u62 (R u26 Z1537 26) 62)⟩,⟨(R u109 Z2313 109),(R Z5823 u106 106),(R u109 Z2313 109),(R u109 Z2313 109)⟩⟩,⟨⟨Z192,Z3873,(R (R Z7488 u58 58) u64 64),Z192⟩,⟨Z1094,Z4821,Z1094,Z1094⟩,⟨(R u49 (R u1 Z1694 1) 49),(R Z5411 u127 127),(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨(R u49 Z2532 49),(R (R Z6729 u58 58) u70 70),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z369,Z4194,(R Z7633 u88 88),Z369⟩,⟨Z1204,Z4945,Z1204,Z1204⟩,⟨Z1953,Z5532,Z1953,Z1953⟩,⟨(R Z2839 u127 127),(R Z6877 u64 64),(R Z2839 u127 127),(R Z2839 u127 127)⟩⟩,⟨⟨(R u109 (R u78 Z654 78) 109),Z4404,(R Z7740 u64 64),(R u109 (R u78 Z654 78) 109)⟩,⟨Z1411,(R Z5048 u124 124),Z1411,Z1411⟩,⟨Z2088,Z5710,Z2088,Z2088⟩,⟨Z3319,(R (R Z7007 u58 58) u70 70),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3684,Z7416,(R u65 Z65 65)⟩,⟨Z993,Z4739,Z993,Z993⟩,⟨Z1582,Z5319,Z1582,Z1582⟩,⟨(R u62 (R u45 Z2332 45) 62),Z6006,(R u62 (R u45 Z2332 45) 62),(R u62 (R u45 Z2332 45) 62)⟩⟩,⟨⟨(R Z271 u14 14),Z3984,(R Z7530 u64 64),(R Z271 u14 14)⟩,⟨Z1110,(R Z4856 u124 124),Z1110,Z1110⟩,⟨(R u43 Z1789 43),Z5447,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u113 Z2603 113),Z6787,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z455,(R Z4252 u127 127),(R (R Z7658 u58 58) u88 88),Z455⟩,⟨(R u26 Z1258 26),Z4967,(R u26 Z1258 26),(R u26 Z1258 26)⟩,⟨(R Z1993 u70 70),Z5554,(R Z1993 u70 70),(R Z1993 u70 70)⟩,⟨(R u113 Z2924 113),(R Z6935 u70 70),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨(R u16 Z730 16),Z4518,Z7769,(R u16 Z730 16)⟩,⟨(R u26 Z1429 26),Z5212,(R u26 Z1429 26),(R u26 Z1429 26)⟩,⟨(R Z2178 u58 58),(R Z5732 u106 106),(R Z2178 u58 58),(R Z2178 u58 58)⟩,⟨Z3384,(R (R Z7032 u58 58) u70 70),Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3739,Z7434,(R u65 Z126 65)⟩,⟨Z1009,Z4775,Z1009,Z1009⟩,⟨Z1606,(R Z5357 u106 106),Z1606,Z1606⟩,⟨Z2478,(R Z6456 u88 88),Z2478,Z2478⟩⟩,⟨⟨Z334,Z4031,(R Z7567 u88 88),Z334⟩,⟨Z1148,Z4878,Z1148,Z1148⟩,⟨Z1856,(R Z5467 u106 106),Z1856,Z1856⟩,⟨(R u120 Z2673 120),(R Z6823 u88 88),(R u120 Z2673 120),(R u120 Z2673 120)⟩⟩,⟨⟨(R u107 Z547 107),(R Z4312 u127 127),(R (R Z7680 u58 58) u88 88),(R u107 Z547 107)⟩,⟨(R u26 Z1318 26),Z5002,(R u26 Z1318 26),(R u26 Z1318 26)⟩,⟨Z2032,Z5655,Z2032,Z2032⟩,⟨(R u43 Z3019 43),(R Z6961 u70 70),(R u43 Z3019 43),(R u43 Z3019 43)⟩⟩,⟨⟨(R u16 Z794 16),Z4562,(R Z7793 u64 64),(R u16 Z794 16)⟩,⟨Z1473,Z5247,Z1473,Z1473⟩,⟨(R u107 Z2233 107),Z5761,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z3496,(R Z7144 u64 64),Z3496,Z3496⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3569,(R (R Z7237 u64 64) u88 88),(R u1 Z18 1)⟩,⟨Z922,(R Z4628 u106 106),(R Z7836 u64 64),Z922⟩,⟨Z1515,(R Z5274 u124 124),Z1515,Z1515⟩,⟨(R u107 Z2277 107),(R Z5796 u106 106),(R u107 Z2277 107),(R u107 Z2277 107)⟩⟩,⟨⟨Z179,Z3817,Z7471,Z179⟩,⟨Z1065,Z4803,Z1065,Z1065⟩,⟨(R u16 Z1642 16),Z5385,(R u16 Z1642 16),(R u16 Z1642 16)⟩,⟨(R u113 Z2516 113),(R Z6694 u58 58),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z357,(R Z4098 u106 106),(R Z7610 u58 58),Z357⟩,⟨Z1189,Z4929,Z1189,Z1189⟩,⟨(R u45 Z1905 45),(R (R Z5498 u106 106) u127 127),(R u45 Z1905 45),(R u45 Z1905 45)⟩,⟨(R u120 Z2764 120),Z6857,(R u120 Z2764 120),(R u120 Z2764 120)⟩⟩,⟨⟨Z611,(R Z4366 u127 127),(R Z7725 u58 58),Z611⟩,⟨Z1391,(R Z5028 u127 127),Z1391,Z1391⟩,⟨Z2076,(R Z5684 u124 124),Z2076,Z2076⟩,⟨(R (R u62 (R Z3180 u58 58) 62) u64 64),(R (R Z6990 u58 58) u70 70),(R (R u62 (R Z3180 u58 58) 62) u64 64),(R (R u62 (R Z3180 u58 58) 62) u64 64)⟩⟩⟩,⟨⟨⟨Z35,Z3633,(R Z7289 u64 64),Z35⟩,⟨Z979,(R (R Z4690 u106 106) u127 127),Z979,Z979⟩,⟨(R u78 Z1559 78),(R Z5297 u127 127),(R u78 Z1559 78),(R u78 Z1559 78)⟩,⟨(R u109 Z2317 109),(R Z5831 u127 127),(R u109 Z2317 109),(R u109 Z2317 109)⟩⟩,⟨⟨(R u1 Z206 1),Z3878,(R Z7502 u88 88),(R u1 Z206 1)⟩,⟨Z1098,Z4839,Z1098,Z1098⟩,⟨(R u113 (R u65 Z1723 65) 113),Z5421,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u113 Z2552 113),Z6742,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R u16 Z373 16),Z4208,(R (R Z7642 u64 64) u88 88),(R u16 Z373 16)⟩,⟨Z1212,(R Z4951 u127 127),Z1212,Z1212⟩,⟨Z1960,(R Z5539 u124 124),Z1960,Z1960⟩,⟨(R u120 Z2871 120),(R (R Z6883 u58 58) u64 64),(R u120 Z2871 120),(R u120 Z2871 120)⟩⟩,⟨⟨(R u109 Z663 109),(R Z4420 u127 127),Z7745,(R u109 Z663 109)⟩,⟨(R u26 Z1415 26),Z5194,(R u26 Z1415 26),(R u26 Z1415 26)⟩,⟨(R u120 Z2092 120),(R Z5716 u127 127),(R u120 Z2092 120),(R u120 Z2092 120)⟩,⟨Z3328,(R (R Z7015 u64 64) u70 70),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R Z87 u70 70),Z3708,(R Z7422 u64 64),(R Z87 u70 70)⟩,⟨Z997,Z4743,Z997,Z997⟩,⟨Z1586,(R Z5324 u124 124),Z1586,Z1586⟩,⟨(R u109 Z2357 109),(R (R Z6094 u58 58) u70 70),(R u109 Z2357 109),(R u109 Z2357 109)⟩⟩,⟨⟨Z308,Z3996,(R Z7538 u64 64),Z308⟩,⟨Z1114,Z4861,Z1114,Z1114⟩,⟨(R u107 Z1819 107),(R Z5453 u127 127),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u113 Z2616 113),Z6796,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u26 Z479 26),Z4260,(R (R Z7665 u58 58) u88 88),(R u26 Z479 26)⟩,⟨Z1299,(R Z4973 u106 106),Z1299,Z1299⟩,⟨Z1997,Z5561,Z1997,Z1997⟩,⟨Z2942,(R Z6939 u70 70),Z2942,Z2942⟩⟩,⟨⟨Z767,Z4526,Z7777,Z767⟩,⟨Z1447,(R Z5216 u106 106),Z1447,Z1447⟩,⟨(R u43 Z2216 43),(R Z5738 u106 106),(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨Z3437,(R Z7070 u88 88),Z3437,Z3437⟩⟩⟩,⟨⟨⟨Z139,Z3760,(R Z7443 u64 64),Z139⟩,⟨Z1023,Z4779,Z1023,Z1023⟩,⟨Z1615,Z5363,Z1615,Z1615⟩,⟨(R Z2485 u80 80),(R Z6528 u58 58),(R Z2485 u80 80),(R Z2485 u80 80)⟩⟩,⟨⟨Z341,(R Z4046 u127 127),(R Z7573 u88 88),Z341⟩,⟨Z1152,Z4884,Z1152,Z1152⟩,⟨Z1863,Z5473,Z1863,Z1863⟩,⟨(R u49 Z2688 49),(R (R Z6828 u64 64) u88 88),(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨(R u107 Z556 107),Z4324,(R (R Z7685 u58 58) u88 88),(R u107 Z556 107)⟩,⟨(R (R u26 Z1329 26) u58 58),(R Z5006 u106 106),(R (R u26 Z1329 26) u58 58),(R (R u26 Z1329 26) u58 58)⟩,⟨Z2044,(R Z5662 u127 127),Z2044,Z2044⟩,⟨Z3061,(R Z6967 u70 70),Z3061,Z3061⟩⟩,⟨⟨(R u16 (R Z798 u14 14) 16),Z4570,(R Z7801 u58 58),(R u16 (R Z798 u14 14) 16)⟩,⟨Z1487,Z5253,Z1487,Z1487⟩,⟨(R u107 Z2239 107),(R Z5767 u127 127),(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨Z3505,(R Z7161 u58 58),Z3505,Z3505⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3575,Z7253,(R u65 Z22 65)⟩,⟨(R Z933 u90 90),(R Z4646 u127 127),(R Z7845 u64 64),(R Z933 u90 90)⟩,⟨(R u26 Z1520 26),(R Z5279 u106 106),(R u26 Z1520 26),(R u26 Z1520 26)⟩,⟨(R u45 Z2301 45),(R Z5802 u106 106),(R u45 Z2301 45),(R u45 Z2301 45)⟩⟩,⟨⟨Z184,Z3859,(R Z7478 u64 64),Z184⟩,⟨Z1072,(R Z4807 u106 106),Z1072,Z1072⟩,⟨Z1658,(R Z5394 u124 124),Z1658,Z1658⟩,⟨(R u113 Z2520 113),(R (R Z6712 u58 58) u64 64),(R u113 Z2520 113),(R u113 Z2520 113)⟩⟩,⟨⟨(R u16 Z361 16),Z4103,Z7619,(R u16 Z361 16)⟩,⟨Z1193,(R Z4934 u124 124),Z1193,Z1193⟩,⟨(R u109 Z1930 109),Z5521,(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R Z2785 u126 126),Z6863,(R Z2785 u126 126),(R Z2785 u126 126)⟩⟩,⟨⟨(R Z616 u80 80),Z4378,(R Z7731 u64 64),(R Z616 u80 80)⟩,⟨Z1397,(R Z5033 u124 124),Z1397,Z1397⟩,⟨Z2080,(R Z5693 u106 106),Z2080,Z2080⟩,⟨(R (R u62 (R Z3184 u58 58) 62) u64 64),(R Z6997 u70 70),(R (R u62 (R Z3184 u58 58) 62) u64 64),(R (R u62 (R Z3184 u58 58) 62) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3654,Z7401,(R u1 Z39 1)⟩,⟨Z984,(R Z4706 u127 127),Z984,Z984⟩,⟨Z1574,(R Z5304 u124 124),Z1574,Z1574⟩,⟨(R u109 Z2324 109),(R (R Z5842 u106 106) u127 127),(R u109 Z2324 109),(R u109 Z2324 109)⟩⟩,⟨⟨(R u65 Z233 65),Z3882,Z7514,(R u65 Z233 65)⟩,⟨Z1102,Z4844,Z1102,Z1102⟩,⟨Z1756,(R Z5425 u106 106),Z1756,Z1756⟩,⟨(R u113 Z2556 113),Z6758,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R (R (R Z403 u70 70) u80 80) u88 88),Z4220,(R Z7648 u88 88),(R (R (R Z403 u70 70) u80 80) u88 88)⟩,⟨Z1222,Z4956,Z1222,Z1222⟩,⟨Z1967,Z5544,Z1967,Z1967⟩,⟨(R u120 Z2880 120),(R (R Z6900 u64 64) u70 70),(R u120 Z2880 120),(R u120 Z2880 120)⟩⟩,⟨⟨(R (R u78 (R Z718 u70 70) 78) u80 80),Z4484,(R Z7753 u64 64),(R (R u78 (R Z718 u70 70) 78) u80 80)⟩,⟨Z1421,Z5199,Z1421,Z1421⟩,⟨Z2097,Z5720,Z2097,Z2097⟩,⟨Z3353,(R (R Z7021 u64 64) u70 70),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3715,(R Z7426 u88 88),(R u1 Z92 1)⟩,⟨Z1001,(R Z4748 u124 124),Z1001,Z1001⟩,⟨Z1590,Z5330,Z1590,Z1590⟩,⟨(R u45 (R u43 Z2393 43) 45),Z6336,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩⟩,⟨⟨Z321,Z4008,(R Z7551 u64 64),Z321⟩,⟨Z1130,(R Z4867 u127 127),Z1130,Z1130⟩,⟨Z1837,Z5457,Z1837,Z1837⟩,⟨(R Z2650 u56 56),(R Z6805 u64 64),(R Z2650 u56 56),(R Z2650 u56 56)⟩⟩,⟨⟨Z512,Z4272,(R Z7669 u88 88),Z512⟩,⟨(R Z1305 u90 90),Z4991,(R Z1305 u90 90),(R Z1305 u90 90)⟩,⟨Z2008,(R Z5572 u106 106),Z2008,Z2008⟩,⟨(R (R (R Z2996 u90 90) u106 106) u124 124),(R Z6943 u70 70),(R (R (R Z2996 u90 90) u106 106) u124 124),(R (R (R Z2996 u90 90) u106 106) u124 124)⟩⟩,⟨⟨(R Z775 u80 80),Z4536,Z7782,(R Z775 u80 80)⟩,⟨(R (R Z1462 u90 90) u124 124),Z5223,(R (R Z1462 u90 90) u124 124),(R (R Z1462 u90 90) u124 124)⟩,⟨(R u43 Z2224 43),(R Z5746 u127 127),(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨Z3463,(R (R Z7116 u58 58) u88 88),Z3463,Z3463⟩⟩⟩,⟨⟨⟨Z160,Z3764,(R Z7451 u58 58),Z160⟩,⟨Z1031,Z4785,Z1031,Z1031⟩,⟨(R Z1622 u127 127),Z5368,(R Z1622 u127 127),(R Z1622 u127 127)⟩,⟨(R u49 Z2495 49),(R Z6562 u58 58),(R u49 Z2495 49),(R u49 Z2495 49)⟩⟩,⟨⟨Z345,Z4060,Z7579,Z345⟩,⟨Z1157,(R (R Z4891 u106 106) u124 124),Z1157,Z1157⟩,⟨Z1877,(R Z5478 u124 124),Z1877,Z1877⟩,⟨(R u113 Z2718 113),Z6842,(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨(R u16 Z566 16),Z4332,Z7691,(R u16 Z566 16)⟩,⟨Z1360,Z5012,Z1360,Z1360⟩,⟨Z2049,(R Z5666 u106 106),Z2049,Z2049⟩,⟨(R (R Z3075 u58 58) u64 64),(R (R Z6972 u70 70) u88 88),(R (R Z3075 u58 58) u64 64),(R (R Z3075 u58 58) u64 64)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z4586 u127 127),(R Z7813 u58 58),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1493,Z5259,Z1493,Z1493⟩,⟨(R u43 Z2243 43),(R Z5773 u127 127),(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨Z3521,(R (R Z7172 u58 58) u64 64),Z3521,Z3521⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3593,(R Z7263 u58 58),(R u65 Z26 65)⟩,⟨Z957,(R Z4664 u124 124),(R Z7850 u64 64),Z957⟩,⟨(R u62 (R u26 Z1526 26) 62),Z5285,(R u62 (R u26 Z1526 26) 62),(R u62 (R u26 Z1526 26) 62)⟩,⟨(R u45 Z2309 45),(R Z5810 u127 127),(R u45 Z2309 45),(R u45 Z2309 45)⟩⟩,⟨⟨Z188,Z3863,(R Z7484 u58 58),Z188⟩,⟨Z1089,Z4814,Z1089,Z1089⟩,⟨(R (R Z1675 u80 80) u88 88),(R Z5403 u106 106),(R (R Z1675 u80 80) u88 88),(R (R Z1675 u80 80) u88 88)⟩,⟨(R u49 Z2525 49),(R Z6722 u70 70),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z365,(R Z4112 u124 124),(R Z7628 u58 58),Z365⟩,⟨(R Z1197 u88 88),Z4940,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z1943,(R Z5526 u106 106),Z1943,Z1943⟩,⟨(R u120 Z2817 120),Z6870,(R u120 Z2817 120),(R u120 Z2817 120)⟩⟩,⟨⟨(R u45 Z638 45),Z4392,Z7735,(R u45 Z638 45)⟩,⟨Z1407,(R Z5041 u127 127),Z1407,Z1407⟩,⟨Z2084,(R Z5701 u127 127),Z2084,Z2084⟩,⟨(R Z3236 u64 64),(R Z7002 u70 70),(R Z3236 u64 64),(R Z3236 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3677,Z7412,(R u1 Z43 1)⟩,⟨Z989,Z4734,Z989,Z989⟩,⟨Z1578,Z5315,Z1578,Z1578⟩,⟨(R u109 Z2328 109),(R (R Z5854 u106 106) u124 124),(R u109 Z2328 109),(R u109 Z2328 109)⟩⟩,⟨⟨Z263,Z3886,Z7523,Z263⟩,⟨Z1106,Z4851,Z1106,Z1106⟩,⟨Z1780,Z5443,Z1780,Z1780⟩,⟨(R u49 Z2579 49),Z6779,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R u65 Z437 65),Z4236,(R Z7653 u88 88),(R u65 Z437 65)⟩,⟨(R Z1226 u56 56),(R Z4960 u106 106),(R Z1226 u56 56),(R Z1226 u56 56)⟩,⟨Z1986,(R Z5550 u127 127),Z1986,Z1986⟩,⟨(R u120 (R Z2890 u88 88) 120),(R (R Z6915 u58 58) u70 70),(R u120 (R Z2890 u88 88) 120),(R u120 (R Z2890 u88 88) 120)⟩⟩,⟨⟨(R u78 (R Z722 u70 70) 78),(R Z4504 u124 124),(R Z7764 u58 58),(R u78 (R Z722 u70 70) 78)⟩,⟨(R u26 Z1425 26),(R Z5207 u127 127),(R u26 Z1425 26),(R u26 Z1425 26)⟩,⟨(R u109 (R u107 Z2140 107) 109),(R Z5726 u106 106),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨Z3373,(R Z7027 u70 70),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3721,(R Z7430 u88 88),(R u65 Z116 65)⟩,⟨Z1005,Z4770,Z1005,Z1005⟩,⟨Z1600,Z5352,Z1600,Z1600⟩,⟨(R u109 (R u107 Z2419 107) 109),Z6364,(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩⟩,⟨⟨Z330,Z4016,(R Z7560 u64 64),Z330⟩,⟨(R (R Z1144 u70 70) u88 88),Z4871,(R (R Z1144 u70 70) u88 88),(R (R Z1144 u70 70) u88 88)⟩,⟨Z1849,(R Z5463 u127 127),Z1849,Z1849⟩,⟨(R u120 Z2660 120),(R Z6817 u64 64),(R u120 Z2660 120),(R u120 Z2660 120)⟩⟩,⟨⟨(R u43 Z531 43),Z4294,(R Z7674 u88 88),(R u43 Z531 43)⟩,⟨(R u26 Z1310 26),(R Z4996 u106 106),(R u26 Z1310 26),(R u26 Z1310 26)⟩,⟨Z2020,(R Z5580 u127 127),Z2020,Z2020⟩,⟨(R u43 Z3005 43),(R Z6954 u70 70),(R u43 Z3005 43),(R u43 Z3005 43)⟩⟩,⟨⟨(R u16 Z784 16),(R Z4552 u127 127),(R Z7789 u58 58),(R u16 Z784 16)⟩,⟨Z1466,(R Z5229 u106 106),Z1466,Z1466⟩,⟨(R u107 Z2228 107),(R Z5755 u106 106),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z3488,(R Z7135 u58 58),Z3488,Z3488⟩⟩⟩,⟨⟨⟨Z166,Z3793,Z7456,Z166⟩,⟨(R Z1038 u88 88),Z4791,(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z1626,Z5374,Z1626,Z1626⟩,⟨(R u113 Z2508 113),Z6586,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z349,Z4074,(R Z7587 u64 64),Z349⟩,⟨Z1164,(R (R Z4902 u124 124) u127 127),Z1164,Z1164⟩,⟨Z1885,(R Z5485 u124 124),Z1885,Z1885⟩,⟨(R u113 Z2726 113),(R Z6847 u64 64),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z579,Z4342,Z7697,Z579⟩,⟨Z1382,Z5016,Z1382,Z1382⟩,⟨Z2054,Z5672,Z2054,Z2054⟩,⟨Z3105,(R (R Z6976 u70 70) u88 88),Z3105,Z3105⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z4600 u106 106),Z7819,(R u113 (R u65 Z872 65) 113)⟩,⟨Z1498,Z5263,Z1498,Z1498⟩,⟨(R u43 Z2247 43),(R Z5780 u124 124),(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨Z3545,(R Z7201 u64 64),Z3545,Z3545⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3563,(R Z7227 u88 88),(R u1 Z4 1)⟩,⟨(R u26 Z897 26),(R Z4620 u127 127),(R (R Z7832 u58 58) u64 64),(R u26 Z897 26)⟩,⟨Z1510,Z5270,Z1510,Z1510⟩,⟨(R u43 Z2252 43),Z5791,(R u43 Z2252 43),(R u43 Z2252 43)⟩⟩,⟨⟨Z175,Z3810,Z7465,Z175⟩,⟨Z1044,Z4799,Z1044,Z1044⟩,⟨(R u16 Z1633 16),(R Z5381 u127 127),(R u16 Z1633 16),(R u16 Z1633 16)⟩,⟨(R u113 Z2513 113),(R Z6646 u58 58),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z354,Z4084,Z7601,Z354⟩,⟨Z1186,Z4926,Z1186,Z1186⟩,⟨Z1890,(R Z5493 u127 127),Z1890,Z1890⟩,⟨(R u62 Z2754 62),(R Z6854 u58 58),(R u62 Z2754 62),(R u62 Z2754 62)⟩⟩,⟨⟨Z605,Z4352,(R Z7711 u64 64),Z605⟩,⟨Z1388,(R Z5023 u106 106),Z1388,Z1388⟩,⟨Z2064,(R Z5679 u127 127),Z2064,Z2064⟩,⟨(R u109 Z3151 109),(R Z6983 u70 70),(R u109 Z3151 109),(R u109 Z3151 109)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3615,(R Z7281 u58 58),(R u65 Z31 65)⟩,⟨Z969,(R Z4676 u106 106),Z969,Z969⟩,⟨Z1547,(R Z5292 u106 106),Z1547,Z1547⟩,⟨(R u109 Z2314 109),(R (R Z5825 u106 106) u124 124),(R u109 Z2314 109),(R u109 Z2314 109)⟩⟩,⟨⟨Z193,Z3874,Z7493,Z193⟩,⟨Z1095,(R Z4823 u124 124),Z1095,Z1095⟩,⟨(R u49 (R u1 Z1697 1) 49),(R (R Z5416 u124 124) u127 127),(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,⟨(R u113 Z2549 113),(R (R Z6730 u64 64) u70 70),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R u16 Z370 16),Z4196,(R Z7638 u88 88),(R u16 Z370 16)⟩,⟨Z1206,(R Z4946 u106 106),Z1206,Z1206⟩,⟨Z1955,Z5533,Z1955,Z1955⟩,⟨(R u120 Z2867 120),(R Z6879 u58 58),(R u120 Z2867 120),(R u120 Z2867 120)⟩⟩,⟨⟨(R u109 Z657 109),(R Z4410 u124 124),Z7741,(R u109 Z657 109)⟩,⟨Z1412,(R Z5050 u127 127),Z1412,Z1412⟩,⟨(R u120 Z2089 120),(R Z5711 u106 106),(R u120 Z2089 120),(R u120 Z2089 120)⟩,⟨Z3321,(R (R Z7008 u64 64) u70 70),Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3686,Z7418,(R u65 Z69 65)⟩,⟨Z994,Z4740,Z994,Z994⟩,⟨Z1583,Z5320,Z1583,Z1583⟩,⟨(R u45 Z2334 45),Z6008,(R u45 Z2334 45),(R u45 Z2334 45)⟩⟩,⟨⟨(R Z272 u14 14),Z3989,Z7531,(R Z272 u14 14)⟩,⟨Z1111,(R Z4858 u127 127),Z1111,Z1111⟩,⟨(R u43 Z1793 43),(R Z5448 u106 106),(R u43 Z1793 43),(R u43 Z1793 43)⟩,⟨(R u113 Z2604 113),Z6788,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z459,Z4254,(R (R Z7659 u64 64) u88 88),Z459⟩,⟨Z1292,Z4968,Z1292,Z1292⟩,⟨(R Z1994 u70 70),(R Z5556 u124 124),(R Z1994 u70 70),(R Z1994 u70 70)⟩,⟨(R u113 Z2928 113),(R Z6936 u70 70),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u16 Z732 16),Z4520,Z7772,(R u16 Z732 16)⟩,⟨Z1432,Z5213,Z1432,Z1432⟩,⟨(R u43 Z2212 43),Z5733,(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨Z3388,(R (R Z7033 u64 64) u70 70),Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3756,Z7435,(R u65 Z127 65)⟩,⟨Z1017,Z4776,Z1017,Z1017⟩,⟨Z1609,Z5358,Z1609,Z1609⟩,⟨Z2482,(R (R Z6486 u58 58) u88 88),Z2482,Z2482⟩⟩,⟨⟨Z335,Z4032,(R Z7568 u88 88),Z335⟩,⟨Z1149,(R Z4880 u124 124),Z1149,Z1149⟩,⟨Z1858,Z5468,Z1858,Z1858⟩,⟨(R Z2678 u124 124),(R Z6824 u88 88),(R Z2678 u124 124),(R Z2678 u124 124)⟩⟩,⟨⟨(R u107 Z548 107),Z4314,(R (R Z7681 u64 64) u88 88),(R u107 Z548 107)⟩,⟨(R u26 Z1319 26),Z5003,(R u26 Z1319 26),(R u26 Z1319 26)⟩,⟨Z2035,(R Z5657 u106 106),Z2035,Z2035⟩,⟨(R u107 Z3041 107),(R Z6962 u70 70),(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨(R u16 Z795 16),Z4564,(R (R Z7796 u58 58) u64 64),(R u16 Z795 16)⟩,⟨Z1477,Z5248,Z1477,Z1477⟩,⟨(R u107 Z2234 107),(R Z5762 u106 106),(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨Z3498,(R Z7150 u58 58),Z3498,Z3498⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3570,Z7244,(R u65 Z19 65)⟩,⟨(R Z930 u90 90),Z4630,(R Z7839 u64 64),(R Z930 u90 90)⟩,⟨Z1516,(R Z5276 u127 127),Z1516,Z1516⟩,⟨(R (R Z2294 u106 106) u124 124),Z5797,(R (R Z2294 u106 106) u124 124),(R (R Z2294 u106 106) u124 124)⟩⟩,⟨⟨Z180,Z3830,(R Z7473 u64 64),Z180⟩,⟨Z1067,Z4804,Z1067,Z1067⟩,⟨(R Z1647 u64 64),(R Z5387 u124 124),(R Z1647 u64 64),(R Z1647 u64 64)⟩,⟨(R u113 Z2517 113),(R (R Z6709 u58 58) u64 64),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R u16 Z358 16),(R Z4100 u106 106),(R Z7611 u64 64),(R u16 Z358 16)⟩,⟨Z1190,Z4930,Z1190,Z1190⟩,⟨(R u109 Z1918 109),(R Z5500 u124 124),(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R u120 Z2772 120),Z6858,(R u120 Z2772 120),(R u120 Z2772 120)⟩⟩,⟨⟨(R Z612 u80 80),(R Z4368 u127 127),(R Z7726 u64 64),(R Z612 u80 80)⟩,⟨Z1393,Z5029,Z1393,Z1393⟩,⟨Z2077,(R Z5686 u127 127),Z2077,Z2077⟩,⟨(R (R u62 (R Z3181 u58 58) 62) u64 64),(R (R Z6991 u64 64) u70 70),(R (R u62 (R Z3181 u58 58) 62) u64 64),(R (R u62 (R Z3181 u58 58) 62) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3635,(R (R Z7292 u58 58) u64 64),(R u1 Z36 1)⟩,⟨Z980,(R (R Z4692 u106 106) u127 127),Z980,Z980⟩,⟨(R (R Z1567 u90 90) u126 126),(R Z5298 u106 106),(R (R Z1567 u90 90) u126 126),(R (R Z1567 u90 90) u126 126)⟩,⟨(R u109 Z2320 109),(R (R Z5836 u124 124) u127 127),(R u109 Z2320 109),(R u109 Z2320 109)⟩⟩,⟨⟨(R u1 Z207 1),Z3879,(R Z7507 u88 88),(R u1 Z207 1)⟩,⟨Z1099,Z4841,Z1099,Z1099⟩,⟨Z1731,Z5422,Z1731,Z1731⟩,⟨(R u113 Z2553 113),Z6743,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z386,Z4212,(R Z7643 u88 88),Z386⟩,⟨Z1213,Z4952,Z1213,Z1213⟩,⟨Z1962,(R Z5541 u127 127),Z1962,Z1962⟩,⟨(R u120 Z2874 120),(R (R Z6889 u70 70) u88 88),(R u120 Z2874 120),(R u120 Z2874 120)⟩⟩,⟨⟨(R u109 Z664 109),Z4472,(R Z7746 u58 58),(R u109 Z664 109)⟩,⟨(R u26 Z1416 26),Z5196,(R u26 Z1416 26),(R u26 Z1416 26)⟩,⟨Z2093,Z5717,Z2093,Z2093⟩,⟨Z3337,(R Z7017 u70 70),Z3337,Z3337⟩⟩⟩,⟨⟨⟨Z88,Z3710,(R Z7423 u88 88),Z88⟩,⟨Z998,Z4744,Z998,Z998⟩,⟨Z1587,(R Z5326 u127 127),Z1587,Z1587⟩,⟨(R u109 (R u78 Z2359 78) 109),Z6296,(R u109 (R u78 Z2359 78) 109),(R u109 (R u78 Z2359 78) 109)⟩⟩,⟨⟨Z309,Z4003,(R Z7544 u58 58),Z309⟩,⟨Z1115,(R Z4862 u106 106),Z1115,Z1115⟩,⟨(R u107 Z1827 107),Z5454,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u113 Z2617 113),Z6800,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u78 Z486 78),Z4266,(R (R Z7666 u64 64) u88 88),(R u78 Z486 78)⟩,⟨(R Z1301 u90 90),Z4974,(R Z1301 u90 90),(R Z1301 u90 90)⟩,⟨Z2000,(R Z5563 u124 124),Z2000,Z2000⟩,⟨(R (R (R Z2993 u106 106) u124 124) u126 126),(R Z6940 u70 70),(R (R (R Z2993 u106 106) u124 124) u126 126),(R (R (R Z2993 u106 106) u124 124) u126 126)⟩⟩,⟨⟨(R Z772 u80 80),Z4528,Z7778,(R Z772 u80 80)⟩,⟨Z1456,Z5217,Z1456,Z1456⟩,⟨(R u43 Z2217 43),(R (R Z5740 u106 106) u124 124),(R u43 Z2217 43),(R u43 Z2217 43)⟩,⟨Z3439,(R Z7093 u58 58),Z3439,Z3439⟩⟩⟩,⟨⟨⟨Z141,Z3761,Z7445,Z141⟩,⟨Z1024,(R Z4781 u124 124),Z1024,Z1024⟩,⟨Z1619,Z5364,Z1619,Z1619⟩,⟨(R Z2486 u80 80),Z6545,(R Z2486 u80 80),(R Z2486 u80 80)⟩⟩,⟨⟨Z342,(R Z4047 u127 127),(R Z7574 u88 88),Z342⟩,⟨Z1153,(R Z4886 u124 124),Z1153,Z1153⟩,⟨Z1866,Z5474,Z1866,Z1866⟩,⟨(R u49 Z2694 49),Z6833,(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨(R u107 Z557 107),Z4326,(R (R Z7686 u64 64) u88 88),(R u107 Z557 107)⟩,⟨(R (R u26 Z1330 26) u58 58),Z5007,(R (R u26 Z1330 26) u58 58),(R (R u26 Z1330 26) u58 58)⟩,⟨Z2046,Z5663,Z2046,Z2046⟩,⟨Z3072,(R (R Z6969 u58 58) u70 70),Z3072,Z3072⟩⟩,⟨⟨(R u16 (R Z799 u14 14) 16),Z4572,Z7803,(R u16 (R Z799 u14 14) 16)⟩,⟨Z1488,(R Z5255 u124 124),Z1488,Z1488⟩,⟨(R u107 Z2240 107),(R Z5768 u106 106),(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨Z3506,(R Z7165 u58 58),Z3506,Z3506⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3578,(R Z7255 u58 58),(R u65 Z23 65)⟩,⟨(R Z934 u90 90),(R Z4648 u127 127),(R Z7846 u58 58),(R Z934 u90 90)⟩,⟨Z1521,Z5280,Z1521,Z1521⟩,⟨(R u45 Z2306 45),(R (R Z5804 u106 106) u124 124),(R u45 Z2306 45),(R u45 Z2306 45)⟩⟩,⟨⟨Z185,Z3860,Z7480,Z185⟩,⟨Z1076,Z4808,Z1076,Z1076⟩,⟨Z1664,(R Z5396 u127 127),Z1664,Z1664⟩,⟨(R u113 Z2521 113),(R Z6713 u70 70),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R u16 Z362 16),Z4104,(R Z7622 u64 64),(R u16 Z362 16)⟩,⟨Z1194,(R Z4936 u127 127),Z1194,Z1194⟩,⟨(R u109 Z1931 109),Z5522,(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨Z2787,(R Z6867 u58 58),Z2787,Z2787⟩⟩,⟨⟨(R Z617 u80 80),Z4380,(R (R Z7732 u58 58) u64 64),(R Z617 u80 80)⟩,⟨Z1398,(R Z5035 u127 127),Z1398,Z1398⟩,⟨(R u120 Z2081 120),(R (R Z5695 u106 106) u124 124),(R u120 Z2081 120),(R u120 Z2081 120)⟩,⟨(R Z3232 u64 64),(R (R Z6999 u58 58) u70 70),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3656,Z7406,(R u1 Z40 1)⟩,⟨Z985,(R Z4708 u127 127),Z985,Z985⟩,⟨Z1575,(R Z5306 u127 127),Z1575,Z1575⟩,⟨(R u109 Z2325 109),(R Z5844 u124 124),(R u109 Z2325 109),(R u109 Z2325 109)⟩⟩,⟨⟨(R u65 Z237 65),Z3883,Z7517,(R u65 Z237 65)⟩,⟨Z1103,(R Z4846 u124 124),Z1103,Z1103⟩,⟨Z1769,Z5426,Z1769,Z1769⟩,⟨(R u113 Z2557 113),Z6760,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R (R Z404 u80 80) u88 88),Z4224,(R (R Z7650 u58 58) u88 88),(R (R Z404 u80 80) u88 88)⟩,⟨(R Z1223 u56 56),Z4957,(R Z1223 u56 56),(R Z1223 u56 56)⟩,⟨Z1969,(R Z5545 u106 106),Z1969,Z1969⟩,⟨(R u120 Z2883 120),(R Z6902 u70 70),(R u120 Z2883 120),(R u120 Z2883 120)⟩⟩,⟨⟨(R (R u78 (R Z719 u70 70) 78) u80 80),Z4488,(R Z7757 u58 58),(R (R u78 (R Z719 u70 70) 78) u80 80)⟩,⟨Z1422,(R Z5202 u106 106),Z1422,Z1422⟩,⟨(R u45 (R u43 Z2103 43) 45),(R Z5722 u124 124),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨Z3357,(R Z7022 u70 70),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3716,(R Z7427 u88 88),(R u1 Z100 1)⟩,⟨Z1002,(R Z4750 u127 127),Z1002,Z1002⟩,⟨Z1591,Z5335,Z1591,Z1591⟩,⟨(R u45 (R u43 Z2394 43) 45),(R Z6342 u58 58),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩⟩,⟨⟨Z323,Z4010,Z7552,Z323⟩,⟨Z1139,Z4868,Z1139,Z1139⟩,⟨Z1838,(R Z5458 u106 106),Z1838,Z1838⟩,⟨(R Z2651 u56 56),Z6809,(R Z2651 u56 56),(R Z2651 u56 56)⟩⟩,⟨⟨(R u43 Z519 43),Z4280,(R (R Z7671 u58 58) u88 88),(R u43 Z519 43)⟩,⟨Z1306,Z4992,Z1306,Z1306⟩,⟨Z2015,(R (R Z5574 u106 106) u124 124),Z2015,Z2015⟩,⟨(R (R (R Z2997 u90 90) u106 106) u126 126),(R (R Z6944 u58 58) u70 70),(R (R (R Z2997 u90 90) u106 106) u126 126),(R (R (R Z2997 u90 90) u106 106) u126 126)⟩⟩,⟨⟨Z776,(R Z4542 u124 124),Z7783,Z776⟩,⟨(R (R Z1463 u90 90) u124 124),Z5224,(R (R Z1463 u90 90) u124 124),(R (R Z1463 u90 90) u124 124)⟩,⟨(R u43 Z2225 43),(R (R Z5751 u124 124) u127 127),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨Z3464,(R (R Z7117 u64 64) u88 88),Z3464,Z3464⟩⟩⟩,⟨⟨⟨Z161,Z3765,(R Z7452 u64 64),Z161⟩,⟨Z1035,Z4787,Z1035,Z1035⟩,⟨(R Z1623 u127 127),(R Z5370 u124 124),(R Z1623 u127 127),(R Z1623 u127 127)⟩,⟨(R u49 Z2505 49),(R Z6565 u64 64),(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z346,Z4062,Z7580,Z346⟩,⟨Z1158,(R (R Z4893 u106 106) u127 127),Z1158,Z1158⟩,⟨Z1879,(R Z5480 u127 127),Z1879,Z1879⟩,⟨(R u113 Z2719 113),Z6843,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u16 Z571 16),Z4334,Z7693,(R u16 Z571 16)⟩,⟨Z1365,Z5013,Z1365,Z1365⟩,⟨Z2050,Z5667,Z2050,Z2050⟩,⟨(R Z3076 u58 58),(R (R Z6973 u70 70) u88 88),(R Z3076 u58 58),(R Z3076 u58 58)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z4588 u127 127),(R Z7815 u58 58),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1494,Z5260,Z1494,Z1494⟩,⟨(R u43 Z2244 43),(R Z5774 u106 106),(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨Z3524,(R Z7190 u88 88),Z3524,Z3524⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3595,(R Z7270 u58 58),(R u65 Z27 65)⟩,⟨Z958,(R Z4672 u127 127),(R (R Z7851 u58 58) u64 64),Z958⟩,⟨(R u62 Z1528 62),(R Z5286 u106 106),(R u62 Z1528 62),(R u62 Z1528 62)⟩,⟨(R u45 Z2310 45),(R (R Z5815 u124 124) u127 127),(R u45 Z2310 45),(R u45 Z2310 45)⟩⟩,⟨⟨Z189,Z3864,(R Z7485 u64 64),Z189⟩,⟨Z1090,Z4815,Z1090,Z1090⟩,⟨(R (R Z1676 u80 80) u88 88),(R (R Z5405 u106 106) u124 124),(R (R Z1676 u80 80) u88 88),(R (R Z1676 u80 80) u88 88)⟩,⟨(R u49 Z2526 49),(R Z6723 u70 70),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z366,(R Z4118 u127 127),(R Z7629 u64 64),Z366⟩,⟨(R Z1198 u88 88),Z4941,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z1944,Z5527,Z1944,Z1944⟩,⟨(R u120 Z2819 120),Z6871,(R u120 Z2819 120),(R u120 Z2819 120)⟩⟩,⟨⟨(R u109 (R u78 Z648 78) 109),(R Z4398 u106 106),Z7736,(R u109 (R u78 Z648 78) 109)⟩,⟨Z1408,(R Z5042 u106 106),Z1408,Z1408⟩,⟨(R u120 Z2085 120),(R (R Z5706 u124 124) u127 127),(R u120 Z2085 120),(R u120 Z2085 120)⟩,⟨Z3237,(R Z7003 u70 70),Z3237,Z3237⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3680,Z7413,(R u1 Z45 1)⟩,⟨Z990,Z4735,Z990,Z990⟩,⟨Z1579,Z5316,Z1579,Z1579⟩,⟨Z2329,(R (R Z5856 u106 106) u127 127),Z2329,Z2329⟩⟩,⟨⟨(R Z268 u14 14),Z3975,Z7525,(R Z268 u14 14)⟩,⟨Z1107,Z4852,Z1107,Z1107⟩,⟨(R Z1781 u106 106),Z5444,(R Z1781 u106 106),(R Z1781 u106 106)⟩,⟨(R u49 Z2588 49),(R Z6781 u88 88),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4242 u124 124),(R Z7654 u88 88),(R u65 Z440 65)⟩,⟨(R Z1227 u56 56),Z4961,(R Z1227 u56 56),(R Z1227 u56 56)⟩,⟨Z1990,Z5551,Z1990,Z1990⟩,⟨(R u120 (R Z2891 u88 88) 120),(R (R Z6916 u64 64) u70 70),(R u120 (R Z2891 u88 88) 120),(R u120 (R Z2891 u88 88) 120)⟩⟩,⟨⟨(R (R u78 (R Z723 u70 70) 78) u80 80),(R Z4510 u127 127),(R Z7765 u64 64),(R (R u78 (R Z723 u70 70) 78) u80 80)⟩,⟨(R u26 Z1426 26),Z5208,(R u26 Z1426 26),(R u26 Z1426 26)⟩,⟨(R u109 (R u107 Z2141 107) 109),Z5727,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨Z3375,(R Z7028 u70 70),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3722,(R Z7431 u88 88),(R u65 Z117 65)⟩,⟨Z1006,Z4772,Z1006,Z1006⟩,⟨Z1601,Z5353,Z1601,Z1601⟩,⟨(R u109 (R u107 Z2421 107) 109),(R Z6445 u64 64),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩⟩,⟨⟨Z331,Z4020,(R Z7563 u64 64),Z331⟩,⟨(R (R Z1145 u70 70) u88 88),(R Z4873 u124 124),(R (R Z1145 u70 70) u88 88),(R (R Z1145 u70 70) u88 88)⟩,⟨Z1850,Z5464,Z1850,Z1850⟩,⟨(R u120 Z2661 120),(R Z6819 u88 88),(R u120 Z2661 120),(R u120 Z2661 120)⟩⟩,⟨⟨(R u43 Z532 43),Z4296,(R (R Z7676 u58 58) u88 88),(R u43 Z532 43)⟩,⟨(R u26 Z1312 26),Z4997,(R u26 Z1312 26),(R u26 Z1312 26)⟩,⟨Z2021,(R (R Z5585 u124 124) u127 127),Z2021,Z2021⟩,⟨(R u43 Z3009 43),(R (R Z6957 u58 58) u70 70),(R u43 Z3009 43),(R u43 Z3009 43)⟩⟩,⟨⟨(R u16 Z785 16),Z4554,(R Z7790 u64 64),(R u16 Z785 16)⟩,⟨Z1467,Z5230,Z1467,Z1467⟩,⟨(R u107 Z2229 107),Z5756,(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨Z3489,(R Z7136 u64 64),Z3489,Z3489⟩⟩⟩,⟨⟨⟨Z167,Z3794,Z7457,Z167⟩,⟨Z1039,(R Z4793 u106 106),Z1039,Z1039⟩,⟨Z1627,Z5375,Z1627,Z1627⟩,⟨(R u113 Z2509 113),Z6588,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z350,Z4076,Z7589,Z350⟩,⟨Z1166,Z4921,Z1166,Z1166⟩,⟨Z1886,(R Z5487 u127 127),Z1886,Z1886⟩,⟨Z2731,Z6849,Z2731,Z2731⟩⟩,⟨⟨(R u16 Z582 16),Z4344,Z7701,(R u16 Z582 16)⟩,⟨Z1383,(R Z5018 u124 124),Z1383,Z1383⟩,⟨Z2056,Z5673,Z2056,Z2056⟩,⟨(R u62 (R u45 Z3108 45) 62),(R (R Z6977 u70 70) u88 88),(R u62 (R u45 Z3108 45) 62),(R u62 (R u45 Z3108 45) 62)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4602,(R Z7822 u64 64),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1499,(R Z5265 u124 124),Z1499,Z1499⟩,⟨(R u43 Z2248 43),(R Z5782 u127 127),(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨Z3546,(R Z7214 u64 64),Z3546,Z3546⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3564,(R Z7228 u88 88),(R u1 Z8 1)⟩,⟨Z906,Z4624,Z7834,Z906⟩,⟨Z1513,(R Z5271 u106 106),Z1513,Z1513⟩,⟨(R u107 Z2273 107),(R Z5793 u124 124),(R u107 Z2273 107),(R u107 Z2273 107)⟩⟩,⟨⟨Z176,Z3813,(R Z7466 u58 58),Z176⟩,⟨Z1063,Z4801,Z1063,Z1063⟩,⟨(R u16 Z1637 16),Z5382,(R u16 Z1637 16),(R u16 Z1637 16)⟩,⟨(R u113 Z2514 113),(R Z6682 u58 58),(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨(R u16 Z355 16),Z4092,(R Z7603 u58 58),(R u16 Z355 16)⟩,⟨Z1187,Z4927,Z1187,Z1187⟩,⟨(R u45 Z1892 45),(R Z5494 u106 106),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R Z2757 u56 56),(R Z6855 u64 64),(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨Z606,(R Z4358 u124 124),(R Z7717 u64 64),Z606⟩,⟨Z1389,Z5024,Z1389,Z1389⟩,⟨Z2067,(R Z5681 u106 106),Z2067,Z2067⟩,⟨(R (R Z3153 u126 126) u127 127),(R Z6984 u70 70),(R (R Z3153 u126 126) u127 127),(R (R Z3153 u126 126) u127 127)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3619,(R Z7286 u64 64),(R u65 Z32 65)⟩,⟨Z970,(R (R Z4682 u106 106) u124 124),Z970,Z970⟩,⟨(R u78 Z1548 78),Z5293,(R u78 Z1548 78),(R u78 Z1548 78)⟩,⟨(R u109 Z2315 109),(R (R Z5827 u106 106) u127 127),(R u109 Z2315 109),(R u109 Z2315 109)⟩⟩,⟨⟨(R u1 Z195 1),Z3875,(R Z7499 u58 58),(R u1 Z195 1)⟩,⟨Z1096,(R Z4825 u127 127),Z1096,Z1096⟩,⟨(R u113 (R u65 Z1714 65) 113),Z5419,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u113 Z2550 113),(R Z6736 u88 88),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R u16 Z371 16),Z4200,(R Z7639 u88 88),(R u16 Z371 16)⟩,⟨Z1207,Z4947,Z1207,Z1207⟩,⟨Z1956,(R Z5536 u106 106),Z1956,Z1956⟩,⟨(R u120 Z2868 120),(R Z6880 u64 64),(R u120 Z2868 120),(R u120 Z2868 120)⟩⟩,⟨⟨(R u109 Z659 109),(R Z4412 u124 124),Z7742,(R u109 Z659 109)⟩,⟨Z1413,(R (R Z5055 u124 124) u127 127),Z1413,Z1413⟩,⟨Z2090,Z5712,Z2090,Z2090⟩,⟨Z3322,(R Z7012 u70 70),Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3690,Z7419,(R u65 Z70 65)⟩,⟨Z995,Z4741,Z995,Z995⟩,⟨Z1584,(R Z5321 u106 106),Z1584,Z1584⟩,⟨(R u62 (R u45 Z2335 45) 62),(R Z6022 u58 58),(R u62 (R u45 Z2335 45) 62),(R u62 (R u45 Z2335 45) 62)⟩⟩,⟨⟨(R Z273 u14 14),Z3991,Z7535,(R Z273 u14 14)⟩,⟨Z1112,Z4859,Z1112,Z1112⟩,⟨(R u107 Z1815 107),Z5449,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u113 Z2605 113),(R Z6792 u64 64),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u26 Z469 26),Z4256,(R Z7662 u88 88),(R u26 Z469 26)⟩,⟨Z1293,Z4969,Z1293,Z1293⟩,⟨(R Z1995 u70 70),Z5559,(R Z1995 u70 70),(R Z1995 u70 70)⟩,⟨(R u113 Z2934 113),(R Z6937 u70 70),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z750,Z4522,(R Z7774 u58 58),Z750⟩,⟨Z1444,Z5214,Z1444,Z1444⟩,⟨(R u43 Z2213 43),(R Z5735 u124 124),(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨Z3433,(R (R (R Z7036 u58 58) u64 64) u70 70),Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3758,Z7440,(R u65 Z128 65)⟩,⟨Z1018,Z4777,Z1018,Z1018⟩,⟨Z1610,(R Z5360 u124 124),Z1610,Z1610⟩,⟨(R Z2483 u80 80),Z6520,(R Z2483 u80 80),(R Z2483 u80 80)⟩⟩,⟨⟨Z336,(R Z4039 u124 124),(R Z7569 u88 88),Z336⟩,⟨Z1150,(R Z4882 u127 127),Z1150,Z1150⟩,⟨Z1859,(R Z5470 u124 124),Z1859,Z1859⟩,⟨(R u49 Z2682 49),(R Z6825 u88 88),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u107 Z551 107),Z4316,(R (R Z7683 u58 58) u88 88),(R u107 Z551 107)⟩,⟨(R u26 Z1321 26),Z5004,(R u26 Z1321 26),(R u26 Z1321 26)⟩,⟨Z2038,Z5658,Z2038,Z2038⟩,⟨(R u107 Z3045 107),(R Z6963 u70 70),(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩,⟨⟨(R u16 Z796 16),(R Z4566 u106 106),Z7797,(R u16 Z796 16)⟩,⟨Z1483,Z5250,Z1483,Z1483⟩,⟨(R u107 Z2237 107),Z5763,(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨Z3500,Z7152,Z3500,Z3500⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3572,(R Z7246 u58 58),(R u65 Z20 65)⟩,⟨(R Z931 u90 90),Z4632,(R Z7841 u64 64),(R Z931 u90 90)⟩,⟨Z1517,Z5277,Z1517,Z1517⟩,⟨(R u45 Z2299 45),(R Z5799 u124 124),(R u45 Z2299 45),(R u45 Z2299 45)⟩⟩,⟨⟨Z181,Z3854,Z7476,Z181⟩,⟨Z1070,Z4805,Z1070,Z1070⟩,⟨Z1652,(R Z5389 u127 127),Z1652,Z1652⟩,⟨(R u113 Z2518 113),(R (R Z6710 u58 58) u64 64),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z359,Z4101,Z7613,Z359⟩,⟨Z1191,(R Z4931 u106 106),Z1191,Z1191⟩,⟨(R u109 Z1924 109),(R Z5502 u127 127),(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨(R u120 Z2773 120),(R Z6861 u58 58),(R u120 Z2773 120),(R u120 Z2773 120)⟩⟩,⟨⟨(R Z613 u80 80),Z4374,(R Z7728 u58 58),(R Z613 u80 80)⟩,⟨Z1394,(R Z5030 u106 106),Z1394,Z1394⟩,⟨(R u120 Z2078 120),Z5688,(R u120 Z2078 120),(R u120 Z2078 120)⟩,⟨(R (R u62 Z3182 62) u64 64),(R Z6992 u70 70),(R (R u62 Z3182 62) u64 64),(R (R u62 Z3182 62) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3652,(R Z7399 u88 88),(R u1 Z37 1)⟩,⟨Z982,(R Z4698 u124 124),Z982,Z982⟩,⟨Z1572,(R (R Z5300 u106 106) u124 124),Z1572,Z1572⟩,⟨(R u109 Z2321 109),(R Z5838 u106 106),(R u109 Z2321 109),(R u109 Z2321 109)⟩⟩,⟨⟨(R u65 Z231 65),Z3880,(R (R Z7510 u58 58) u88 88),(R u65 Z231 65)⟩,⟨Z1100,Z4842,Z1100,Z1100⟩,⟨Z1742,Z5423,Z1742,Z1742⟩,⟨(R u113 Z2554 113),(R Z6746 u58 58),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R (R (R Z400 u70 70) u80 80) u88 88),Z4214,(R Z7644 u88 88),(R (R (R Z400 u70 70) u80 80) u88 88)⟩,⟨Z1215,Z4954,Z1215,Z1215⟩,⟨Z1964,Z5542,Z1964,Z1964⟩,⟨(R u120 Z2877 120),(R Z6895 u70 70),(R u120 Z2877 120),(R u120 Z2877 120)⟩⟩,⟨⟨(R u78 Z703 78),Z4476,(R Z7747 u64 64),(R u78 Z703 78)⟩,⟨(R u26 Z1417 26),Z5197,(R u26 Z1417 26),(R u26 Z1417 26)⟩,⟨(R u120 Z2094 120),Z5718,(R u120 Z2094 120),(R u120 Z2094 120)⟩,⟨Z3339,(R Z7018 u70 70),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3712,(R Z7424 u88 88),(R u1 Z89 1)⟩,⟨Z999,(R Z4745 u106 106),Z999,Z999⟩,⟨Z1588,Z5328,Z1588,Z1588⟩,⟨(R u109 (R u78 Z2364 78) 109),(R Z6304 u88 88),(R u109 (R u78 Z2364 78) 109),(R u109 (R u78 Z2364 78) 109)⟩⟩,⟨⟨Z310,Z4004,(R Z7545 u64 64),Z310⟩,⟨Z1126,Z4863,Z1126,Z1126⟩,⟨(R u107 Z1828 107),Z5455,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨Z2628,Z6801,Z2628,Z2628⟩⟩,⟨⟨(R u78 Z496 78),Z4268,(R Z7667 u88 88),(R u78 Z496 78)⟩,⟨(R Z1302 u90 90),(R Z4976 u124 124),(R Z1302 u90 90),(R Z1302 u90 90)⟩,⟨Z2003,Z5567,Z2003,Z2003⟩,⟨(R (R (R Z2994 u90 90) u124 124) u126 126),(R Z6941 u70 70),(R (R (R Z2994 u90 90) u124 124) u126 126),(R (R (R Z2994 u90 90) u124 124) u126 126)⟩⟩,⟨⟨(R Z773 u80 80),(R Z4532 u106 106),(R Z7780 u58 58),(R Z773 u80 80)⟩,⟨(R Z1460 u90 90),(R Z5219 u124 124),(R Z1460 u90 90),(R Z1460 u90 90)⟩,⟨(R u43 Z2222 43),(R (R Z5742 u106 106) u127 127),(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨Z3460,(R Z7109 u88 88),Z3460,Z3460⟩⟩⟩,⟨⟨⟨Z158,Z3762,Z7448,Z158⟩,⟨Z1029,(R Z4783 u127 127),Z1029,Z1029⟩,⟨(R Z1620 u127 127),Z5365,(R Z1620 u127 127),(R Z1620 u127 127)⟩,⟨(R u49 Z2490 49),Z6556,(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨Z343,(R Z4048 u127 127),(R (R Z7576 u58 58) u88 88),Z343⟩,⟨Z1154,(R Z4888 u127 127),Z1154,Z1154⟩,⟨Z1875,(R Z5475 u106 106),Z1875,Z1875⟩,⟨(R u113 Z2713 113),(R Z6837 u58 58),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u107 Z558 107),Z4328,(R (R (R Z7687 u58 58) u64 64) u88 88),(R u107 Z558 107)⟩,⟨(R (R u26 Z1331 26) u58 58),(R Z5009 u124 124),(R (R u26 Z1331 26) u58 58),(R (R u26 Z1331 26) u58 58)⟩,⟨Z2047,Z5664,Z2047,Z2047⟩,⟨(R (R Z3073 u58 58) u64 64),(R (R Z6970 u64 64) u70 70),(R (R Z3073 u58 58) u64 64),(R (R Z3073 u58 58) u64 64)⟩⟩,⟨⟨(R u16 (R Z803 u14 14) 16),(R Z4578 u124 124),(R Z7807 u64 64),(R u16 (R Z803 u14 14) 16)⟩,⟨Z1489,(R Z5257 u127 127),Z1489,Z1489⟩,⟨(R u107 Z2241 107),Z5769,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z3517,(R Z7169 u64 64),Z3517,Z3517⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3589,(R Z7256 u64 64),(R u65 Z24 65)⟩,⟨Z936,(R Z4652 u106 106),(R Z7847 u64 64),Z936⟩,⟨(R u62 Z1523 62),(R Z5282 u124 124),(R u62 Z1523 62),(R u62 Z1523 62)⟩,⟨(R u45 Z2307 45),(R (R Z5806 u106 106) u127 127),(R u45 Z2307 45),(R u45 Z2307 45)⟩⟩,⟨⟨Z186,Z3861,(R Z7481 u58 58),Z186⟩,⟨Z1077,(R Z4810 u124 124),Z1077,Z1077⟩,⟨(R (R Z1672 u80 80) u88 88),(R Z5397 u106 106),(R (R Z1672 u80 80) u88 88),(R (R Z1672 u80 80) u88 88)⟩,⟨Z2522,(R (R Z6719 u70 70) u88 88),Z2522,Z2522⟩⟩,⟨⟨Z363,(R Z4109 u124 124),(R Z7625 u58 58),Z363⟩,⟨(R Z1195 u88 88),Z4937,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨(R u109 Z1936 109),Z5523,(R u109 Z1936 109),(R u109 Z1936 109)⟩,⟨Z2807,(R Z6868 u64 64),Z2807,Z2807⟩⟩,⟨⟨Z618,Z4384,Z7733,Z618⟩,⟨Z1403,(R Z5036 u106 106),Z1403,Z1403⟩,⟨Z2082,(R (R Z5697 u106 106) u127 127),Z2082,Z2082⟩,⟨(R Z3234 u64 64),(R (R Z7000 u64 64) u70 70),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3672,(R Z7410 u64 64),(R u1 Z41 1)⟩,⟨Z986,(R (R Z4726 u124 124) u127 127),Z986,Z986⟩,⟨Z1576,(R (R Z5311 u124 124) u127 127),Z1576,Z1576⟩,⟨(R u109 Z2326 109),(R Z5846 u127 127),(R u109 Z2326 109),(R u109 Z2326 109)⟩⟩,⟨⟨(R u65 Z239 65),Z3884,(R Z7520 u58 58),(R u65 Z239 65)⟩,⟨Z1104,(R Z4848 u127 127),Z1104,Z1104⟩,⟨(R Z1778 u106 106),(R Z5428 u124 124),(R Z1778 u106 106),(R Z1778 u106 106)⟩,⟨(R u113 Z2558 113),(R Z6762 u58 58),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R (R (R Z405 u70 70) u80 80) u88 88),Z4228,(R (R Z7651 u64 64) u88 88),(R (R (R Z405 u70 70) u80 80) u88 88)⟩,⟨(R Z1224 u56 56),Z4958,(R Z1224 u56 56),(R Z1224 u56 56)⟩,⟨Z1975,Z5546,Z1975,Z1975⟩,⟨(R u120 (R Z2888 u88 88) 120),(R (R Z6905 u70 70) u88 88),(R u120 (R Z2888 u88 88) 120),(R u120 (R Z2888 u88 88) 120)⟩⟩,⟨⟨(R (R u78 Z720 78) u80 80),(R Z4492 u106 106),(R Z7761 u58 58),(R (R u78 Z720 78) u80 80)⟩,⟨Z1423,Z5203,Z1423,Z1423⟩,⟨(R u45 (R u43 Z2113 43) 45),(R Z5724 u127 127),(R u45 (R u43 Z2113 43) 45),(R u45 (R u43 Z2113 43) 45)⟩,⟨Z3359,(R (R Z7025 u58 58) u70 70),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3718,(R Z7428 u88 88),(R u1 Z102 1)⟩,⟨Z1003,Z4768,Z1003,Z1003⟩,⟨Z1592,(R Z5337 u124 124),Z1592,Z1592⟩,⟨(R u45 (R u43 Z2395 43) 45),(R Z6344 u58 58),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩⟩,⟨⟨Z328,Z4011,(R Z7556 u64 64),Z328⟩,⟨(R (R Z1142 u70 70) u88 88),Z4869,(R (R Z1142 u70 70) u88 88),(R (R Z1142 u70 70) u88 88)⟩,⟨Z1840,Z5459,Z1840,Z1840⟩,⟨(R Z2653 u56 56),Z6812,(R Z2653 u56 56),(R Z2653 u56 56)⟩⟩,⟨⟨(R u43 Z522 43),Z4284,(R (R Z7672 u64 64) u88 88),(R u43 Z522 43)⟩,⟨(R u26 Z1308 26),Z4993,(R u26 Z1308 26),(R u26 Z1308 26)⟩,⟨Z2017,(R (R Z5576 u106 106) u127 127),Z2017,Z2017⟩,⟨(R (R (R (R Z2998 u90 90) u106 106) u124 124) u126 126),(R (R Z6945 u64 64) u70 70),(R (R (R (R Z2998 u90 90) u106 106) u124 124) u126 126),(R (R (R (R Z2998 u90 90) u106 106) u124 124) u126 126)⟩⟩,⟨⟨(R u16 Z782 16),(R Z4544 u124 124),(R Z7786 u64 64),(R u16 Z782 16)⟩,⟨(R Z1464 u124 124),Z5225,(R Z1464 u124 124),(R Z1464 u124 124)⟩,⟨(R u107 Z2226 107),Z5753,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z3465,(R Z7126 u58 58),Z3465,Z3465⟩⟩⟩,⟨⟨⟨Z162,Z3773,Z7454,Z162⟩,⟨(R Z1036 u88 88),Z4788,(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨(R Z1624 u127 127),(R Z5372 u127 127),(R Z1624 u127 127),(R Z1624 u127 127)⟩,⟨(R u113 Z2506 113),(R Z6566 u64 64),(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z347,Z4064,Z7584,Z347⟩,⟨Z1161,(R Z4895 u124 124),Z1161,Z1161⟩,⟨Z1882,Z5481,Z1882,Z1882⟩,⟨(R u113 Z2720 113),Z6844,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u16 Z576 16),Z4336,(R Z7695 u58 58),(R u16 Z576 16)⟩,⟨Z1371,Z5014,Z1371,Z1371⟩,⟨Z2051,(R Z5669 u124 124),Z2051,Z2051⟩,⟨(R Z3077 u64 64),(R (R Z6974 u70 70) u88 88),(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4592,(R Z7816 u64 64),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1496,Z5261,Z1496,Z1496⟩,⟨(R u43 Z2245 43),(R (R Z5776 u106 106) u124 124),(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨Z3525,Z7198,Z3525,Z3525⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3596,(R Z7271 u64 64),(R u65 Z28 65)⟩,⟨Z959,(R Z4673 u106 106),(R (R Z7852 u58 58) u64 64),Z959⟩,⟨(R u62 (R u26 Z1532 26) 62),Z5287,(R u62 (R u26 Z1532 26) 62),(R u62 (R u26 Z1532 26) 62)⟩,⟨(R u45 Z2311 45),(R Z5817 u106 106),(R u45 Z2311 45),(R u45 Z2311 45)⟩⟩,⟨⟨Z190,Z3866,(R Z7486 u58 58),Z190⟩,⟨Z1091,Z4816,Z1091,Z1091⟩,⟨(R (R Z1677 u80 80) u88 88),(R (R Z5407 u106 106) u127 127),(R (R Z1677 u80 80) u88 88),(R (R Z1677 u80 80) u88 88)⟩,⟨(R u49 Z2528 49),(R Z6725 u70 70),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R u16 Z367 16),(R Z4120 u127 127),(R Z7630 u58 58),(R u16 Z367 16)⟩,⟨(R Z1199 u88 88),Z4942,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z1949,(R Z5529 u124 124),Z1949,Z1949⟩,⟨(R u120 Z2820 120),(R Z6872 u58 58),(R u120 Z2820 120),(R u120 Z2820 120)⟩⟩,⟨⟨(R u109 (R u78 Z651 78) 109),(R Z4400 u106 106),Z7737,(R u109 (R u78 Z651 78) 109)⟩,⟨Z1409,(R (R Z5044 u106 106) u124 124),Z1409,Z1409⟩,⟨Z2086,Z5708,Z2086,Z2086⟩,⟨(R u120 Z3310 120),(R Z7004 u70 70),(R u120 Z3310 120),(R u120 Z3310 120)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3682,Z7414,(R u65 Z63 65)⟩,⟨Z991,Z4736,Z991,Z991⟩,⟨Z1580,Z5317,Z1580,Z1580⟩,⟨(R u45 Z2330 45),(R (R (R Z5861 u106 106) u124 124) u127 127),(R u45 Z2330 45),(R u45 Z2330 45)⟩⟩,⟨⟨(R Z269 u14 14),Z3976,Z7526,(R Z269 u14 14)⟩,⟨Z1108,(R Z4853 u106 106),Z1108,Z1108⟩,⟨(R Z1782 u106 106),Z5445,(R Z1782 u106 106),(R Z1782 u106 106)⟩,⟨(R u49 Z2591 49),Z6783,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4244 u124 124),(R Z7655 u88 88),(R u65 Z446 65)⟩,⟨Z1254,(R Z4963 u124 124),Z1254,Z1254⟩,⟨(R Z1991 u70 70),Z5552,(R Z1991 u70 70),(R Z1991 u70 70)⟩,⟨(R u120 (R Z2892 u88 88) 120),(R Z6933 u70 70),(R u120 (R Z2892 u88 88) 120),(R u120 (R Z2892 u88 88) 120)⟩⟩,⟨⟨Z724,(R Z4512 u127 127),(R Z7767 u64 64),Z724⟩,⟨(R u26 Z1427 26),Z5210,(R u26 Z1427 26),(R u26 Z1427 26)⟩,⟨(R Z2176 u58 58),(R Z5729 u124 124),(R Z2176 u58 58),(R Z2176 u58 58)⟩,⟨Z3378,(R (R Z7029 u58 58) u70 70),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3733,(R (R Z7432 u58 58) u88 88),(R u65 Z118 65)⟩,⟨Z1007,Z4773,Z1007,Z1007⟩,⟨Z1603,Z5354,Z1603,Z1603⟩,⟨Z2435,(R Z6447 u64 64),Z2435,Z2435⟩⟩,⟨⟨Z332,Z4023,(R Z7564 u58 58),Z332⟩,⟨(R Z1146 u70 70),(R Z4875 u127 127),(R Z1146 u70 70),(R Z1146 u70 70)⟩,⟨Z1851,Z5465,Z1851,Z1851⟩,⟨(R u120 Z2666 120),(R Z6820 u88 88),(R u120 Z2666 120),(R u120 Z2666 120)⟩⟩,⟨⟨(R u107 Z542 107),(R Z4302 u124 124),(R (R Z7677 u64 64) u88 88),(R u107 Z542 107)⟩,⟨(R u26 Z1313 26),(R Z4999 u124 124),(R u26 Z1313 26),(R u26 Z1313 26)⟩,⟨Z2022,Z5653,Z2022,Z2022⟩,⟨(R u43 Z3015 43),(R (R Z6959 u70 70) u88 88),(R u43 Z3015 43),(R u43 Z3015 43)⟩⟩,⟨⟨(R u16 Z786 16),Z4556,Z7791,(R u16 Z786 16)⟩,⟨Z1471,(R Z5232 u124 124),Z1471,Z1471⟩,⟨(R u107 Z2230 107),(R Z5758 u124 124),(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨Z3491,Z7141,Z3491,Z3491⟩⟩⟩,⟨⟨⟨Z172,Z3795,(R Z7459 u58 58),Z172⟩,⟨(R Z1040 u88 88),Z4794,(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨(R u16 Z1628 16),(R Z5376 u106 106),(R u16 Z1628 16),(R u16 Z1628 16)⟩,⟨(R u113 Z2510 113),(R Z6594 u58 58),(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z351,Z4078,Z7593,Z351⟩,⟨Z1167,Z4922,Z1167,Z1167⟩,⟨Z1887,(R Z5488 u106 106),Z1887,Z1887⟩,⟨Z2734,Z6850,Z2734,Z2734⟩⟩,⟨⟨Z589,(R Z4346 u106 106),(R Z7703 u58 58),Z589⟩,⟨Z1384,(R Z5020 u127 127),Z1384,Z1384⟩,⟨Z2058,(R Z5674 u106 106),Z2058,Z2058⟩,⟨(R u62 (R u45 Z3115 45) 62),(R (R Z6978 u70 70) u88 88),(R u62 (R u45 Z3115 45) 62),(R u62 (R u45 Z3115 45) 62)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4604,(R Z7826 u64 64),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1500,(R Z5267 u127 127),Z1500,Z1500⟩,⟨(R u43 Z2249 43),(R (R Z5787 u124 124) u127 127),(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨Z3547,Z7219,Z3547,Z3547⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),Z3566,(R (R Z7236 u58 58) u88 88),(R u1 Z14 1)⟩,⟨Z921,(R Z4626 u106 106),(R Z7835 u58 58),Z921⟩,⟨Z1514,Z5272,Z1514,Z1514⟩,⟨(R u107 Z2275 107),(R Z5795 u127 127),(R u107 Z2275 107),(R u107 Z2275 107)⟩⟩,⟨⟨Z178,Z3816,(R Z7467 u64 64),Z178⟩,⟨Z1064,Z4802,Z1064,Z1064⟩,⟨(R u16 Z1639 16),(R Z5384 u106 106),(R u16 Z1639 16),(R u16 Z1639 16)⟩,⟨(R u113 Z2515 113),(R Z6684 u58 58),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z356,Z4096,(R Z7604 u64 64),Z356⟩,⟨Z1188,Z4928,Z1188,Z1188⟩,⟨(R u45 Z1899 45),(R (R Z5496 u106 106) u124 124),(R u45 Z1899 45),(R u45 Z1899 45)⟩,⟨(R u120 Z2763 120),Z6856,(R u120 Z2763 120),(R u120 Z2763 120)⟩⟩,⟨⟨Z607,(R Z4360 u124 124),(R Z7721 u58 58),Z607⟩,⟨Z1390,(R Z5026 u124 124),Z1390,Z1390⟩,⟨(R Z2072 u56 56),Z5682,(R Z2072 u56 56),(R Z2072 u56 56)⟩,⟨(R (R u62 (R Z3179 u58 58) 62) u64 64),(R Z6988 u70 70),(R (R u62 (R Z3179 u58 58) 62) u64 64),(R (R u62 (R Z3179 u58 58) 62) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3620,(R Z7288 u58 58),(R u65 Z34 65)⟩,⟨Z971,(R (R Z4684 u106 106) u124 124),Z971,Z971⟩,⟨(R u78 Z1553 78),(R Z5295 u124 124),(R u78 Z1553 78),(R u78 Z1553 78)⟩,⟨(R u109 Z2316 109),(R Z5829 u124 124),(R u109 Z2316 109),(R u109 Z2316 109)⟩⟩,⟨⟨(R u1 Z200 1),Z3876,(R Z7500 u64 64),(R u1 Z200 1)⟩,⟨Z1097,Z4838,Z1097,Z1097⟩,⟨(R u113 (R u65 Z1720 65) 113),Z5420,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u113 Z2551 113),Z6739,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z372,Z4206,(R (R Z7641 u58 58) u88 88),Z372⟩,⟨Z1209,(R Z4949 u124 124),Z1209,Z1209⟩,⟨Z1959,Z5537,Z1959,Z1959⟩,⟨(R u120 Z2869 120),(R Z6881 u58 58),(R u120 Z2869 120),(R u120 Z2869 120)⟩⟩,⟨⟨(R u109 Z660 109),(R Z4418 u127 127),Z7744,(R u109 Z660 109)⟩,⟨(R u26 Z1414 26),Z5193,(R u26 Z1414 26),(R u26 Z1414 26)⟩,⟨(R u120 Z2091 120),(R Z5714 u124 124),(R u120 Z2091 120),(R u120 Z2091 120)⟩,⟨Z3325,(R (R Z7014 u58 58) u70 70),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3707,(R Z7421 u58 58),(R u65 Z71 65)⟩,⟨Z996,Z4742,Z996,Z996⟩,⟨Z1585,Z5322,Z1585,Z1585⟩,⟨(R u62 (R u45 Z2337 45) 62),(R Z6044 u70 70),(R u62 (R u45 Z2337 45) 62),(R u62 (R u45 Z2337 45) 62)⟩⟩,⟨⟨Z300,Z3995,(R Z7537 u58 58),Z300⟩,⟨Z1113,Z4860,Z1113,Z1113⟩,⟨(R u107 Z1818 107),(R Z5451 u124 124),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u113 Z2614 113),(R Z6794 u88 88),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u26 Z475 26),Z4258,(R Z7663 u88 88),(R u26 Z475 26)⟩,⟨Z1296,Z4971,Z1296,Z1296⟩,⟨Z1996,(R Z5560 u106 106),Z1996,Z1996⟩,⟨(R u113 Z2937 113),(R Z6938 u70 70),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨Z764,Z4524,Z7776,Z764⟩,⟨Z1445,Z5215,Z1445,Z1445⟩,⟨(R u43 Z2214 43),(R Z5737 u127 127),(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨Z3434,(R Z7052 u64 64),Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3759,(R Z7442 u58 58),(R u65 Z130 65)⟩,⟨Z1019,(R Z4778 u106 106),Z1019,Z1019⟩,⟨Z1612,(R Z5362 u127 127),Z1612,Z1612⟩,⟨(R Z2484 u80 80),(R Z6526 u58 58),(R Z2484 u80 80),(R Z2484 u80 80)⟩⟩,⟨⟨Z340,(R Z4040 u124 124),(R Z7570 u88 88),Z340⟩,⟨Z1151,(R Z4883 u106 106),Z1151,Z1151⟩,⟨Z1862,(R Z5472 u127 127),Z1862,Z1862⟩,⟨(R u49 Z2687 49),(R (R Z6827 u58 58) u88 88),(R u49 Z2687 49),(R u49 Z2687 49)⟩⟩,⟨⟨(R u107 Z554 107),Z4322,(R (R Z7684 u64 64) u88 88),(R u107 Z554 107)⟩,⟨(R u26 Z1324 26),Z5005,(R u26 Z1324 26),(R u26 Z1324 26)⟩,⟨Z2043,(R Z5660 u124 124),Z2043,Z2043⟩,⟨(R (R Z3047 u124 124) u127 127),(R Z6966 u70 70),(R (R Z3047 u124 124) u127 127),(R (R Z3047 u124 124) u127 127)⟩⟩,⟨⟨(R u16 Z797 16),(R Z4568 u106 106),Z7798,(R u16 Z797 16)⟩,⟨Z1484,(R Z5252 u106 106),Z1484,Z1484⟩,⟨(R u107 Z2238 107),(R Z5765 u124 124),(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨Z3501,(R Z7156 u58 58),Z3501,Z3501⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3574,(R Z7247 u64 64),(R u65 Z21 65)⟩,⟨Z932,(R Z4640 u124 124),(R (R Z7842 u58 58) u64 64),Z932⟩,⟨Z1519,Z5278,Z1519,Z1519⟩,⟨(R u45 Z2300 45),(R Z5801 u127 127),(R u45 Z2300 45),(R u45 Z2300 45)⟩⟩,⟨⟨Z182,Z3858,(R Z7477 u58 58),Z182⟩,⟨Z1071,Z4806,Z1071,Z1071⟩,⟨Z1655,Z5392,Z1655,Z1655⟩,⟨(R u113 Z2519 113),(R (R Z6711 u58 58) u64 64),(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z360,Z4102,Z7618,Z360⟩,⟨Z1192,Z4932,Z1192,Z1192⟩,⟨(R u109 Z1925 109),(R (R Z5507 u124 124) u127 127),(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨(R u120 Z2776 120),(R Z6862 u64 64),(R u120 Z2776 120),(R u120 Z2776 120)⟩⟩,⟨⟨(R Z614 u80 80),Z4376,(R Z7729 u64 64),(R Z614 u80 80)⟩,⟨Z1395,Z5031,Z1395,Z1395⟩,⟨Z2079,(R Z5690 u124 124),Z2079,Z2079⟩,⟨(R u62 (R Z3183 u58 58) 62),(R Z6993 u70 70),(R u62 (R Z3183 u58 58) 62),(R u62 (R Z3183 u58 58) 62)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3653,Z7400,(R u1 Z38 1)⟩,⟨Z983,(R Z4700 u124 124),Z983,Z983⟩,⟨Z1573,(R (R Z5302 u106 106) u127 127),Z1573,Z1573⟩,⟨(R u109 Z2323 109),(R (R Z5840 u106 106) u124 124),(R u109 Z2323 109),(R u109 Z2323 109)⟩⟩,⟨⟨(R u65 Z232 65),Z3881,(R (R Z7511 u64 64) u88 88),(R u65 Z232 65)⟩,⟨Z1101,(R Z4843 u106 106),Z1101,Z1101⟩,⟨Z1754,Z5424,Z1754,Z1754⟩,⟨(R u113 Z2555 113),(R Z6747 u64 64),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R (R Z402 u70 70) u88 88),Z4216,(R Z7647 u88 88),(R (R Z402 u70 70) u88 88)⟩,⟨Z1218,Z4955,Z1218,Z1218⟩,⟨Z1965,Z5543,Z1965,Z1965⟩,⟨(R u120 Z2878 120),(R (R Z6899 u58 58) u70 70),(R u120 Z2878 120),(R u120 Z2878 120)⟩⟩,⟨⟨(R u78 Z716 78),Z4480,(R Z7752 u58 58),(R u78 Z716 78)⟩,⟨Z1420,Z5198,Z1420,Z1420⟩,⟨(R u120 Z2095 120),(R Z5719 u106 106),(R u120 Z2095 120),(R u120 Z2095 120)⟩,⟨Z3351,(R (R Z7020 u58 58) u70 70),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3713,(R Z7425 u88 88),(R u1 Z91 1)⟩,⟨Z1000,Z4746,Z1000,Z1000⟩,⟨Z1589,Z5329,Z1589,Z1589⟩,⟨(R u45 (R u43 Z2383 43) 45),Z6312,(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩⟩,⟨⟨Z320,Z4007,Z7547,Z320⟩,⟨Z1128,(R Z4865 u124 124),Z1128,Z1128⟩,⟨Z1833,Z5456,Z1833,Z1833⟩,⟨Z2648,(R Z6804 u58 58),Z2648,Z2648⟩⟩,⟨⟨(R (R Z509 u90 90) u106 106),Z4270,(R Z7668 u88 88),(R (R Z509 u90 90) u106 106)⟩,⟨(R Z1304 u90 90),(R Z4978 u127 127),(R Z1304 u90 90),(R Z1304 u90 90)⟩,⟨Z2006,(R Z5569 u124 124),Z2006,Z2006⟩,⟨(R (R (R (R Z2995 u90 90) u106 106) u124 124) u126 126),(R Z6942 u70 70),(R (R (R (R Z2995 u90 90) u106 106) u124 124) u126 126),(R (R (R (R Z2995 u90 90) u106 106) u124 124) u126 126)⟩⟩,⟨⟨(R Z774 u80 80),Z4534,(R Z7781 u64 64),(R Z774 u80 80)⟩,⟨(R (R Z1461 u90 90) u124 124),(R Z5221 u127 127),(R (R Z1461 u90 90) u124 124),(R (R Z1461 u90 90) u124 124)⟩,⟨(R u43 Z2223 43),(R Z5744 u124 124),(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨Z3462,(R Z7112 u88 88),Z3462,Z3462⟩⟩⟩,⟨⟨⟨Z159,Z3763,Z7449,Z159⟩,⟨Z1030,Z4784,Z1030,Z1030⟩,⟨(R Z1621 u127 127),(R Z5367 u106 106),(R Z1621 u127 127),(R Z1621 u127 127)⟩,⟨(R u49 Z2491 49),(R Z6561 u58 58),(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨Z344,Z4056,(R (R Z7577 u64 64) u88 88),Z344⟩,⟨Z1155,(R Z4889 u106 106),Z1155,Z1155⟩,⟨Z1876,Z5476,Z1876,Z1876⟩,⟨(R u113 Z2714 113),(R Z6838 u64 64),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z565,Z4330,Z7689,Z565⟩,⟨(R (R u26 Z1333 26) u58 58),(R Z5011 u127 127),(R (R u26 Z1333 26) u58 58),(R (R u26 Z1333 26) u58 58)⟩,⟨Z2048,Z5665,Z2048,Z2048⟩,⟨(R (R Z3074 u58 58) u64 64),(R (R Z6971 u70 70) u88 88),(R (R Z3074 u58 58) u64 64),(R (R Z3074 u58 58) u64 64)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z4580 u124 124),(R Z7811 u64 64),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1490,Z5258,Z1490,Z1490⟩,⟨Z2242,(R Z5771 u124 124),Z2242,Z2242⟩,⟨Z3519,(R Z7170 u58 58),Z3519,Z3519⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3591,Z7261,(R u65 Z25 65)⟩,⟨Z941,Z4656,(R (R Z7848 u58 58) u64 64),Z941⟩,⟨(R u26 Z1524 26),(R Z5284 u127 127),(R u26 Z1524 26),(R u26 Z1524 26)⟩,⟨(R u45 Z2308 45),(R Z5808 u124 124),(R u45 Z2308 45),(R u45 Z2308 45)⟩⟩,⟨⟨Z187,Z3862,(R Z7482 u64 64),Z187⟩,⟨Z1084,(R Z4812 u127 127),Z1084,Z1084⟩,⟨(R Z1674 u80 80),(R Z5400 u124 124),(R Z1674 u80 80),(R Z1674 u80 80)⟩,⟨(R u49 Z2523 49),(R Z6721 u70 70),(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R u16 Z364 16),(R Z4111 u124 124),(R Z7626 u64 64),(R u16 Z364 16)⟩,⟨(R Z1196 u88 88),Z4938,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z1939,Z5525,Z1939,Z1939⟩,⟨(R u120 Z2816 120),Z6869,(R u120 Z2816 120),(R u120 Z2816 120)⟩⟩,⟨⟨(R u45 Z634 45),Z4388,Z7734,(R u45 Z634 45)⟩,⟨Z1404,(R Z5039 u124 124),Z1404,Z1404⟩,⟨(R u120 Z2083 120),(R Z5699 u124 124),(R u120 Z2083 120),(R u120 Z2083 120)⟩,⟨(R Z3235 u64 64),(R Z7001 u70 70),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3675,(R Z7411 u88 88),(R u1 Z42 1)⟩,⟨Z988,(R (R Z4728 u124 124) u127 127),Z988,Z988⟩,⟨Z1577,Z5313,Z1577,Z1577⟩,⟨(R u109 Z2327 109),(R (R Z5851 u124 124) u127 127),(R u109 Z2327 109),(R u109 Z2327 109)⟩⟩,⟨⟨(R Z244 u70 70),Z3885,(R Z7521 u64 64),(R Z244 u70 70)⟩,⟨Z1105,Z4849,Z1105,Z1105⟩,⟨(R Z1779 u106 106),(R Z5430 u127 127),(R Z1779 u106 106),(R Z1779 u106 106)⟩,⟨(R u49 Z2576 49),(R Z6763 u64 64),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R u1 Z414 1),(R Z4232 u106 106),(R Z7652 u88 88),(R u1 Z414 1)⟩,⟨(R Z1225 u56 56),Z4959,(R Z1225 u56 56),(R Z1225 u56 56)⟩,⟨Z1981,(R Z5548 u124 124),Z1981,Z1981⟩,⟨(R u120 (R Z2889 u88 88) 120),(R Z6913 u70 70),(R u120 (R Z2889 u88 88) 120),(R u120 (R Z2889 u88 88) 120)⟩⟩,⟨⟨(R (R u78 (R Z721 u70 70) 78) u80 80),Z4496,(R Z7762 u64 64),(R (R u78 (R Z721 u70 70) 78) u80 80)⟩,⟨(R u26 Z1424 26),(R Z5205 u124 124),(R u26 Z1424 26),(R u26 Z1424 26)⟩,⟨(R u109 (R u107 Z2139 107) 109),Z5725,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨Z3372,(R (R Z7026 u64 64) u70 70),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3719,(R Z7429 u88 88),(R u65 Z115 65)⟩,⟨Z1004,Z4769,Z1004,Z1004⟩,⟨Z1599,(R Z5339 u127 127),Z1599,Z1599⟩,⟨(R u109 (R u107 Z2409 107) 109),(R Z6356 u88 88),(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩⟩,⟨⟨Z329,Z4012,(R Z7559 u58 58),Z329⟩,⟨(R Z1143 u88 88),(R Z4870 u106 106),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z1843,(R Z5461 u124 124),Z1843,Z1843⟩,⟨(R Z2654 u56 56),(R Z6816 u58 58),(R Z2654 u56 56),(R Z2654 u56 56)⟩⟩,⟨⟨(R u43 Z528 43),Z4288,(R Z7673 u88 88),(R u43 Z528 43)⟩,⟨(R u26 Z1309 26),Z4994,(R u26 Z1309 26),(R u26 Z1309 26)⟩,⟨Z2018,(R Z5578 u124 124),Z2018,Z2018⟩,⟨Z2999,(R (R Z6947 u70 70) u88 88),Z2999,Z2999⟩⟩,⟨⟨(R u16 Z783 16),(R Z4550 u127 127),Z7787,(R u16 Z783 16)⟩,⟨(R (R Z1465 u90 90) u124 124),Z5227,(R (R Z1465 u90 90) u124 124),(R (R Z1465 u90 90) u124 124)⟩,⟨(R u107 Z2227 107),Z5754,(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨Z3471,(R Z7127 u64 64),Z3471,Z3471⟩⟩⟩,⟨⟨⟨Z164,Z3774,Z7455,Z164⟩,⟨(R Z1037 u88 88),Z4789,(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨Z1625,Z5373,Z1625,Z1625⟩,⟨(R u113 Z2507 113),(R Z6567 u64 64),(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z348,Z4068,(R Z7586 u58 58),Z348⟩,⟨Z1163,(R Z4897 u127 127),Z1163,Z1163⟩,⟨Z1884,Z5483,Z1884,Z1884⟩,⟨(R u113 Z2725 113),(R Z6846 u58 58),(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨(R u16 Z577 16),Z4340,(R Z7696 u64 64),(R u16 Z577 16)⟩,⟨Z1381,(R Z5015 u106 106),Z1381,Z1381⟩,⟨Z2053,(R Z5671 u127 127),Z2053,Z2053⟩,⟨(R (R Z3078 u58 58) u64 64),(R (R Z6975 u70 70) u88 88),(R (R Z3078 u58 58) u64 64),(R (R Z3078 u58 58) u64 64)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4596,(R (R Z7817 u58 58) u64 64),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1497,(R Z5262 u106 106),Z1497,Z1497⟩,⟨(R u43 Z2246 43),(R (R Z5778 u106 106) u127 127),(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨Z3540,(R Z7200 u58 58),Z3540,Z3540⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3613,Z7272,(R u65 Z29 65)⟩,⟨Z960,(R Z4674 u106 106),Z960,Z960⟩,⟨(R u62 Z1534 62),(R Z5289 u124 124),(R u62 Z1534 62),(R u62 Z1534 62)⟩,⟨(R u45 Z2312 45),(R Z5822 u127 127),(R u45 Z2312 45),(R u45 Z2312 45)⟩⟩,⟨⟨Z191,Z3868,(R Z7487 u64 64),Z191⟩,⟨Z1093,(R Z4820 u106 106),Z1093,Z1093⟩,⟨(R u49 (R u1 Z1688 1) 49),(R Z5409 u124 124),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u49 Z2529 49),(R Z6727 u70 70),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R u16 Z368 16),Z4192,(R (R Z7632 u58 58) u64 64),(R u16 Z368 16)⟩,⟨Z1203,Z4944,Z1203,Z1203⟩,⟨Z1950,(R Z5531 u127 127),Z1950,Z1950⟩,⟨(R u120 Z2823 120),(R Z6876 u58 58),(R u120 Z2823 120),(R u120 Z2823 120)⟩⟩,⟨⟨(R u109 (R u78 Z653 78) 109),Z4402,(R Z7739 u58 58),(R u109 (R u78 Z653 78) 109)⟩,⟨Z1410,(R (R Z5046 u106 106) u127 127),Z1410,Z1410⟩,⟨(R u120 Z2087 120),Z5709,(R u120 Z2087 120),(R u120 Z2087 120)⟩,⟨(R (R (R Z3313 u124 124) u126 126) u127 127),(R Z7005 u70 70),(R (R (R Z3313 u124 124) u126 126) u127 127),(R (R (R Z3313 u124 124) u126 126) u127 127)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3683,Z7415,(R u65 Z64 65)⟩,⟨Z992,Z4737,Z992,Z992⟩,⟨Z1581,Z5318,Z1581,Z1581⟩,⟨(R u45 Z2331 45),(R (R Z5867 u124 124) u127 127),(R u45 Z2331 45),(R u45 Z2331 45)⟩⟩,⟨⟨Z270,Z3983,(R Z7529 u58 58),Z270⟩,⟨Z1109,Z4854,Z1109,Z1109⟩,⟨Z1784,Z5446,Z1784,Z1784⟩,⟨(R u113 Z2602 113),Z6784,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u65 Z449 65),(R Z4250 u127 127),(R Z7656 u88 88),(R u65 Z449 65)⟩,⟨(R u26 Z1255 26),(R Z4965 u127 127),(R u26 Z1255 26),(R u26 Z1255 26)⟩,⟨(R Z1992 u70 70),(R Z5553 u106 106),(R Z1992 u70 70),(R Z1992 u70 70)⟩,⟨Z2893,(R (R Z6934 u70 70) u88 88),Z2893,Z2893⟩⟩,⟨⟨(R u16 Z727 16),Z4516,(R (R Z7768 u58 58) u64 64),(R u16 Z727 16)⟩,⟨(R u26 Z1428 26),Z5211,(R u26 Z1428 26),(R u26 Z1428 26)⟩,⟨Z2177,(R Z5731 u127 127),Z2177,Z2177⟩,⟨Z3380,(R (R Z7030 u64 64) u70 70),Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3735,(R (R Z7433 u64 64) u88 88),(R u65 Z125 65)⟩,⟨Z1008,Z4774,Z1008,Z1008⟩,⟨Z1604,Z5355,Z1604,Z1604⟩,⟨(R Z2456 u64 64),(R Z6452 u88 88),(R Z2456 u64 64),(R Z2456 u64 64)⟩⟩,⟨⟨Z333,Z4024,(R (R Z7566 u58 58) u64 64),Z333⟩,⟨(R (R Z1147 u70 70) u88 88),(R Z4877 u106 106),(R (R Z1147 u70 70) u88 88),(R (R Z1147 u70 70) u88 88)⟩,⟨Z1853,Z5466,Z1853,Z1853⟩,⟨(R u120 Z2667 120),(R Z6821 u88 88),(R u120 Z2667 120),(R u120 Z2667 120)⟩⟩,⟨⟨(R u107 Z545 107),(R Z4304 u124 124),(R Z7678 u88 88),(R u107 Z545 107)⟩,⟨(R u26 Z1315 26),(R Z5001 u127 127),(R u26 Z1315 26),(R u26 Z1315 26)⟩,⟨Z2026,Z5654,Z2026,Z2026⟩,⟨(R u43 Z3018 43),(R Z6960 u70 70),(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩,⟨⟨(R u16 Z787 16),Z4560,(R Z7792 u58 58),(R u16 Z787 16)⟩,⟨Z1472,(R Z5234 u127 127),Z1472,Z1472⟩,⟨(R u107 Z2232 107),(R Z5760 u127 127),(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨Z3495,(R Z7143 u58 58),Z3495,Z3495⟩⟩⟩,⟨⟨⟨Z173,Z3799,(R Z7460 u64 64),Z173⟩,⟨(R Z1041 u88 88),(R Z4796 u124 124),(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨Z1630,Z5377,Z1630,Z1630⟩,⟨(R u113 Z2511 113),(R Z6622 u58 58),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z352,Z4080,(R Z7595 u58 58),Z352⟩,⟨Z1173,Z4923,Z1173,Z1173⟩,⟨Z1888,Z5489,Z1888,Z1888⟩,⟨(R u62 Z2742 62),Z6851,(R u62 Z2742 62),(R u62 Z2742 62)⟩⟩,⟨⟨Z593,(R Z4348 u106 106),Z7709,Z593⟩,⟨Z1385,Z5021,Z1385,Z1385⟩,⟨Z2060,Z5675,Z2060,Z2060⟩,⟨(R u45 Z3121 45),(R (R (R Z6980 u58 58) u70 70) u88 88),(R u45 Z3121 45),(R u45 Z3121 45)⟩⟩,⟨⟨Z883,(R Z4612 u124 124),(R Z7829 u64 64),Z883⟩,⟨Z1501,Z5268,Z1501,Z1501⟩,⟨(R u43 Z2250 43),Z5789,(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨Z3550,(R Z7225 u58 58),Z3550,Z3550⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37790 ok37790)
