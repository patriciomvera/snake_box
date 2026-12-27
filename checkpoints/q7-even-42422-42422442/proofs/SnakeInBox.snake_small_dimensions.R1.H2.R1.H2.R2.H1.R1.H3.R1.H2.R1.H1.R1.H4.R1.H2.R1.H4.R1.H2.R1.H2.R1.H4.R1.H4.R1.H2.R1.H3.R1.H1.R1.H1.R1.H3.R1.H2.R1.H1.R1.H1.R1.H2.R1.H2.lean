import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1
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
private def s40932 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3309861) (lf 1071971073140834384) (lf 57349)) (node (lf 1384489) (lf 1116971880478375952) (lf 1384489) (lf 1384489)) (node (lf 99135754527527676485877768) (lf 9298167911833444024360) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 1925315) (lf 8781478919489890746382) (lf 1925315) (lf 1925315))) (node (node (lf 110512261177481) (lf 3318163) (lf 110512261177481) (lf 110512261177481)) (node (lf 319503) (lf 138549740404776) (lf 319503) (lf 319503)) (node (lf 131405532717255) (lf 9372081013107238862932) (lf 131405532717255) (lf 131405532717255)) (node (lf 9150634525732254580904) (lf 1098981673104474132) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 927828394321764490) (lf 13087637548) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 105015642841255) (lf 139654083887216) (lf 105015642841255) (lf 105015642841255)) (node (lf 64327135043605) (lf 13154017348) (lf 64327135043605) (lf 64327135043605)) (node (lf 9224480056519836713138) (lf 91270471270436) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 86871821664394) (lf 954870336271843392) (lf 86871821664394) (lf 86871821664394)) (node (lf 69823216672799) (lf 1144026463994478620) (lf 69823216672799) (lf 69823216672799)) (node (lf 2056413) (lf 828750301762093068) (lf 2056413) (lf 2056413)) (node (lf 17114833147) (lf 855777394937020458) (lf 17114833147) (lf 17114833147)))) (node (node (node (lf 1597587) (lf 3359035) (lf 9002947964452679057476) (lf 1597587)) (node (lf 128104447402149) (lf 7527136352371890192400) (lf 128104447402149) (lf 128104447402149)) (node (lf 8560226109437932765320) (lf 9372026947921477763116) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 16443580645) (lf 134149948997646) (lf 16443580645) (lf 16443580645))) (node (node (lf 13624254603) (lf 3244397) (lf 13624254603) (lf 13624254603)) (node (lf 925737) (lf 113261912113206) (lf 925737) (lf 925737)) (node (lf 44535523123217) (lf 103364025901076) (lf 44535523123217) (lf 44535523123217)) (node (lf 62129722466349) (lf 765702107344224292) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 114908697059465) (lf 16107462768) (lf 114908697059465) (lf 114908697059465)) (node (lf 35737953558569) (lf 1144001175226662940) (lf 35737953558569) (lf 35737953558569)) (node (lf 729159) (lf 720657313366704136) (lf 729159) (lf 729159)) (node (lf 139104664461525) (lf 855787294299766820) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 105014166282391) (lf 927853686511222860) (lf 105014166282391) (lf 105014166282391)) (node (lf 106115691421857) (lf 1135043453861691420) (lf 106115691421857) (lf 106115691421857)) (node (lf 6241820749) (lf 6789203536828359393292) (lf 6241820749) (lf 6241820749)) (node (lf 139105000128700) (lf 101167015591986) (lf 139105000128700) (lf 139105000128700)))) (node (node (node (lf 10000375941) (lf 3342661) (lf 10000375941) (lf 10000375941)) (node (lf 876587) (lf 13422362652) (lf 876587) (lf 876587)) (node (lf 59928551710733) (lf 8265042170506912530496) (lf 59928551710733) (lf 59928551710733)) (node (lf 16040911015) (lf 7010501419716539875348) (lf 16040911015) (lf 16040911015))) (node (node (lf 81000834017446539126980612) (lf 3391869) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 1089971177395601554) (lf 112163608428616) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 123709085573325) (lf 134154579869812) (lf 123709085573325) (lf 123709085573325)) (node (lf 140203907735759) (lf 103365502828586) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 12013756563) (lf 109964249595932) (lf 12013756563) (lf 12013756563)) (node (lf 136352328261800) (lf 1144008871808172060) (lf 136352328261800) (lf 136352328261800)) (node (lf 1728711) (lf 91268592222216) (lf 1728711) (lf 1728711)) (node (lf 16712130743) (lf 7010564480006927826982) (lf 16712130743) (lf 16712130743))) (node (node (lf 1008911880453079184) (lf 1144037461594194016) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 97926681079912863791333380) (lf 7527091324072197799966) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 778271) (lf 127552744914956) (lf 778271) (lf 778271)) (node (lf 1148555359906676926) (lf 882808893406216248) (lf 1148555359906676926) (lf 1148555359906676926)))) (node (node (node (lf 11208417415) (lf 3293521) (lf 11208417415) (lf 11208417415)) (node (lf 59926403915789) (lf 116558836432926) (lf 59926403915789) (lf 59926403915789)) (node (lf 8117504253868195217548) (lf 9298239982621621616704) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 132506789404841) (lf 846774596413046804) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 918828891648401540) (lf 878288798419763216) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 1499191) (lf 123159127523406) (lf 1499191) (lf 1499191)) (node (lf 123709085524113) (lf 116010825646136) (lf 123709085524113) (lf 123709085524113)) (node (lf 7584194641) (lf 12617777260) (lf 7584194641) (lf 7584194641))) (node (node (lf 3691175955) (lf 1008898686447255592) (lf 3691175955) (lf 3691175955)) (node (lf 4362592287) (lf 1135012667535654940) (lf 4362592287) (lf 4362592287)) (node (lf 16711885013) (lf 9127690248) (lf 16711885013) (lf 16711885013)) (node (lf 136905775554745) (lf 846774597889441834) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 125905692565637) (lf 116557896908816) (lf 125905692565637) (lf 125905692565637)) (node (lf 1630279) (lf 7822347315643144585246) (lf 1630279) (lf 1630279)) (node (lf 1013431976714698912) (lf 846766899428884494) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 3326221) (lf 9003056044246666379320) (lf 3326221) (lf 3326221))))) (node (node (node (node (lf 1138821) (lf 3211569) (lf 134153036005484) (lf 1138821)) (node (lf 3825541159) (lf 7084261372214724771856) (lf 3825541159) (lf 3825541159)) (node (lf 128107132035271) (lf 8855256905078282829868) (lf 128107132035271) (lf 128107132035271)) (node (lf 8929278100447367282850) (lf 1071960074937548814) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 900812293645844612) (lf 3473761) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 909327) (lf 109962706092076) (lf 909327) (lf 909327)) (node (lf 8781650092566125297862) (lf 116009215295500) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 7449976939) (lf 855765300309114900) (lf 7449976939) (lf 7449976939))) (node (node (lf 9346855575561) (lf 12886237248) (lf 9346855575561) (lf 9346855575561)) (node (lf 105015642742935) (lf 756691601501437980) (lf 105015642742935) (lf 105015642742935)) (node (lf 102762974726246480931749908) (lf 5239505895649074839560) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 68727597867093) (lf 765702103854563364) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 1279072873654468620) (lf 1135014321366990912) (lf 1279072873654468620) (lf 1279072873654468620)) (node (lf 140200686117023) (lf 1117005965339246620) (lf 140200686117023) (lf 140200686117023)) (node (lf 1728715) (lf 6272631652368769122316) (lf 1728715) (lf 1728715)) (node (lf 17114816747) (lf 8781587021274110623786) (lf 17114816747) (lf 17114816747)))) (node (node (node (lf 2483101701) (lf 3522875) (lf 134153572876356) (lf 2483101701)) (node (lf 101716168319113) (lf 9150449830861283524624) (lf 101716168319113) (lf 101716168319113)) (node (lf 1663051) (lf 8265006136212335362102) (lf 1663051) (lf 1663051)) (node (lf 16443547813) (lf 801728704534691860) (lf 16443547813) (lf 16443547813))) (node (node (lf 11476885643) (lf 3482023) (lf 11476885643) (lf 11476885643)) (node (lf 3020234769) (lf 136351656640566) (lf 3020234769) (lf 3020234769)) (node (lf 53331750395977) (lf 14966489108) (lf 53331750395977) (lf 53331750395977)) (node (lf 110016824881924623630434348) (lf 855774099891798052) (lf 110016824881924623630434348) (lf 110016824881924623630434348))) (node (node (lf 114909770817677) (lf 16643981379) (lf 114909770817677) (lf 114909770817677)) (node (lf 8120705081) (lf 954855485616750620) (lf 8120705081) (lf 8120705081)) (node (lf 974931) (lf 81372987424776) (lf 974931) (lf 974931)) (node (lf 1117027414004498644) (lf 1098981674178215972) (lf 1117027414004498644) (lf 1117027414004498644))) (node (node (lf 8191075032088930599054) (lf 1135019269370642508) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 106115624304824) (lf 7600815249972386922526) (lf 106115624304824) (lf 106115624304824)) (node (lf 6241755165) (lf 846777894411108364) (lf 6241755165) (lf 6241755165)) (node (lf 139104597278908) (lf 1098981675117740082) (lf 139104597278908) (lf 139104597278908)))) (node (node (node (lf 13221666949) (lf 3457353) (lf 13221666949) (lf 13221666949)) (node (lf 1053936882281627786) (lf 15033171996) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 59928551661581) (lf 9298077853035035983936) (lf 59928551661581) (lf 59928551661581)) (node (lf 1908841) (lf 846767999343181844) (lf 1908841) (lf 1908841))) (node (node (lf 95117487743115) (lf 3506557) (lf 95117487743115) (lf 95117487743115)) (node (lf 3825623061) (lf 131954818023496) (lf 3825623061) (lf 3825623061)) (node (lf 132505178595529) (lf 1826976) (lf 132505178595529) (lf 132505178595529)) (node (lf 1144046262788374758) (lf 1071950180540858410) (lf 1144046262788374758) (lf 1144046262788374758))) (node (node (lf 1946329093) (lf 116561319460892) (lf 1946329093) (lf 1946329093)) (node (lf 1414197357364789274) (lf 954863182198259740) (lf 1414197357364789274) (lf 1414197357364789274)) (node (lf 1630359) (lf 9002839845076273135624) (lf 1630359) (lf 1630359)) (node (lf 17114783927) (lf 101166210285606) (lf 17114783927) (lf 17114783927))) (node (node (lf 319523) (lf 1135043458626453624) (lf 319523) (lf 319523)) (node (lf 125907840344261) (lf 9297978755151535980574) (lf 125907840344261) (lf 125907840344261)) (node (lf 1826975) (lf 720657313769357326) (lf 1826975) (lf 1826975)) (node (lf 3293443) (lf 12617973816) (lf 3293443) (lf 3293443)))) (node (node (node (lf 40134926016521) (lf 3473749) (lf 40134926016521) (lf 40134926016521)) (node (lf 103915460010125) (lf 138549069316126) (lf 103915460010125) (lf 103915460010125)) (node (lf 990906280989720716) (lf 8265096218100487585864) (lf 990906280989720716) (lf 990906280989720716)) (node (lf 136905372803301) (lf 97866467393556) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 5301739535) (lf 918841536031588368) (lf 5301739535) (lf 5301739535)) (node (lf 93696104730989123407855654) (lf 139651802185806) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 8265082710607389065360) (lf 116012436914256) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 132507124957392) (lf 936856485370658884) (lf 132507124957392) (lf 132507124957392))) (node (node (lf 10671546515) (lf 918841537910636588) (lf 10671546515) (lf 10671546515)) (node (lf 69823350956087) (lf 954873077803057180) (lf 69823350956087) (lf 69823350956087)) (node (lf 1117015867454554312) (lf 846754804666581004) (lf 1117015867454554312) (lf 1117015867454554312)) (node (lf 1121531563521933528) (lf 801734199408476202) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 1026913085091496068) (lf 138548129792016) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 13490512007) (lf 9298113863140357341214) (lf 13490512007) (lf 13490512007)) (node (lf 876647) (lf 747675610717143054) (lf 876647) (lf 876647)) (node (lf 3473693) (lf 134152767569976) (lf 3473693) (lf 3473693))))) (node (node (node (node (lf 1138823) (lf 3424565) (lf 107764890763326) (lf 1138823)) (node (lf 3825541157) (lf 9150359758868735950864) (lf 3825541157) (lf 3825541157)) (node (lf 128107132035269) (lf 9371846803936382615596) (lf 128107132035269) (lf 128107132035269)) (node (lf 7047258181) (lf 104463134605326) (lf 7047258181) (lf 7047258181))) (node (node (lf 1006739467) (lf 3162467) (lf 1006739467) (lf 1006739467)) (node (lf 7449436175) (lf 123156845821996) (lf 7449436175) (lf 7449436175)) (node (lf 8781650092016033906830) (lf 116011094360078) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16846282987) (lf 9002893894868871446548) (lf 16846282987) (lf 16846282987))) (node (node (lf 1140957193) (lf 13691805772) (lf 1140957193) (lf 1140957193)) (node (lf 9076653869361651925142) (lf 900806791724777500) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 121510330671253) (lf 7010393326728413020168) (lf 121510330671253) (lf 121510330671253)) (node (lf 8389566549) (lf 7010564478907416199204) (lf 8389566549) (lf 8389566549))) (node (node (lf 10551960965571011592206) (lf 927851487487967304) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 1144019871287656606) (lf 1117009263874179100) (lf 1144019871287656606) (lf 1144019871287656606)) (node (lf 1663131) (lf 8781397853597086302220) (lf 1663131) (lf 1663131)) (node (lf 1711436586065756268) (lf 11409391658) (lf 1711436586065756268) (lf 1711436586065756268)))) (node (node (node (lf 4630618117) (lf 3440961) (lf 130855843250256) (lf 4630618117)) (node (lf 828755251310133384) (lf 8855446040869469945872) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 13758980235) (lf 9298059833138968330294) (lf 13758980235) (lf 13758980235)) (node (lf 7047274535) (lf 882793497827508244) (lf 7047274535) (lf 7047274535))) (node (node (lf 42333143932939) (lf 3408249) (lf 42333143932939) (lf 42333143932939)) (node (lf 7583637521) (lf 112163071557696) (lf 7583637521) (lf 7583637521)) (node (lf 53331750395921) (lf 116010423418930) (lf 53331750395921) (lf 53331750395921)) (node (lf 69826572574799) (lf 11007164452) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 936836693155233932) (lf 17046986878) (lf 936836693155233932) (lf 936836693155233932)) (node (lf 106115288719529) (lf 1134999473395925020) (lf 106115288719529) (lf 106115288719529)) (node (lf 581655) (lf 10738532360) (lf 581655) (lf 581655)) (node (lf 8523817079) (lf 107763145932836) (lf 8523817079) (lf 8523817079))) (node (node (lf 8191210140077751713934) (lf 1008922877850550356) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 106115490054304) (lf 7379472335485979164702) (lf 106115490054304) (lf 106115490054304)) (node (lf 16980386013) (lf 882808890453426188) (lf 16980386013) (lf 16980386013)) (node (lf 14093884496544365527102) (lf 855781792983531570) (lf 14093884496544365527102) (lf 14093884496544365527102)))) (node (node (node (lf 2617368583) (lf 3457357) (lf 2617368583) (lf 2617368583)) (node (lf 3020251173) (lf 17046683676) (lf 3020251173) (lf 3020251173)) (node (lf 100344827939107644646129676) (lf 9371873836529263165504) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 62129453998121) (lf 91269397528596) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 112709673787525) (lf 3408255) (lf 112709673787525) (lf 112709673787525)) (node (lf 7852154901) (lf 113263388508236) (lf 7852154901) (lf 7852154901)) (node (lf 132505178595473) (lf 1004407181917274154) (lf 132505178595473) (lf 132505178595473)) (node (lf 1144045712696983758) (lf 103366039699506) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 10000416900) (lf 136350381572124) (lf 10000416900) (lf 10000416900)) (node (lf 12886450348) (lf 1144014369366392860) (lf 12886450348) (lf 12886450348)) (node (lf 6510288981) (lf 936852085713534984) (lf 6510288981) (lf 6510288981)) (node (lf 66528306077753) (lf 107763280150566) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 1368227) (lf 86871082516496) (lf 1368227) (lf 1368227)) (node (lf 125908377247941) (lf 7600923336363444011038) (lf 125908377247941) (lf 125908377247941)) (node (lf 1585320401457348696) (lf 9002677718788222386190) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3211529) (lf 8781505964177399201848) (lf 3211529) (lf 3211529)))) (node (node (node (lf 9740205152083120300038) (lf 3408215) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 103365704237196) (lf 105564391079976) (lf 103365704237196) (lf 103365704237196)) (node (lf 100948774286038799349235726) (lf 8855392031758801862734) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 136904835899561) (lf 828743702544842772) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 113809185431691) (lf 1144021517400522768) (lf 113809185431691) (lf 113809185431691)) (node (lf 101717107957927) (lf 138552693194836) (lf 101717107957927) (lf 101717107957927)) (node (lf 8855446076609772716176) (lf 1728700) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 132507124957392) (lf 13959954512) (lf 132507124957392) (lf 132507124957392))) (node (node (lf 12282159239) (lf 900827140072210486) (lf 12282159239) (lf 12282159239)) (node (lf 516151) (lf 1135017065582231580) (lf 516151) (lf 516151)) (node (lf 1007699) (lf 78074720927756) (lf 1007699) (lf 1007699)) (node (lf 1121531562716496056) (lf 7010591503803715354666) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 88859811120682653817520134) (lf 774698303697944592) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 8486430125394151096454) (lf 9298275992726942973982) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1990885) (lf 846770197963816974) (lf 1990885) (lf 1990885)) (node (lf 3408159) (lf 1071961177536184382) (lf 3408159) (lf 3408159))))) (node (node (node (node (lf 1204363) (lf 3408183) (lf 127556100358206) (lf 1204363)) (node (lf 7046897705) (lf 8264961079325340647440) (lf 7046897705) (lf 7046897705)) (node (lf 128107668971721) (lf 8265096202707324796972) (lf 128107668971721) (lf 128107668971721)) (node (lf 7315693605) (lf 114358739402766) (lf 7315693605) (lf 7315693605))) (node (node (lf 5033287691) (lf 3228009) (lf 5033287691) (lf 5033287691)) (node (lf 368657) (lf 139649520484396) (lf 368657) (lf 368657)) (node (lf 62127843434573) (lf 122606285127700) (lf 62127843434573) (lf 62127843434573)) (node (lf 15772246187) (lf 1098959680724369428) (lf 15772246187) (lf 15772246187))) (node (node (lf 79724190736521) (lf 15033172003) (lf 79724190736521) (lf 79724190736521)) (node (lf 1515577) (lf 1008893184392282140) (lf 1515577) (lf 1515577)) (node (lf 9003002018649834406036) (lf 6789041405042750504968) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 139104664576213) (lf 7010591500505180471332) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 86441664369572064459407374) (lf 1117002671837872200) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 1581121) (lf 1144037459110920220) (lf 1581121) (lf 1581121)) (node (lf 6510321749) (lf 846770197829599244) (lf 6510321749) (lf 6510321749)) (node (lf 1711436585663037532) (lf 8560118010396182773810) (lf 1711436585663037532) (lf 1711436585663037532)))) (node (node (node (lf 9463472261) (lf 3178821) (lf 15972810860) (lf 9463472261)) (node (lf 1044936279962452104) (lf 11274616860) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 1679437) (lf 8265096208204882935862) (lf 1679437) (lf 1679437)) (node (lf 15638257863) (lf 10738630676) (lf 15638257863) (lf 15638257863))) (node (node (lf 42333143932933) (lf 3506553) (lf 42333143932933) (lf 42333143932933)) (node (lf 450611) (lf 131954281152576) (lf 450611) (lf 450611)) (node (lf 62127843385361) (lf 122608298491966) (lf 62127843385361) (lf 62127843385361)) (node (lf 140203907735787) (lf 1098969579281874982) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 10134659219) (lf 107213926793244) (lf 10134659219) (lf 10134659219)) (node (lf 105565532897448) (lf 918828887084204060) (lf 105565532897448) (lf 105565532897448)) (node (lf 1827033) (lf 90169080578056) (lf 1827033) (lf 1827033)) (node (lf 7986798647) (lf 6567806593440074252326) (lf 7986798647) (lf 7986798647))) (node (node (lf 123708011454609) (lf 1144030866671910996) (lf 123708011454609) (lf 123708011454609)) (node (lf 1663171) (lf 9150359766565317345310) (lf 1663171) (lf 1663171)) (node (lf 1135030266232471756) (lf 104463000387596) (lf 1135030266232471756) (lf 1135030266232471756)) (node (lf 140204578824383) (lf 1098976173398786098) (lf 140204578824383) (lf 140204578824383)))) (node (node (node (lf 13355786375) (lf 3440975) (lf 13355786375) (lf 13355786375)) (node (lf 59926403964941) (lf 105563719991326) (lf 59926403964941) (lf 59926403964941)) (node (lf 112713566560397) (lf 8855446067257749012544) (lf 112713566560397) (lf 112713566560397)) (node (lf 108807751488355205487591464) (lf 765693307761541140) (lf 108807751488355205487591464) (lf 108807751488355205487591464))) (node (node (lf 918813498284261508) (lf 3539327) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 7852040213) (lf 136353133035596) (lf 7852040213) (lf 7852040213)) (node (lf 132506252353741) (lf 116010422992946) (lf 132506252353741) (lf 132506252353741)) (node (lf 7584211053) (lf 1044936279357980728) (lf 7584211053) (lf 7584211053))) (node (node (lf 116558232961156) (lf 139651063988252) (lf 116558232961156) (lf 116558232961156)) (node (lf 138551351550124) (lf 954868679756480540) (lf 138551351550124) (lf 138551351550124)) (node (lf 8120967257) (lf 104462731952136) (lf 8120967257) (lf 8120967257)) (node (lf 113643491687329514818043960) (lf 1071947978162143270) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 3020234789) (lf 105562780467216) (lf 3020234789) (lf 3020234789)) (node (lf 7822338331541218279556) (lf 9298023791147809767454) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 123709622460577) (lf 855771899660582926) (lf 123709622460577) (lf 123709622460577)) (node (lf 3178765) (lf 8560226100085774745656) (lf 3178765) (lf 3178765)))) (node (node (node (lf 110512261111943) (lf 3391835) (lf 110512261111943) (lf 110512261111943)) (node (lf 516139) (lf 116559507521576) (lf 516139) (lf 516139)) (node (lf 131405666967755) (lf 9298167936022699835476) (lf 131405666967755) (lf 131405666967755)) (node (lf 136904835670185) (lf 855787293226024980) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 113810124955787) (lf 13087522846) (lf 113810124955787) (lf 113810124955787)) (node (lf 105015777091735) (lf 138553498501216) (lf 105015777091735) (lf 105015777091735)) (node (lf 1990867) (lf 14966833214) (lf 1990867) (lf 1990867)) (node (lf 16846332147) (lf 16375873652) (lf 16846332147) (lf 16846332147))) (node (node (lf 237595) (lf 900825489529700416) (lf 237595) (lf 237595)) (node (lf 1040447) (lf 1008918473160097820) (lf 1040447) (lf 1040447)) (node (lf 104576584825608356753915930) (lf 666609717912698892) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 1024123) (lf 855787294702420010) (lf 1024123) (lf 1024123))) (node (node (lf 1035927981128999074) (lf 918813493921284112) (lf 1035927981128999074) (lf 1035927981128999074)) (node (lf 57729259970569) (lf 8265096200508301541416) (lf 57729259970569) (lf 57729259970569)) (node (lf 1990887) (lf 6789203537927871021070) (lf 1990887) (lf 1990887)) (node (lf 3522847) (lf 1044942878306795588) (lf 3522847) (lf 3522847)))))) (node (node (node (node (node (lf 90117) (lf 3326245) (lf 1098992670905106512) (lf 90117)) (node (lf 2751782949) (lf 1134986279256293392) (lf 2751782949) (lf 2751782949)) (node (lf 99135754527527676485861384) (lf 7527091331768779194412) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 1925283) (lf 101164599672846) (lf 1925283) (lf 1925283))) (node (node (lf 756683911430455428) (lf 3375457) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 909351) (lf 139649252048936) (lf 909351) (lf 909351)) (node (lf 113813078204559) (lf 9298276029010826690656) (lf 113813078204559) (lf 113813078204559)) (node (lf 9150666052579047833768) (lf 12617678868) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 927828394321764486) (lf 12215148598) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 105015642841239) (lf 138555109113976) (lf 105015642841239) (lf 105015642841239)) (node (lf 102762974726248130400632900) (lf 13959323728) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 2007157) (lf 6567806592340562624548) (lf 2007157) (lf 2007157))) (node (node (lf 1279038238836817932) (lf 1008913531800387648) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 8523341855) (lf 954876376337989660) (lf 8523341855) (lf 8523341855)) (node (lf 1810587) (lf 103364831576076) (lf 1810587) (lf 1810587)) (node (lf 16980599027) (lf 9002866885365735079978) (lf 16980599027) (lf 16980599027)))) (node (node (node (lf 7158066364012550996100) (lf 3391803) (lf 114362363281476) (lf 7158066364012550996100)) (node (lf 101716168335497) (lf 7600923328666862616592) (lf 101716168335497) (lf 101716168335497)) (node (lf 8560262138234951729288) (lf 9372062976718496792620) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 15638241477) (lf 738678309751390228) (lf 15638241477) (lf 15638241477))) (node (node (lf 10403045515) (lf 3309933) (lf 10403045515) (lf 10403045515)) (node (lf 532497) (lf 116560447045686) (lf 532497) (lf 532497)) (node (lf 62128917192783) (lf 950367283447365652) (lf 62128917192783) (lf 62128917192783)) (node (lf 68726792233005) (lf 801730904363253796) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 114909770817679) (lf 16107724912) (lf 114909770817679) (lf 114909770817679)) (node (lf 66524816023607) (lf 819747494782369820) (lf 66524816023607) (lf 66524816023607)) (node (lf 974937) (lf 6124985639985762959368) (lf 974937) (lf 974937)) (node (lf 9298276040563618513108) (lf 1044938478649671716) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 105014166282383) (lf 1008918479804039244) (lf 105014166282383) (lf 105014166282383)) (node (lf 106115691389089) (lf 1144050653250650140) (lf 106115691389089) (lf 106115691389089)) (node (lf 8389369941) (lf 7010564465713276665868) (lf 8389369941) (lf 8389369941)) (node (lf 1139548161054572732) (lf 855787295239290930) (lf 1139548161054572732) (lf 1139548161054572732)))) (node (node (node (lf 11074117765) (lf 3375433) (lf 11074117765) (lf 11074117765)) (node (lf 129204227498123) (lf 13690830876) (lf 129204227498123) (lf 129204227498123)) (node (lf 59928820162629) (lf 8265060184905422045248) (lf 59928820162629) (lf 59928820162629)) (node (lf 16577781927) (lf 9002749779680795328532) (lf 16577781927) (lf 16577781927))) (node (node (lf 81000834017453136398098442) (lf 3416479) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 133052920774802) (lf 113263120072776) (lf 133052920774802) (lf 133052920774802)) (node (lf 132505178595533) (lf 134155385176180) (lf 132505178595533) (lf 132505178595533)) (node (lf 140203773485263) (lf 882798996190953514) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 7748434236364146507923) (lf 112161125400604) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 4228276267) (lf 864791188308672540) (lf 4228276267) (lf 4228276267)) (node (lf 2023635) (lf 6567806576947399835656) (lf 2023635) (lf 2023635)) (node (lf 17114783987) (lf 8781451911086266007590) (lf 17114783987) (lf 17114783987))) (node (node (lf 1008911880453079184) (lf 1144037463741677664) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 97926681115941660810297348) (lf 7600878300367170224158) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1843423) (lf 9396125708) (lf 1843423) (lf 1843423)) (node (lf 1148553160883421374) (lf 936852088934760504) (lf 1148553160883421374) (lf 1148553160883421374)))) (node (node (node (lf 13356032135) (lf 3375445) (lf 13356032135) (lf 13356032135)) (node (lf 103915460059301) (lf 123155906297886) (lf 103915460059301) (lf 103915460059301)) (node (lf 936861435992506508) (lf 9372026958916594040896) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 136904835915977) (lf 7010564470111323176980) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 1171471) (lf 819744752043212816) (lf 1171471) (lf 1171471)) (node (lf 34638441930791) (lf 131955220676686) (lf 34638441930791) (lf 34638441930791)) (node (lf 132505178546321) (lf 14161477688) (lf 132505178546321) (lf 132505178546321)) (node (lf 7584161873) (lf 1540256) (lf 7584161873) (lf 7584161873))) (node (node (lf 2080563207) (lf 1008913530189774888) (lf 2080563207) (lf 2080563207)) (node (lf 8523358271) (lf 1144019866924613660) (lf 8523358271) (lf 8523358271)) (node (lf 15101272265) (lf 720654015100207116) (lf 15101272265) (lf 15101272265)) (node (lf 136905641238745) (lf 7010564482205951082538) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 774711505958748292) (lf 123154966773776) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 5302198343) (lf 9150512888952648220702) (lf 5302198343) (lf 5302198343)) (node (lf 1013431976446263456) (lf 90169483231246) (lf 1013431976446263456) (lf 1013431976446263456)) (node (lf 3375389) (lf 127555697705016) (lf 3375389) (lf 3375389))))) (node (node (node (node (lf 1204357) (lf 3244337) (lf 1540204) (lf 1204357)) (node (lf 2751782921) (lf 9150296708473952649232) (lf 2751782921) (lf 2751782921)) (node (lf 114912455614601) (lf 9150404810258172526636) (lf 114912455614601) (lf 114912455614601)) (node (lf 1876069) (lf 12617629710) (lf 1876069) (lf 1876069))) (node (node (lf 900812294115631238) (lf 3490145) (lf 900812294115631238) (lf 900812294115631238)) (node (lf 4228210727) (lf 112161729380396) (lf 4228210727) (lf 4228210727)) (node (lf 8191291231262545068174) (lf 950357387305697292) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 7315742795) (lf 9002866873271107174420) (lf 7315742795) (lf 7315742795))) (node (node (lf 1140973581) (lf 12885450816) (lf 1140973581) (lf 1140973581)) (node (lf 135802505322663) (lf 774706000279355420) (lf 135802505322663) (lf 135802505322663)) (node (lf 134704738771141) (lf 720652915320127496) (lf 134704738771141) (lf 134704738771141)) (node (lf 8389599349) (lf 93469494558756) (lf 8389599349) (lf 8389599349))) (node (node (lf 10478164980977407000588) (lf 1144019869408149568) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 140200551833759) (lf 1135020364117164060) (lf 140200551833759) (lf 140200551833759)) (node (lf 2056403) (lf 846766899294666764) (lf 2056403) (lf 2056403)) (node (lf 1144052860663513322) (lf 114360618450986) (lf 1144052860663513322) (lf 1144052860663513322)))) (node (node (node (lf 4630585349) (lf 3350935) (lf 8781695128555888640080) (lf 4630585349)) (node (lf 128105521160357) (lf 9298023783451228373008) (lf 128105521160357) (lf 128105521160357)) (node (lf 5302231115) (lf 9150449851752004452406) (lf 5302231115) (lf 5302231115)) (node (lf 15369543845) (lf 828750302298963988) (lf 15369543845) (lf 15369543845))) (node (node (lf 13624500363) (lf 3506545) (lf 13624500363) (lf 13624500363)) (node (lf 7583670313) (lf 138550679928886) (lf 7583670313) (lf 7583670313)) (node (lf 62127843418185) (lf 116009483894820) (lf 62127843418185) (lf 62127843418185)) (node (lf 110016824868412175078228012) (lf 1044925284241702948) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 114909770817673) (lf 16644595832) (lf 114909770817673) (lf 114909770817673)) (node (lf 8120639529) (lf 1008898681950502940) (lf 8120639529) (lf 8120639529)) (node (lf 679959) (lf 765699906710355976) (lf 679959) (lf 679959)) (node (lf 1135041812513980628) (lf 12617809956) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 8191210140627843104918) (lf 1144026468625399884) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 869299194305118368) (lf 8264898036627138740254) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 8389369885) (lf 828739304498331660) (lf 8389369885) (lf 8389369885)) (node (lf 2089087) (lf 12617924658) (lf 2089087) (lf 2089087)))) (node (node (node (lf 13221798021) (lf 3490121) (lf 13221798021) (lf 13221798021)) (node (lf 1053936882281627786) (lf 16107044892) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 100344827939109294114947140) (lf 8265069192104676802624) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 66528037642343) (lf 7231871355800711905300) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 112709673787531) (lf 3539325) (lf 112709673787531) (lf 112709673787531)) (node (lf 7852204083) (lf 136352864600136) (lf 7852204083) (lf 7852204083)) (node (lf 114912858284177) (lf 14161313828) (lf 114912858284177) (lf 114912858284177)) (node (lf 1080995317913796814) (lf 1098971778305130538) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 46731190509573) (lf 123156241842204) (lf 46731190509573) (lf 46731190509573)) (node (lf 1414197357364723738) (lf 1008906378532012060) (lf 1414197357364723738) (lf 1414197357364723738)) (node (lf 2023575) (lf 101164197019656) (lf 2023575) (lf 2023575)) (node (lf 16577781943) (lf 855787294433984550) (lf 16577781943) (lf 16577781943))) (node (node (lf 352291) (lf 1144050655733727352) (lf 352291) (lf 352291)) (node (lf 112713432342661) (lf 9371765731446508404766) (lf 112713432342661) (lf 112713432342661)) (node (lf 1843297) (lf 6789068429939049660430) (lf 1843297) (lf 1843297)) (node (lf 3350935) (lf 7231979461982978293816) (lf 3350935) (lf 3350935)))) (node (node (node (lf 9740061023700435124228) (lf 3490133) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 846771849111306380) (lf 139648580960286) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 1695823) (lf 9298276015816687157320) (lf 1695823) (lf 1695823)) (node (lf 132506789388489) (lf 7010591491709087449108) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 2080497675) (lf 1080971122617221136) (lf 2080497675) (lf 2080497675)) (node (lf 93696104730989123407855638) (lf 123159530176596) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 8855378520966094717072) (lf 14161510508) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 16175186152) (lf 1044942876427747396) (lf 16175186152) (lf 16175186152))) (node (node (lf 12282159251) (lf 1080971124496269356) (lf 12282159251) (lf 12282159251)) (node (lf 4362592287) (lf 1008916274136809500) (lf 4362592287) (lf 4362592287)) (node (lf 761931) (lf 7010402336126691033100) (lf 761931) (lf 761931)) (node (lf 1121531563521933496) (lf 8781451913285289263146) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 1026915284114751620) (lf 139647641436176) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 15503843527) (lf 8855446048566051340318) (lf 15503843527) (lf 15503843527)) (node (lf 106994141370981130044981282) (lf 8781397854696597929998) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3490077) (lf 936853188714823742) (lf 3490077) (lf 3490077))))) (node (node (node (node (lf 1204359) (lf 3506485) (lf 8781587032269226901566) (lf 1204359)) (node (lf 2751766537) (lf 9371720687753653223440) (lf 2751766537) (lf 2751766537)) (node (lf 114912455598217) (lf 8855355984270085161004) (lf 114912455598217) (lf 114912455598217)) (node (lf 7047258149) (lf 882783599538503694) (lf 7047258149) (lf 7047258149))) (node (node (lf 2885787659) (lf 3195235) (lf 2885787659) (lf 2885787659)) (node (lf 7449403407) (lf 131952938975276) (lf 7449403407) (lf 7449403407)) (node (lf 1712209) (lf 855762000096509966) (lf 1712209) (lf 1712209)) (node (lf 16040943819) (lf 107762072190996) (lf 16040943819) (lf 16040943819))) (node (node (lf 44531361882121) (lf 13826023502) (lf 44531361882121) (lf 44531361882121)) (node (lf 9076626847213796245654) (lf 918821190502694940) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 134704470204565) (lf 76974940848136) (lf 134704470204565) (lf 134704470204565)) (node (lf 7852564565) (lf 801730900873592868) (lf 7852564565) (lf 7852564565))) (node (node (lf 10551960982613777399830) (lf 954873085252239432) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 139650863194270) (lf 1144030862041055260) (lf 139650863194270) (lf 139650863194270)) (node (lf 2056347) (lf 91268860657676) (lf 2056347) (lf 2056347)) (node (lf 1711436586065756252) (lf 130853293113386) (lf 1711436586065756252) (lf 1711436586065756252)))) (node (node (node (lf 2483200005) (lf 3506497) (lf 15570141288) (lf 2483200005)) (node (lf 1044936279962468516) (lf 9298239956233342550032) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 15772278987) (lf 8265069186607118663734) (lf 15772278987) (lf 15772278987)) (node (lf 7449927719) (lf 1044923084413141012) (lf 7449927719) (lf 7449927719))) (node (node (lf 24740957921293) (lf 3424633) (lf 24740957921293) (lf 24740957921293)) (node (lf 7583834129) (lf 113262583201856) (lf 7583834129) (lf 7583834129)) (node (lf 62127843418129) (lf 122607493185586) (lf 62127843418129) (lf 62127843418129)) (node (lf 8523751535) (lf 765703206855852070) (lf 8523751535) (lf 8523751535))) (node (node (lf 936836693155233928) (lf 17047249022) (lf 936836693155233928) (lf 936836693155233928)) (node (lf 136902151184567) (lf 1144006672784883740) (lf 136902151184567) (lf 136902151184567)) (node (lf 974871) (lf 6125057697579801018376) (lf 974871) (lf 974871)) (node (lf 8121147447) (lf 127554355527716) (lf 8121147447) (lf 8121147447))) (node (node (lf 106113677910161) (lf 1080980471888609364) (lf 106113677910161) (lf 106113677910161)) (node (lf 565315) (lf 7527046288075924013086) (lf 565315) (lf 565315)) (node (lf 14832804045) (lf 103363489136652) (lf 14832804045) (lf 14832804045)) (node (lf 14093884494345342271550) (lf 9002866889763781591090) (lf 14093884494345342271550) (lf 14093884494345342271550)))) (node (node (node (lf 9597689991) (lf 3490125) (lf 9597689991) (lf 9597689991)) (node (lf 3020251149) (lf 92369580261406) (lf 3020251149) (lf 3020251149)) (node (lf 100344827939109294114897932) (lf 8265096213702441074752) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 66527500509225) (lf 6567806583544469602324) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 112711552868493) (lf 3441023) (lf 112711552868493) (lf 112711552868493)) (node (lf 3825508373) (lf 116561923440716) (lf 3825508373) (lf 3825508373)) (node (lf 123709085556937) (lf 14161362986) (lf 123709085556937) (lf 123709085556937)) (node (lf 1974385) (lf 855781796473192498) (lf 1974385) (lf 1974385))) (node (node (lf 116558232961156) (lf 136352529055772) (lf 116558232961156) (lf 116558232961156)) (node (lf 16913006781) (lf 900825483422728220) (lf 16913006781) (lf 16913006781)) (node (lf 5973385289) (lf 1044938476770623496) (lf 5973385289) (lf 5973385289)) (node (lf 13872496543863466164312) (lf 8781587019075087368230) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 1400995) (lf 92368640737296) (lf 1400995) (lf 1400995)) (node (lf 117111747289221) (lf 7822284265248361283614) (lf 117111747289221) (lf 117111747289221)) (node (lf 1585320401457348688) (lf 81373390077966) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3227913) (lf 9002866893062316474424) (lf 3227913) (lf 3227913)))) (node (node (node (lf 9740205152083120300036) (lf 3424599) (lf 9740205152083120300036) (lf 9740205152083120300036)) (node (lf 846771849111306380) (lf 109962437656616) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 100949364644900102929465358) (lf 9371900865823608832078) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 136905372803273) (lf 8781478922788425629716) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 87420906365063) (lf 1335324) (lf 87420906365063) (lf 87420906365063)) (node (lf 101717107957911) (lf 139652204838996) (lf 101717107957911) (lf 101717107957911)) (node (lf 696403) (lf 1540191) (lf 696403) (lf 696403)) (node (lf 16175136976) (lf 15570567272) (lf 16175136976) (lf 16175136976))) (node (node (lf 819742003734659206) (lf 918841538581725238) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 4228309023) (lf 1144024264971190300) (lf 4228309023) (lf 4228309023)) (node (lf 1007691) (lf 720657313635139596) (lf 1007691) (lf 1007691)) (node (lf 1121530463204868280) (lf 828755797172748330) (lf 1121530463204868280) (lf 1121530463204868280))) (node (node (lf 100616656707719) (lf 819734300642738192) (lf 100616656707719) (lf 100616656707719)) (node (lf 1646665) (lf 8265006128515753967656) (lf 1646665) (lf 1646665)) (node (lf 1876163) (lf 7674611224670521081870) (lf 1876163) (lf 1876163)) (node (lf 3440927) (lf 1098982775300456510) (lf 3440927) (lf 3440927))))) (node (node (node (node (lf 1335435) (lf 3424567) (lf 1098982770468552766) (lf 1335435)) (node (lf 7046766601) (lf 8855256889685120040976) (lf 7046766601) (lf 7046766601)) (node (lf 128107132035209) (lf 9150539918246993887276) (lf 128107132035209) (lf 128107132035209)) (node (lf 7852564549) (lf 1071934784022609934) (lf 7852564549) (lf 7852564549))) (node (node (lf 9597722763) (lf 3309929) (lf 9597722763) (lf 9597722763)) (node (lf 925741) (lf 105565330604086) (lf 925741) (lf 925741)) (node (lf 44535523155985) (lf 950357387842568212) (lf 44535523155985) (lf 44535523155985)) (node (lf 1126030764498567338) (lf 9932996628) (lf 1126030764498567338) (lf 1126030764498567338))) (node (node (lf 88520417992845) (lf 15033720928) (lf 88520417992845) (lf 88520417992845)) (node (lf 4362543159) (lf 1080950779503951900) (lf 4362543159) (lf 4362543159)) (node (lf 9002984002601856041108) (lf 846754804398145544) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 139104933028069) (lf 8560118002699601379364) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 88521357615247) (lf 1135017070347386952) (lf 88521357615247) (lf 88521357615247)) (node (lf 4362592313) (lf 1117024657037197340) (lf 4362592313) (lf 4362592313)) (node (lf 6510321741) (lf 765688909715030028) (lf 6510321741) (lf 6510321741)) (node (lf 139105067245757) (lf 828760195219259442) (lf 139105067245757) (lf 139105067245757)))) (node (node (node (lf 10000343173) (lf 3195205) (lf 16375513196) (lf 10000343173)) (node (lf 1400875) (lf 11543085084) (lf 1400875) (lf 1400875)) (node (lf 44535388921925) (lf 9150593966940080570422) (lf 44535388921925) (lf 44535388921925)) (node (lf 15638257831) (lf 6567779561946705330196) (lf 15638257831) (lf 15638257831))) (node (node (lf 42334217805837) (lf 3187075) (lf 42334217805837) (lf 42334217805837)) (node (lf 133602945163411) (lf 136352327729216) (lf 133602945163411) (lf 133602945163411)) (node (lf 62128917192721) (lf 116011631378500) (lf 62128917192721) (lf 62128917192721)) (node (lf 132507192090831) (lf 11141382182) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 10403094675) (lf 107214597963804) (lf 10403094675) (lf 10403094675)) (node (lf 1116998273120780456) (lf 954857684640038940) (lf 1116998273120780456) (lf 1116998273120780456)) (node (lf 1777863) (lf 6789149491433807593480) (lf 1777863) (lf 1777863)) (node (lf 16712130803) (lf 6789167522324991524902) (lf 16712130803) (lf 16712130803))) (node (node (lf 105563922088080) (lf 1080987068958376032) (lf 105563922088080) (lf 105563922088080)) (node (lf 1613893) (lf 9371720695450234617886) (lf 1613893) (lf 1613893)) (node (lf 794719) (lf 107761535320076) (lf 794719) (lf 794719)) (node (lf 140204310388927) (lf 11946262578) (lf 140204310388927) (lf 140204310388927)))) (node (node (node (lf 10134610055) (lf 3457359) (lf 10134610055) (lf 10134610055)) (node (lf 3020201997) (lf 109961766567966) (lf 3020201997) (lf 3020201997)) (node (lf 114912724033677) (lf 9150593972437638709312) (lf 114912724033677) (lf 114912724033677)) (node (lf 108807751488355205353373736) (lf 9002776801278559600660) (lf 108807751488355205353373736) (lf 108807751488355205353373736))) (node (node (lf 7527046280383705464964) (lf 13087408144) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 1387139474911428628) (lf 138552156323916) (lf 1387139474911428628) (lf 1387139474911428628)) (node (lf 123709085556881) (lf 14161428530) (lf 123709085556881) (lf 123709085556881)) (node (lf 7584211049) (lf 1098979474886524984) (lf 7584211049) (lf 7584211049))) (node (node (lf 14228299908) (lf 878307491057238046) (lf 14228299908) (lf 14228299908)) (node (lf 1564735) (lf 1008911876090232860) (lf 1564735) (lf 1564735)) (node (lf 8120901705) (lf 107761266884616) (lf 8120901705) (lf 8120901705)) (node (lf 13872496543862660726840) (lf 11140956198) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 88255274378863047984037892) (lf 109960827043856) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 8412634141899923931268) (lf 9371810767442782191646) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1013431976714764496) (lf 1071944681774759950) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 3195149) (lf 936849884811231288) (lf 3195149) (lf 3195149)))) (node (node (node (lf 92918464454789) (lf 3473755) (lf 92918464454789) (lf 92918464454789)) (node (lf 352271) (lf 123156577386536) (lf 352271) (lf 352271)) (node (lf 131405666967751) (lf 9371954912317672259668) (lf 131405666967751) (lf 131405666967751)) (node (lf 9150666052579048063176) (lf 936852086518841364) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 711647915559436422) (lf 11275624488) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 135802505339063) (lf 139653010145376) (lf 135802505339063) (lf 135802505339063)) (node (lf 1728659) (lf 936856480203276356) (lf 1728659) (lf 1728659)) (node (lf 16443662515) (lf 6789149506826970382372) (lf 16443662515) (lf 16443662515))) (node (node (lf 253979) (lf 900827140743299136) (lf 253979) (lf 253979)) (node (lf 8523341855) (lf 1080976068271767580) (lf 8523341855) (lf 8523341855)) (node (lf 1827037) (lf 81373255860236) (lf 1827037) (lf 1827037)) (node (lf 1040507) (lf 936852087995236394) (lf 1040507) (lf 1040507))) (node (node (lf 1035920284480454790) (lf 927820693310242832) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 57729796874249) (lf 9150539916047970631720) (lf 57729796874249) (lf 57729796874249)) (node (lf 1892547) (lf 846774596010393614) (lf 1892547) (lf 1892547)) (node (lf 3178789) (lf 107764756873284) (lf 3178789) (lf 3178789)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3162407) (lf 13960183888) (lf 77978150488493595035746308)) (node (lf 22542605918217) (lf 1143993478645252112) (lf 22542605918217) (lf 22542605918217)) (node (lf 114912455614661) (lf 7822239236948668891180) (lf 114912455614661) (lf 114912455614661)) (node (lf 1990851) (lf 855787292823371790) (lf 1990851) (lf 1990851))) (node (node (lf 900799099506311300) (lf 3408225) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 516111) (lf 100067101294636) (lf 516111) (lf 516111)) (node (lf 131405532717199) (lf 1826899) (lf 131405532717199) (lf 131405532717199)) (node (lf 9150666052578913616040) (lf 7231979442191768993812) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 927828394254614662) (lf 13087719478) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 135802505322675) (lf 139654620758136) (lf 135802505322675) (lf 135802505322675)) (node (lf 102762089264516544363790356) (lf 134154579509356) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 66528306159701) (lf 846770199440212004) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 10478164980977407000588) (lf 1080971125838446656) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 106115691372703) (lf 1008919572671741980) (lf 106115691372703) (lf 106115691372703)) (node (lf 1827019) (lf 87970326347788) (lf 1827019) (lf 1827019)) (node (lf 16980599019) (lf 104465013653546) (lf 16980599019) (lf 16980599019)))) (node (node (node (lf 872488965) (lf 3440955) (lf 127556503011396) (lf 872488965)) (node (lf 128105521160359) (lf 8265006115321614434320) (lf 128105521160359) (lf 128105521160359)) (node (lf 8560262142083443769480) (lf 7379562420672666271798) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 15638241445) (lf 747685509006147604) (lf 15638241445) (lf 15638241445))) (node (node (lf 11476787339) (lf 3342701) (lf 11476787339) (lf 11476787339)) (node (lf 925761) (lf 123157516910646) (lf 925761) (lf 925761)) (node (lf 53331750412305) (lf 116008409726996) (lf 53331750412305) (lf 53331750412305)) (node (lf 110016824881924623630630956) (lf 828752502127525924) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 88520417976457) (lf 16643981347) (lf 88520417976457) (lf 88520417976457)) (node (lf 66524279136297) (lf 864783491727163420) (lf 66524279136297) (lf 66524279136297)) (node (lf 729111) (lf 6789068426640514777096) (lf 729111) (lf 729111)) (node (lf 1135043461982863588) (lf 103365099749412) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 105014032031887) (lf 1080976073842098252) (lf 105014032031887) (lf 105014032031887)) (node (lf 106115557171361) (lf 1144052852273938460) (lf 106115557171361) (lf 106115557171361)) (node (lf 6241820701) (lf 801717706734059532) (lf 6241820701) (lf 6241820701)) (node (lf 139104999932092) (lf 103366039273522) (lf 139104999932092) (lf 139104999932092)))) (node (node (node (lf 13221601413) (lf 3408201) (lf 13221601413) (lf 13221601413)) (node (lf 94569476931722) (lf 13825064988) (lf 94569476931722) (lf 94569476931722)) (node (lf 44535388872717) (lf 8855355995265201438784) (lf 44535388872717) (lf 44535388872717)) (node (lf 15503777959) (lf 90169885884436) (lf 15503777959) (lf 15503777959))) (node (node (lf 81000834017453136196747268) (lf 3441021) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 1089971177395601554) (lf 116561655005256) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 114912858316945) (lf 1310803) (lf 114912858316945) (lf 114912858316945)) (node (lf 140203773452495) (lf 1044928582776586282) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 1220629) (lf 112163272884252) (lf 1220629) (lf 1220629)) (node (lf 1414164371210584090) (lf 900819985864507420) (lf 1414164371210584090) (lf 1414164371210584090)) (node (lf 1728663) (lf 93467615510536) (lf 1728663) (lf 1728663)) (node (lf 16577880247) (lf 8560118003799113007142) (lf 16577880247) (lf 16577880247))) (node (node (lf 123158188531856) (lf 1117024662070427760) (lf 123158188531856) (lf 123158188531856)) (node (lf 97926681115943859833552900) (lf 8264961087021922041886) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1827023) (lf 130851279847436) (lf 1827023) (lf 1827023)) (node (lf 9408965512754617893054) (lf 1044938479991849016) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 7305658333200028598407) (lf 3391829) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 95119232770189) (lf 131951999451166) (lf 95119232770189) (lf 95119232770189)) (node (lf 990906280989769868) (lf 9298276011418640646208) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 136904835915945) (lf 801722104780570644) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 2080514063) (lf 878301992559493136) (lf 2080514063) (lf 2080514063)) (node (lf 34638307680295) (lf 136353267253326) (lf 34638307680295) (lf 34638307680295)) (node (lf 132506252353681) (lf 14966784056) (lf 132506252353681) (lf 132506252353681)) (node (lf 13577312605488510992464) (lf 1044939577892864062) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 3691241495) (lf 819749701120606252) (lf 3691241495) (lf 3691241495)) (node (lf 4362592311) (lf 918844280247222300) (lf 4362592311) (lf 4362592311)) (node (lf 16711950553) (lf 6124958620587021942796) (lf 16711950553) (lf 16711950553)) (node (lf 136905641238713) (lf 7231925411090868355114) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 1026915284316102818) (lf 131951059927056) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 13893181639) (lf 8265096195010743402526) (lf 13893181639) (lf 13893181639)) (node (lf 843877) (lf 6789149494732342476814) (lf 843877) (lf 843877)) (node (lf 3391773) (lf 1098979471933669432) (lf 3391773) (lf 3391773))))) (node (node (node (node (lf 1335429) (lf 3375413) (lf 15973449838) (lf 1335429)) (node (lf 7046766631) (lf 6715389541134645952528) (lf 7046766631) (lf 7046766631)) (node (lf 128106595147913) (lf 9371765739143089799212) (lf 128106595147913) (lf 128106595147913)) (node (lf 7315726437) (lf 7674701296663068655630) (lf 7315726437) (lf 7315726437))) (node (node (lf 900812294115631236) (lf 3514795) (lf 900812294115631236) (lf 900812294115631236)) (node (lf 2886000655) (lf 113261241024556) (lf 2886000655) (lf 2886000655)) (node (lf 8781650092566125297806) (lf 950360685840629772) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 7315742763) (lf 104463537258516) (lf 7315742763) (lf 7315742763))) (node (node (lf 1140973577) (lf 13087801408) (lf 1140973577) (lf 1140973577)) (node (lf 7010591510958326464662) (lf 819741997224149020) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 119311307415701) (lf 6124949611188743929864) (lf 119311307415701) (lf 119311307415701)) (node (lf 8121131109) (lf 6789203550022498926628) (lf 8121131109) (lf 8121131109))) (node (node (lf 1279072873654419468) (lf 1144021520621748288) (lf 1279072873654419468) (lf 1279072873654419468)) (node (lf 105565935550622) (lf 1144027563506122780) (lf 105565935550622) (lf 105565935550622)) (node (lf 1728667) (lf 738667311950757900) (lf 1728667) (lf 1728667)) (node (lf 2072701) (lf 127554758180906) (lf 2072701) (lf 2072701)))) (node (node (node (lf 1409392645) (lf 3375425) (lf 127557308317776) (lf 1409392645)) (node (lf 128104447385737) (lf 9371810759746200797200) (lf 128104447385737) (lf 128104447385737)) (node (lf 13893214411) (lf 9371810780636921724982) (lf 13893214411) (lf 13893214411)) (node (lf 1099005867796758692) (lf 103364831641620) (lf 1099005867796758692) (lf 1099005867796758692))) (node (node (lf 7453250302387237781643) (lf 3252619) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 7583670289) (lf 139650191573046) (lf 7583670289) (lf 7583670289)) (node (lf 44535388905489) (lf 122606553661476) (lf 44535388905489) (lf 44535388905489)) (node (lf 110016824881924623227781164) (lf 90170691780644) (lf 110016824881924623227781164) (lf 110016824881924623227781164))) (node (node (lf 720655664502898824) (lf 16912769148) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 66524816023593) (lf 1080956277062172700) (lf 66524816023593) (lf 66524816023593)) (node (lf 778263) (lf 828750301493657608) (lf 778263) (lf 778263)) (node (lf 1135043461982748884) (lf 9002866882067200196644) (lf 1135043461982748884) (lf 1135043461982748884))) (node (node (lf 8191210140627843104910) (lf 1008919579315667022) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 106115624304800) (lf 9150341752166807830558) (lf 106115624304800) (lf 106115624304800)) (node (lf 15101305045) (lf 101164465455116) (lf 15101305045) (lf 15101305045)) (node (lf 14093884496544902529118) (lf 7231979458684443410482) (lf 14093884496544902529118) (lf 14093884496544902529118)))) (node (node (node (lf 1006706695) (lf 3375437) (lf 1006706695) (lf 1006706695)) (node (lf 128654337392778) (lf 16643981340) (lf 128654337392778) (lf 128654337392778)) (node (lf 100344237589254090412032012) (lf 8855365002464456196160) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 66528037642313) (lf 747678909252026388) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 112711552835723) (lf 3359103) (lf 112711552835723) (lf 112711552835723)) (node (lf 3422855189) (lf 138551887888456) (lf 3422855189) (lf 3422855189)) (node (lf 132506252353743) (lf 14966620196) (lf 132506252353743) (lf 132506252353743)) (node (lf 1144046262788374734) (lf 11409817642) (lf 1144046262788374734) (lf 1144046262788374734))) (node (node (lf 5704491029) (lf 123158389325852) (lf 5704491029) (lf 5704491029)) (node (lf 1414197356559417370) (lf 1116992771199516700) (lf 1414197356559417370) (lf 1414197356559417370)) (node (lf 9076798002143725928598) (lf 855787292420718600) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 9372063017957968363702) (lf 12617826342) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 417827) (lf 1144052856904466556) (lf 417827) (lf 417827)) (node (lf 125908377215173) (lf 7379562407478526738462) (lf 125908377215173) (lf 125908377215173)) (node (lf 12986944728738600517712) (lf 846758103335731214) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3514795) (lf 8560145035292481929272) (lf 3514795) (lf 3514795)))) (node (node (node (lf 79791760605864921497911300) (lf 3539285) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 103365704237220) (lf 94569274638376) (lf 103365704237220) (lf 103365704237220)) (node (lf 61028331806735) (lf 9298167931624653324364) (lf 61028331806735) (lf 61028331806735)) (node (lf 132506789388457) (lf 7231952420594004721684) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 5301854223) (lf 1116999919636250640) (lf 5301854223) (lf 5301854223)) (node (lf 93696104730989123407757334) (lf 131955623329876) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 8855446076609906966672) (lf 134154580099188) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 132507124957392) (lf 13154648132) (lf 132507124957392) (lf 132507124957392))) (node (node (lf 10671546503) (lf 1116999921515298860) (lf 10671546503) (lf 10671546503)) (node (lf 8523358271) (lf 1080973869248479260) (lf 8523358271) (lf 8523358271)) (node (lf 1007709) (lf 7674485122781442850828) (lf 1007709) (lf 1007709)) (node (lf 1121531563521802424) (lf 9002812842170206535722) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 3691323431) (lf 711647907975233552) (lf 3691323431) (lf 3691323431)) (node (lf 13893165191) (lf 9371954882630858309662) (lf 13893165191) (lf 13893165191)) (node (lf 1892581) (lf 91268994875406) (lf 1892581) (lf 1892581)) (node (lf 3522845) (lf 1044939579771912254) (lf 3522845) (lf 3522845))))) (node (node (node (node (lf 1335431) (lf 3522869) (lf 114361960628286) (lf 1335431)) (node (lf 7046766629) (lf 7084369458605781860368) (lf 7046766629) (lf 7046766629)) (node (lf 128107668906181) (lf 9371864818334892130348) (lf 128107668906181) (lf 128107668906181)) (node (lf 7852630117) (lf 8781587005880947834894) (lf 7852630117) (lf 7852630117))) (node (node (lf 5033271307) (lf 3309923) (lf 5033271307) (lf 5033271307)) (node (lf 368681) (lf 136350985551916) (lf 368681) (lf 368681)) (node (lf 44535523156041) (lf 1004417075643023374) (lf 44535523156041) (lf 44535523156041)) (node (lf 16040943787) (lf 9002947938064399990804) (lf 16040943787) (lf 16040943787))) (node (node (lf 5435957261) (lf 14228414548) (lf 5435957261) (lf 5435957261)) (node (lf 9076653869361651826838) (lf 927828389891653660) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 9003002018649834406084) (lf 720654014831771656) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 139104933028083) (lf 9002812838871671652388) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 10551960982613777399822) (lf 1008916280780783688) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 1144019871287656606) (lf 1117015860944044060) (lf 1144019871287656606) (lf 1144019871287656606)) (node (lf 9224371956932425629850) (lf 6567806579146423091212) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 1711436586065690716) (lf 134151828045866) (lf 1711436586065690716) (lf 1711436586065690716)))) (node (node (node (lf 4630683653) (lf 3522881) (lf 130857453863016) (lf 4630683653)) (node (lf 1044928033423917192) (lf 9372026932528314974224) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 13893197963) (lf 9150512902146787754038) (lf 13893197963) (lf 13893197963)) (node (lf 16040927463) (lf 87970863218708) (lf 16040927463) (lf 16040927463))) (node (node (lf 42333143965709) (lf 3449251) (lf 42333143965709) (lf 42333143965709)) (node (lf 11216124835160998084624) (lf 116561118134336) (lf 11216124835160998084624) (lf 11216124835160998084624)) (node (lf 62128917192777) (lf 116010826072120) (lf 62128917192777) (lf 62128917192777)) (node (lf 7584211023) (lf 103365234393126) (lf 7584211023) (lf 7584211023))) (node (node (lf 936836693155217544) (lf 107212987154460) (lf 936836693155217544) (lf 936836693155217544)) (node (lf 136901614297257) (lf 819749693805658140) (lf 136901614297257) (lf 136901614297257)) (node (lf 103367511432038938879508502) (lf 6789140484234552836104) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 7986896951) (lf 11006738468) (lf 7986896951) (lf 7986896951))) (node (node (lf 123705863954577) (lf 1117009268907638868) (lf 123705863954577) (lf 123705863954577)) (node (lf 1614019) (lf 8264916051025648255006) (lf 1614019) (lf 1614019)) (node (lf 16980353237) (lf 1098981672567603212) (lf 16980353237) (lf 16980353237)) (node (lf 115457101795695841518534718) (lf 104465550524466) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))) (node (node (node (lf 10134560903) (lf 3359055) (lf 10134560903) (lf 10134560903)) (node (lf 7315234859) (lf 94568603549726) (lf 7315234859) (lf 7315234859)) (node (lf 114912724082885) (lf 9150539929242110165056) (lf 114912724082885) (lf 114912724082885)) (node (lf 108807751488355205487820840) (lf 6789167512429386874900) (lf 108807751488355205487820840) (lf 108807751488355205487820840))) (node (node (lf 112711552835717) (lf 3473791) (lf 112711552835717) (lf 112711552835717)) (node (lf 7852204069) (lf 123158993305676) (lf 7852204069) (lf 7852204069)) (node (lf 132505178579145) (lf 116011094655026) (lf 132505178579145) (lf 132505178579145)) (node (lf 62129856946281) (lf 11946688562) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 14228299922) (lf 138551552344092) (lf 14228299922) (lf 14228299922)) (node (lf 138551351550124) (lf 918839882200645660) (lf 138551351550124) (lf 138551351550124)) (node (lf 8120901717) (lf 12617580552) (lf 8120901717) (lf 8120901717)) (node (lf 13872496543863466164280) (lf 114360350015526) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 1466531) (lf 94567664025616) (lf 1466531) (lf 1466531)) (node (lf 125907840311429) (lf 8855301933377975222302) (lf 125907840311429) (lf 125907840311429)) (node (lf 1585320401457315920) (lf 747685508603494414) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3293449) (lf 104465953177656) (lf 3293449) (lf 3293449)))) (node (node (node (lf 92918464454791) (lf 3473751) (lf 92918464454791) (lf 92918464454791)) (node (lf 103365704188044) (lf 112161460944936) (lf 103365704188044) (lf 103365704188044)) (node (lf 100949364644900102929432590) (lf 8855446078252865290324) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 136905372803241) (lf 9002839851673342902292) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 113809185431687) (lf 1597468) (lf 113809185431687) (lf 113809185431687)) (node (lf 135802102669491) (lf 131956428636256) (lf 135802102669491) (lf 135802102669491)) (node (lf 1745107) (lf 1827004) (lf 1745107) (lf 1745107)) (node (lf 7852679219) (lf 1310828) (lf 7852679219) (lf 7852679219))) (node (node (lf 1269787) (lf 1008906383028650038) (lf 1269787) (lf 1269787)) (node (lf 8523341879) (lf 927853678659469340) (lf 8523341879) (lf 8523341879)) (node (lf 614427) (lf 6272559594774731063308) (lf 614427) (lf 614427)) (node (lf 2056315) (lf 9002839863767970807850) (lf 2056315) (lf 2056315))) (node (node (lf 127005875314855) (lf 864770297587531792) (lf 127005875314855) (lf 127005875314855)) (node (lf 57729796874309) (lf 8855301938875533361192) (lf 57729796874309) (lf 57729796874309)) (node (lf 1876131) (lf 8781415869095107444750) (lf 1876131) (lf 1876131)) (node (lf 3473695) (lf 12752224318) (lf 3473695) (lf 3473695))))) (node (node (node (node (lf 1597579) (lf 3506487) (lf 130854635290686) (lf 1597579)) (node (lf 101716168335525) (lf 9150404794865009737744) (lf 101716168335525) (lf 101716168335525)) (node (lf 8560262142083443769540) (lf 8855446056262632734764) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 7852564517) (lf 9530343438) (lf 7852564517) (lf 7852564517))) (node (node (lf 10403029131) (lf 3342697) (lf 10403029131) (lf 10403029131)) (node (lf 532521) (lf 109963377180726) (lf 532521) (lf 532521)) (node (lf 53331750412361) (lf 950360686377500692) (lf 53331750412361) (lf 53331750412361)) (node (lf 68727060930637) (lf 130851816718356) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 114908697059469) (lf 15033172035) (lf 114908697059469) (lf 114908697059469)) (node (lf 3825655849) (lf 1116979577059786780) (lf 3825655849) (lf 3825655849)) (node (lf 9003002017000365523092) (lf 7010402333927667777544) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 139104933028053) (lf 9002839860469435924516) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 105014166282395) (lf 1144024267454660680) (lf 105014166282395) (lf 105014166282395)) (node (lf 175926223028280) (lf 1135039055815114780) (lf 175926223028280) (lf 175926223028280)) (node (lf 8389402717) (lf 9002776796880513089548) (lf 8389402717) (lf 8389402717)) (node (lf 139104664395965) (lf 8781478939281100046386) (lf 139104664395965) (lf 139104664395965)))) (node (node (node (lf 11074084997) (lf 3227973) (lf 11074084997) (lf 11074084997)) (node (lf 368683) (lf 12214255644) (lf 368683) (lf 368683)) (node (lf 44535388921869) (lf 9371954895824997842998) (lf 44535388921869) (lf 44535388921869)) (node (lf 16577847527) (lf 6789140490831622602772) (lf 16577847527) (lf 16577847527))) (node (node (lf 80999653353768227677749252) (lf 3219847) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 100067571941522) (lf 138551351017536) (lf 100067571941522) (lf 100067571941522)) (node (lf 101553901283135817486237712) (lf 14161281132) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 140203907735783) (lf 801734202898137130) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 12013707411) (lf 107215269134364) (lf 12013707411) (lf 12013707411)) (node (lf 136352328261814) (lf 1080958476085461020) (lf 136352328261814) (lf 136352328261814)) (node (lf 2023641) (lf 846767998537875464) (lf 2023641) (lf 2023641)) (node (lf 17114800375) (lf 93469628776486) (lf 17114800375) (lf 17114800375))) (node (node (lf 123156108132496) (lf 1117015865977405536) (lf 123156108132496) (lf 123156108132496)) (node (lf 46734412161093) (lf 7084369466302363254814) (lf 46734412161093) (lf 46734412161093)) (node (lf 778319) (lf 114358605185036) (lf 778319) (lf 778319)) (node (lf 1148555360443678942) (lf 130853829984306) (lf 1148555360443678942) (lf 1148555360443678942)))) (node (node (node (lf 11208351879) (lf 3490127) (lf 11208351879) (lf 11208351879)) (node (lf 7315234853) (lf 112160789856286) (lf 7315234853) (lf 7315234853)) (node (lf 121509793800333) (lf 9371954901322555981888) (lf 121509793800333) (lf 121509793800333)) (node (lf 136905372803303) (lf 93468420816916) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 918828891648401546) (lf 89619861569552) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 1387172460663029796) (lf 139651667968076) (lf 1387172460663029796) (lf 1387172460663029796)) (node (lf 132505178579089) (lf 14966734898) (lf 132505178579089) (lf 132505178579089)) (node (lf 7584211025) (lf 12349341752) (lf 7584211025) (lf 7584211025))) (node (node (lf 1237015) (lf 900827138461597726) (lf 1237015) (lf 1237015)) (node (lf 4362592311) (lf 1080969471201902620) (lf 4362592311) (lf 4362592311)) (node (lf 15101272277) (lf 114358336749576) (lf 15101272277) (lf 15101272277)) (node (lf 13872496542763149099064) (lf 134151559610406) (lf 13872496542763149099064) (lf 13872496542763149099064))) (node (node (lf 95119098552453) (lf 112159850332176) (lf 95119098552453) (lf 95119098552453)) (node (lf 8412670170696942895236) (lf 7822320294045380313118) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 8302034753247350751392) (lf 1098966279539032078) (lf 8302034753247350751392) (lf 8302034753247350751392)) (node (lf 3244301) (lf 114361557975096) (lf 3244301) (lf 3244301)))) (node (node (node (lf 110510650499205) (lf 3490139) (lf 110510650499205) (lf 110510650499205)) (node (lf 909355) (lf 131952670539816) (lf 909355) (lf 909355)) (node (lf 114912858267791) (lf 9298239993616737894484) (lf 114912858267791) (lf 114912858267791)) (node (lf 9150666052579048063144) (lf 1044938477575929876) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 7600770206283894702214) (lf 13087604776) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 101717107859607) (lf 136355548954736) (lf 101717107859607) (lf 101717107859607)) (node (lf 1744981) (lf 116011630952516) (lf 1744981) (lf 1744981)) (node (lf 16577880243) (lf 846768000416923684) (lf 16577880243) (lf 16577880243))) (node (node (lf 10671579283) (lf 918839888039215168) (lf 10671579283) (lf 10671579283)) (node (lf 4228309023) (lf 1117004865827602460) (lf 4228309023) (lf 4228309023)) (node (lf 1810643) (lf 738678309214519308) (lf 1810643) (lf 1810643)) (node (lf 1007731) (lf 103365502402602) (lf 1007731) (lf 1007731))) (node (node (lf 8486322021408760414342) (lf 1008885487810871312) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 99135754527527676485877828) (lf 8855446054063609479208) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 1892515) (lf 7231925395697705566222) (lf 1892515) (lf 1892515)) (node (lf 3195173) (lf 13154877508) (lf 3195173) (lf 3195173)))))) (node (node (node (node (node (lf 1106053) (lf 3178801) (lf 15570796648) (lf 1106053)) (node (lf 57727112241189) (lf 6715326490739862650896) (lf 57727112241189) (lf 57727112241189)) (node (lf 128106595147973) (lf 8264961094718503436332) (lf 128106595147973) (lf 128106595147973)) (node (lf 1990819) (lf 936852086116188174) (lf 1990819) (lf 1990819))) (node (node (lf 7379454313395251101828) (lf 3440993) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 909375) (lf 105564659515436) (lf 909375) (lf 909375)) (node (lf 131405532684431) (lf 950340894631034892) (lf 131405532684431) (lf 131405532684431)) (node (lf 1925227) (lf 8560145015501272629268) (lf 1925227) (lf 1925227))) (node (node (lf 1187857) (lf 12885426211) (lf 1187857) (lf 1187857)) (node (lf 135801968418983) (lf 139654889193596) (lf 135801968418983) (lf 135801968418983)) (node (lf 102762974726248130400632852) (lf 884819) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 7852679253) (lf 7010528450110397169700) (lf 7852679253) (lf 7852679253))) (node (node (lf 1279072873654468628) (lf 1116999922857476160) (lf 1279072873654468628) (lf 1279072873654468628)) (node (lf 140200686117047) (lf 1080977167783411740) (lf 140200686117047) (lf 140200686117047)) (node (lf 2056415) (lf 10738565132) (lf 2056415) (lf 2056415)) (node (lf 17114816755) (lf 107763548586026) (lf 17114816755) (lf 17114816755)))) (node (node (node (lf 1409359877) (lf 3506491) (lf 13154222148) (lf 1409359877)) (node (lf 128104447402121) (lf 8855301925681393827856) (lf 128104447402121) (lf 128104447402121)) (node (lf 8560262142083443753096) (lf 7600923349557583544374) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 16443547845) (lf 765699907515662356) (lf 16443547845) (lf 16443547845))) (node (node (lf 13624270987) (lf 3457393) (lf 13624270987) (lf 13624270987)) (node (lf 925713) (lf 131953610063926) (lf 925713) (lf 925713)) (node (lf 62127843434513) (lf 14161182740) (lf 62127843434513) (lf 62127843434513)) (node (lf 110016382146554406048989228) (lf 103365100175396) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 114908697043081) (lf 16644333688) (lf 114908697043081) (lf 114908697043081)) (node (lf 4362543145) (lf 918826688060915740) (lf 4362543145) (lf 4362543145)) (node (lf 680007) (lf 846758102933078024) (lf 680007) (lf 680007)) (node (lf 1135043461982863572) (lf 1071960076413943844) (lf 1135043461982863572) (lf 1135043461982863572))) (node (node (lf 105014031999119) (lf 1117004870861127756) (lf 105014031999119) (lf 105014031999119)) (node (lf 869299194305118368) (lf 7084306415907579953182) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 8389369933) (lf 97865930522636) (lf 8389369933) (lf 8389369933)) (node (lf 1139548161054572732) (lf 1071960077353467954) (lf 1139548161054572732) (lf 1139548161054572732)))) (node (node (node (lf 11074183301) (lf 3424585) (lf 11074183301) (lf 11074183301)) (node (lf 128654404575394) (lf 14227767324) (lf 128654404575394) (lf 128654404575394)) (node (lf 59928820162573) (lf 9150503900445091135552) (lf 59928820162573) (lf 59928820162573)) (node (lf 9076870068535266164902) (lf 6789149498030877360148) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 81000834017453136398098436) (lf 3473789) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 3825623077) (lf 123158724870216) (lf 3825623077) (lf 3825623077)) (node (lf 123709085573321) (lf 1728672) (lf 123709085573321) (lf 123709085573321)) (node (lf 9372026984762366017742) (lf 93469226663978) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 5704425491) (lf 116559171977244) (lf 5704425491) (lf 5704425491)) (node (lf 1414197357364789290) (lf 918834384642424860) (lf 1414197357364789290) (lf 1414197357364789290)) (node (lf 2023623) (lf 8560117987306438590472) (lf 2023623) (lf 2023623)) (node (lf 17114783975) (lf 9002839861568947552294) (lf 17114783975) (lf 17114783975))) (node (node (lf 303139) (lf 1135039060579942512) (lf 303139) (lf 303139)) (node (lf 117111747322053) (lf 9150404802561591132190) (lf 117111747322053) (lf 117111747322053)) (node (lf 2089183) (lf 134149814779916) (lf 2089183) (lf 2089183)) (node (lf 3162371) (lf 103366441926712) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1122313) (lf 3424597) (lf 1122313) (lf 1122313)) (node (lf 103915460059277) (lf 136350046027806) (lf 103915460059277) (lf 103915460059277)) (node (lf 990904631520952460) (lf 9371864833728054919240) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 128108608430249) (lf 9002812830075578630164) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 43432789811215) (lf 878307490117713936) (lf 43432789811215) (lf 43432789811215)) (node (lf 93694038668630720082395158) (lf 138552290541646) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 8855446076609906966728) (lf 116011631607876) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 132507192074449) (lf 12751994942) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 3691175943) (lf 878301994438541356) (lf 3691175943) (lf 3691175943)) (node (lf 35738356211743) (lf 927851479636181020) (lf 35738356211743) (lf 35738356211743)) (node (lf 16711885001) (lf 6789041407241773760524) (lf 16711885001) (lf 16711885001)) (node (lf 136905641107641) (lf 8560090984400371990570) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 8412490009117514285188) (lf 136349106503696) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 15503794375) (lf 9150539910550412492830) (lf 15503794375) (lf 15503794375)) (node (lf 876645) (lf 7674593210272011567118) (lf 876645) (lf 876645)) (node (lf 3440925) (lf 12348915768) (lf 3440925) (lf 3440925))))) (node (node (node (node (lf 1597573) (lf 3391797) (lf 16376103028) (lf 1597573)) (node (lf 57727112241161) (lf 8855211853688846254096) (lf 57727112241161) (lf 57727112241161)) (node (lf 119311039013061) (lf 8265042159511796252716) (lf 119311039013061) (lf 119311039013061)) (node (lf 7852597349) (lf 8781505941087655018510) (lf 7852597349) (lf 7852597349))) (node (node (lf 1138699) (lf 3539297) (lf 1138699) (lf 1138699)) (node (lf 7449436199) (lf 116559775957036) (lf 7449436199) (lf 7449436199)) (node (lf 8781650092566125265038) (lf 1098994316951322636) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 7449960523) (lf 7674728321559367811092) (lf 7449960523) (lf 7449960523))) (node (node (lf 5435957263) (lf 13423370312) (lf 5435957263) (lf 5435957263)) (node (lf 9076653869361651925158) (lf 864777994168942620) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 134704738771093) (lf 6789032397843495747592) (lf 134704738771093) (lf 134704738771093)) (node (lf 8121131093) (lf 846774597486788644) (lf 8121131093) (lf 8121131093))) (node (node (lf 1302559) (lf 918844288233209928) (lf 1302559) (lf 1302559)) (node (lf 139650863194294) (lf 1008922871206674460) (lf 139650863194294) (lf 139650863194294)) (node (lf 2056395) (lf 90169349013516) (lf 2056395) (lf 2056395)) (node (lf 14020088513050675347548) (lf 1098971775352274986) (lf 14020088513050675347548) (lf 14020088513050675347548)))) (node (node (node (lf 2483134469) (lf 3408193) (lf 13959528528) (lf 2483134469)) (node (lf 128105521160329) (lf 8855337954478412857360) (lf 128105521160329) (lf 128105521160329)) (node (lf 15772262603) (lf 9150485880549023481910) (lf 15772262603) (lf 15772262603)) (node (lf 7449944167) (lf 855771900063236116) (lf 7449944167) (lf 7449944167))) (node (node (lf 1155085) (lf 3375481) (lf 1155085) (lf 1155085)) (node (lf 4362412049) (lf 109964048269376) (lf 4362412049) (lf 4362412049)) (node (lf 62128917192781) (lf 116009618112550) (lf 62128917192781) (lf 62128917192781)) (node (lf 1957999) (lf 1098968479770247204) (lf 1957999) (lf 1957999))) (node (node (lf 936828446616682632) (lf 16913031292) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 11511308769138242404392) (lf 1116985074618007580) (lf 11511308769138242404392) (lf 11511308769138242404392)) (node (lf 974919) (lf 103364831543304) (lf 974919) (lf 974919)) (node (lf 2023543) (lf 104464611000356) (lf 2023543) (lf 2023543))) (node (node (lf 8191210140627843072142) (lf 1008922875703066708) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 106115624272032) (lf 6715389548831227346974) (lf 106115624272032) (lf 106115624272032)) (node (lf 15101305037) (lf 855787292689154060) (lf 15101305037) (lf 15101305037)) (node (lf 14093884496544902398014) (lf 8560145031993947045938) (lf 14093884496544902398014) (lf 14093884496544902398014)))) (node (node (node (lf 2617319431) (lf 3391821) (lf 2617319431) (lf 2617319431)) (node (lf 1417261) (lf 16912449564) (lf 1417261) (lf 1417261)) (node (lf 100344827939109294114947084) (lf 9150512907644345892928) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 66528037642281) (lf 8781397857995132813332) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 95117487743109) (lf 3383707) (lf 95117487743109) (lf 95117487743109)) (node (lf 7852154917) (lf 139651399532616) (lf 7852154917) (lf 7852154917)) (node (lf 123709085573265) (lf 1004407181648838694) (lf 123709085573265) (lf 123709085573265)) (node (lf 1144046262788341966) (lf 828760198708920370) (lf 1144046262788341966) (lf 1144046262788341966))) (node (node (lf 5704425477) (lf 131954482479132) (lf 5704425477) (lf 5704425477)) (node (lf 139101174472877) (lf 1135007169977434140) (lf 139101174472877) (lf 139101174472877)) (node (lf 1777753) (lf 882808890184990728) (lf 1777753) (lf 1777753)) (node (lf 2039929) (lf 104464745218086) (lf 2039929) (lf 2039929))) (node (node (lf 1351843) (lf 9663905808) (lf 1351843) (lf 1351843)) (node (lf 117111478853765) (lf 7527136360068471586846) (lf 117111478853765) (lf 117111478853765)) (node (lf 12986944728738600517712) (lf 8781316789903305113614) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3178761) (lf 855785091518414904) (lf 3178761) (lf 3178761)))) (node (node (node (lf 9740205152082650513412) (lf 3359063) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 95119165653132) (lf 100066832859176) (lf 95119165653132) (lf 95119165653132)) (node (lf 100949364644900102929465414) (lf 8265096221399022469198) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 136904835899593) (lf 8560117993903508357140) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 87420906365067) (lf 1135014318145765392) (lf 87420906365067) (lf 87420906365067)) (node (lf 105015777091763) (lf 136353669906516) (lf 105015777091763) (lf 105015777091763)) (node (lf 8855446076609906933904) (lf 1540179) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 16175186128) (lf 1044949473497514064) (lf 16175186128) (lf 16175186128))) (node (node (lf 12282224791) (lf 1135014320024813612) (lf 12282224791) (lf 12282224791)) (node (lf 69823350956063) (lf 1117002666804314140) (lf 69823350956063) (lf 69823350956063)) (node (lf 761883) (lf 8781289767206029213708) (lf 761883) (lf 761883)) (node (lf 9187586568371679461560) (lf 97867943788586) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 6912663591) (lf 756683904920027152) (lf 6912663591) (lf 6912663591)) (node (lf 15503777927) (lf 9150666011339979096094) (lf 15503777927) (lf 15503777927)) (node (lf 1925349) (lf 6789167509130851991566) (lf 1925349) (lf 1925349)) (node (lf 3359007) (lf 104466221989950) (lf 3359007) (lf 3359007))))) (node (node (node (node (lf 1597575) (lf 3359031) (lf 9003056047545201262654) (lf 1597575)) (node (lf 3825541129) (lf 7822239221555506102288) (lf 3825541129) (lf 3825541129)) (node (lf 128106595131529) (lf 8855364991469339918380) (lf 128106595131529) (lf 128106595131529)) (node (lf 7315693637) (lf 9002947934765865107470) (lf 7315693637) (lf 7315693637))) (node (node (lf 2885804043) (lf 3211625) (lf 2885804043) (lf 2885804043)) (node (lf 532525) (lf 138550008840236) (lf 532525) (lf 532525)) (node (lf 53331750412365) (lf 116009215361044) (lf 53331750412365) (lf 53331750412365)) (node (lf 16846250155) (lf 127553281785876) (lf 16846250155) (lf 16846250155))) (node (node (lf 5435957257) (lf 14228676692) (lf 5435957257) (lf 5435957257)) (node (lf 9076653868811560468630) (lf 954849988058529820) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 8117540287063797563540) (lf 6124958618387998687240) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 136905641320661) (lf 97867541135396) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 10551960982613777367054) (lf 1080973874818842696) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 139650796011678) (lf 1135030259721961500) (lf 139650796011678) (lf 139650796011678)) (node (lf 1810525) (lf 6789167508031340363788) (lf 1810525) (lf 1810525)) (node (lf 14020088513050675347548) (lf 7010591508201761865778) (lf 14020088513050675347548) (lf 14020088513050675347548)))) (node (node (node (lf 4630814725) (lf 3547567) (lf 134155988795496) (lf 4630814725)) (node (lf 1044936279962468488) (lf 10603446300) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 8634004080183119200394) (lf 9371873831031705026614) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 16577798375) (lf 1098966279941685268) (lf 16577798375) (lf 16577798375))) (node (node (lf 42334217707533) (lf 3473785) (lf 42334217707533) (lf 42334217707533)) (node (lf 1466419) (lf 123158187999296) (lf 1466419) (lf 1466419)) (node (lf 53331750363153) (lf 14161510560) (lf 53331750363153) (lf 53331750363153)) (node (lf 8523735119) (lf 1071947981517602854) (lf 8523735119) (lf 8523735119))) (node (node (lf 1204243) (lf 92369915805724) (lf 1204243) (lf 1204243)) (node (lf 136902151184553) (lf 900814488306286620) (lf 136902151184553) (lf 136902151184553)) (node (lf 1777875) (lf 8560027915313891016712) (lf 1777875) (lf 1777875)) (node (lf 8523800631) (lf 134151425392676) (lf 8523800631) (lf 8523800631))) (node (node (lf 123708011454623) (lf 1135023667417153620) (lf 123708011454623) (lf 123708011454623)) (node (lf 1630403) (lf 8855211861385427648542) (lf 1630403) (lf 1630403)) (node (lf 16980353229) (lf 12617613324) (lf 16980353229) (lf 16980353229)) (node (lf 140204578889967) (lf 127555295051826) (lf 140204578889967) (lf 140204578889967)))) (node (node (node (lf 11208302727) (lf 3408207) (lf 11208302727) (lf 11208302727)) (node (lf 59926403964965) (lf 100066161770526) (lf 59926403964965) (lf 59926403964965)) (node (lf 114912724082829) (lf 9298113881832055013440) (lf 114912724082829) (lf 114912724082829)) (node (lf 108807456308923179341512744) (lf 7010528441314304147476) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 774698310208405636) (lf 3506559) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 7852204053) (lf 131955086458956) (lf 7852204053) (lf 7852204053)) (node (lf 114912724066449) (lf 950367285460631602) (lf 114912724066449) (lf 114912724066449)) (node (lf 62129856946257) (lf 103366442352696) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 116558232961156) (lf 139648916504604) (lf 116558232961156) (lf 116558232961156)) (node (lf 16912982188) (lf 927847081589604380) (lf 16912982188) (lf 16912982188)) (node (lf 6510288969) (lf 9002866866674037407752) (lf 6510288969) (lf 6510288969)) (node (lf 13872496543863466033208) (lf 127554489745446) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 1351717) (lf 100065222246416) (lf 1351717) (lf 1351717)) (node (lf 8412670172896167502018) (lf 9150449838557864919070) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 123709890896033) (lf 765699907113009166) (lf 123709890896033) (lf 123709890896033)) (node (lf 3326217) (lf 107764488110136) (lf 3326217) (lf 3326217)))) (node (node (node (lf 110510650499207) (lf 3359067) (lf 110510650499207) (lf 110510650499207)) (node (lf 352295) (lf 113260972589096) (lf 352295) (lf 352295)) (node (lf 100949364644899552838074382) (lf 9150593983432754987092) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 132506789159081) (lf 101165002326036) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 113810124972175) (lf 10940039198) (lf 113810124972175) (lf 113810124972175)) (node (lf 105015777091751) (lf 136354475212896) (lf 105015777091751) (lf 105015777091751)) (node (lf 1728707) (lf 14161526846) (lf 1728707) (lf 1728707)) (node (lf 16577896691) (lf 15973220462) (lf 16577896691) (lf 16577896691))) (node (node (lf 2080612379) (lf 1008913531129298998) (lf 2080612379) (lf 2080612379)) (node (lf 516127) (lf 954875276826345500) (lf 516127) (lf 516127)) (node (lf 1007643) (lf 846758103201513484) (lf 1007643) (lf 1007643)) (node (lf 8523849851) (lf 101166478721066) (lf 8523849851) (lf 8523849851))) (node (node (lf 819747502366670982) (lf 900799095143366672) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 44535120437257) (lf 7822320299542938452008) (lf 44535120437257) (lf 44535120437257)) (node (lf 1925351) (lf 93468018163726) (lf 1925351) (lf 1925351)) (node (lf 3490079) (lf 936856487249707076) (lf 3490079) (lf 3490079))))) (node (node (node (node (lf 1335443) (lf 3227961) (lf 134153170223166) (lf 1335443)) (node (lf 92919941079177) (lf 7379562399781945344016) (lf 92919941079177) (lf 92919941079177)) (node (lf 7969930299079227113608) (lf 9150593961442522431532) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 6778560549) (lf 130851414065166) (lf 6778560549) (lf 6778560549))) (node (node (lf 11476770955) (lf 3195245) (lf 11476770955) (lf 11476770955)) (node (lf 335889) (lf 112162400469046) (lf 335889) (lf 335889)) (node (lf 62127843434569) (lf 116011094409236) (lf 62127843434569) (lf 62127843434569)) (node (lf 68727060930605) (lf 134150351650836) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 88520417992841) (lf 15033983072) (lf 88520417992841) (lf 88520417992841)) (node (lf 8120639543) (lf 1134993975837704220) (lf 8120639543) (lf 8120639543)) (node (lf 729171) (lf 78074452492296) (lf 729171) (lf 729171)) (node (lf 136905641205973) (lf 101166076067876) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 88521357582479) (lf 1144024269602144328) (lf 88521357582479) (lf 88521357582479)) (node (lf 106115691421881) (lf 1144046255204073500) (lf 106115691421881) (lf 106115691421881)) (node (lf 6510321693) (lf 93467883945996) (lf 6510321693) (lf 6510321693)) (node (lf 139105000128732) (lf 9002839868166017318962) (lf 139105000128732) (lf 139105000128732)))) (node (node (node (lf 13221568645) (lf 3293509) (lf 13221568645) (lf 13221568645)) (node (lf 352267) (lf 12885426204) (lf 352267) (lf 352267)) (node (lf 42336231399437) (lf 9150666024534118629430) (lf 42336231399437) (lf 42336231399437)) (node (lf 16040911047) (lf 846766899831537684) (lf 16040911047) (lf 16040911047))) (node (node (lf 81000833945388945089052676) (lf 3375485) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 133053122240674) (lf 139650862661696) (lf 133053122240674) (lf 133053122240674)) (node (lf 114912858317001) (lf 130852622024787) (lf 114912858317001) (lf 114912858317001)) (node (lf 132507192058063) (lf 828755800662409258) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 12013723795) (lf 109962102112284) (lf 12013723795) (lf 12013723795)) (node (lf 136351858475176) (lf 1116987273641295900) (lf 136351858475176) (lf 136351858475176)) (node (lf 1777815) (lf 8560036922513145774088) (lf 1777815) (lf 1777815)) (node (lf 16712130791) (lf 6789203551122010554406) (lf 16712130791) (lf 16712130791))) (node (node (lf 123158188531870) (lf 1135030264486920288) (lf 123158188531870) (lf 123158188531870)) (node (lf 46734143692805) (lf 7379517371482252951582) (lf 46734143692805) (lf 46734143692805)) (node (lf 1040479) (lf 1044912086612508684) (lf 1040479) (lf 1040479)) (node (lf 1148555360443547838) (lf 134152364916786) (lf 1148555360443547838) (lf 1148555360443547838)))) (node (node (node (lf 13355835527) (lf 3539279) (lf 13355835527) (lf 13355835527)) (node (lf 7315234829) (lf 113260301500446) (lf 7315234829) (lf 7315234829)) (node (lf 990906280989769924) (lf 9150666030031676768320) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 132506789404873) (lf 6789203541226405904404) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 918828891447050372) (lf 107212047613968) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 1387172460663029780) (lf 116562057658446) (lf 1387172460663029780) (lf 1387172460663029780)) (node (lf 132506252353737) (lf 950367285863284792) (lf 132506252353737) (lf 132506252353737)) (node (lf 7584194665) (lf 127555966599272) (lf 7584194665) (lf 7584194665))) (node (node (lf 2080563219) (lf 918841536971112478) (lf 2080563219) (lf 2080563219)) (node (lf 532543) (lf 1116998268757737500) (lf 532543) (lf 532543)) (node (lf 14564368585) (lf 127552476479496) (lf 14564368585) (lf 14564368585)) (node (lf 136905775554793) (lf 6789203553321033809962) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 125905692598437) (lf 113259361976336) (lf 125905692598437) (lf 125905692598437)) (node (lf 8412670172895966150788) (lf 9150485867354883948574) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1013431976714764448) (lf 10738581518) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 3293453) (lf 1044936275868319800) (lf 3293453) (lf 3293453)))) (node (node (node (lf 110512261111941) (lf 3539291) (lf 110512261111941) (lf 110512261111941)) (node (lf 516135) (lf 136350717116456) (lf 516135) (lf 516135)) (node (lf 131405666967695) (lf 9372026969911710318676) (lf 131405666967695) (lf 131405666967695)) (node (lf 8855486620552901755048) (lf 103364026007572) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 927820697673220230) (lf 11544059948) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 135802102669479) (lf 138554572243056) (lf 135802102669479) (lf 135802102669479)) (node (lf 51132995510293) (lf 1098994320709419076) (lf 51132995510293) (lf 51132995510293)) (node (lf 16846315699) (lf 8560036937906308562980) (lf 16846315699) (lf 16846315699))) (node (node (lf 10671579275) (lf 918841539252813888) (lf 10671579275) (lf 10671579275)) (node (lf 8523341879) (lf 1135019264605519900) (lf 8523341879) (lf 8523341879)) (node (lf 1810635) (lf 765699906978791436) (lf 1810635) (lf 1810635)) (node (lf 1007723) (lf 12617859114) (lf 1007723) (lf 1007723))) (node (node (lf 1035927981061849222) (lf 1080943082922541072) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 99135164195684672269221896) (lf 9150593959243499175976) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 1990891) (lf 97866064740366) (lf 1990891) (lf 1990891)) (node (lf 3227941) (lf 1044949475376562256) (lf 3227941) (lf 3227941)))))))
set_option maxRecDepth 524288 in
private def p40932 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1a7481d51bd8e7e1cec30451bba0ca45a2890d121032546e646188c10f2946de3bd916d86d245848b651b58d8212228d9c5c7071206ac2c987bea30f461c3f751b18f121e1c30451af8082054400c80dea35b13e43c38700a35703dc24551a989ea16cc28c51a789ea14628d2c3c70a29468e262842d08c14686057812ca33f13d428a519d911a222a8cdc13d057902360bc81868117022c003808ca26b19a489a51998b8203940cb51978a4a17428cac2b91f55462e39e85c70e2a1c6c3c0918aa32717041bb8192a27713cc89d5191910a230c460918f8ef21e4a8c6c2b91f45462e3de91898d721af430451818b7e46028c3c8cf110544fe2df913ea30b17241c2918382de06aa8c0c5d11106233c89fc7ef119a44fa8aec5bf22b945062d59140a2cb170c8b2517f82fe03bc0d4517da0a245ee1ce91799116223441951778ace19cc3b84865a28621928bac88322e7233c46651718ce61bca8b7c5b70f4945b62df873706d21eba8b5c88320a145a62df873707021eba8a0c36f2281459e33986f0a2cb15842d685dea2c71ebc8b0c8cd119e20b41ce515f8d661ec28aec59d223a451c4608523118622142e8515b82f61de42e0816505720dcc1a4882311861fc40c9515986e23ed28abc73706d2451a8aac737228d44f62e1913ca2a70f94212515190ba1e4a8a7c8c3118145362e0836102f6064a8a5c8c510ce141a422c86511862112433c8b510cd452627985510a0e420482851478b7e1ddc88e87af228b23048a1c8c311a145062df8777223a230446187f111a244fe0c985330f5d44f62b29128a277141c43388b50fce061a89cc6350f7944de3c985d110bb217446051358e7a171c32e86090f121ae43de513389ea1c7c8428608a2631c5438d86088fef22343fb512f8e821db2896d079030d44ae46187e4a25316c42ef51278a961db2892c7572247222c44688b886cf0d9c8299121873a1fbc467882ca23f171c39e87bea23b1ddc3c9511b82ee414c88cc187222f1fbc88ac8cf0fc542962e190a4a22715843b6511182fe06aa0edc03703b543e62d983c70a2d41c621a9070a1bb027c85446458c8a190c2a650898e921efa19dc1d10c8a437217fc1d106760bfc2a6864521f10cee0e881f906761cfc844510f8bfe180c0a082c2a21b180c2fb805703f5442e02080dea213189c289872ca20f188433e50ab8c46101c340424b83a6027c133824a8ffb42ac3fe50db8c76436a070c0a90b29037606e800901c144162b3854ca15f075485751038c4e1c9284dc53b0a7a426a880c6350d9143fe0d1838ca1fb16b428c50fb8e82159c33c876ea1f3018c0fd50f7876611241e250f5800e03ea41fc881107d1fee40287faa1e704f4878c04102a143be34686aaa1db18dc30450eb87d2008a874c3b30a020f0a162c1d50bee17fc0ff80130589439e0ea8011003207fc2fc82c4a1cb024408580bca1c7157c2a650e18092144c0ac50df8d1a186435250dd80c607f2844c6450a991dce02490888ed71dac29e8772913322b444c50db80ba07fa3edc8bd0fb543662ff86c88f8f1f1c00250d7834e03ea86ac6970b29410e45688a08c370ecc30d850107891ea60e790428f431e842c087a887bf0ed41ef50d380c61532868c6350cfd433e31a867ca19b073c021826903c5432e02e81faa15722f440448a5839e42aa3e5c7cb1149201645d8804a193073c025862b03d1431e30a83b3006211241e287110d5543161db805f090e18fc1f850c382e20c52860c6fb0e49429e0e790a6a17f0ed4025862b07b511a61da804b0c560f72231c4690afe118a85ec6ab018a42ee45187df91021f7a85cc7dd216f22b441e50b5839e012c31581e6a16722843ffc8ad0ffd42c634c80ab049542be09e90ad8df60b0a855c6290df60b0c00581eaa1531a5412450a7857a0afc00585f103d542962d6855d0bb9428e46787ee820718d433d4101820200440814f238df61ca273ecf2305b239f2850c2370462189433d509f8156165284ec5390a6e028c0538594a137170c2ec87bd0b1e122245bc8b7109322a442450998b86158c27085dc8d0b005c003862707b91a0e34285ed0d05425e2e184f50aba153269bc20d040634da84ac5c30aca177a839c5c3098210b424544158b8a41ca203c415080e1532849c6950d951eee3dd86cca1231a5c1244fdf8dc61b847ef508fa10a1b1a846d05f0362422e0bf8022884f0f9c1f481fe8843109c29d8420a1130ed4289862707bd421e0729082a10b1a4c3488594a10703a452f5081910a196e46188648cb3196c2f28658a0ff05fc056507d830a41ee43388b50fcd41e63f2885d91862212226c42b08991f363e6885ca0ef158c2e184c720e215fc2ed452d8a6614b43d750758b8a0f9421684bf091541ce1f2848ea0e30f942e184c7091541be2e184d30b5e176a836c42d08bd41ae37f82c28d9f1a5412646cd8d9e17dc36650698b8205ec3bd819520cf1ebc832c7f7111a235a831c17906914186054824aa0bf05a40be81b0a0bb188433d505b86520e72829c5c102ee414a82cc31b06ba415e15c82eaa0ab0ae416f505386ce412a828c5bb0aa216642e8504f835605f40a8504d95760c6c554504b82ca064a824c59b09621132823c09d01421652822c6030bde410e02381eaa08304f4160503f838e076a81ec04101b1) (q (ReplayFast.packedGroup 6 0x466a894c5c72251186e01a861aa1b7074486d50fb866a43ea865c1d1219543760e990dc9e4718a479150ad83aa42b2213c1d1084d4b663209092a123074c848506b83aa41aa367c1d30d9d07ae0e781ea83d3073c0f443d7876a0f5a1eec3b507b91c0627c8700a0c3074c830414389f6050a0f2c1cf03c9079e0e781e683c7073c0f141fd83a207f20ffc1d103fd09160e982448bc3170c2f045df8b86177a2eec5c30bb9176e2e185da83f707440fd41f983a207e20fbc1d103ed147627a851c8a2f13d428b451b89ea146a21bc3b9086d0f661da83d887b70ed41ed448b8b8a122a2f1c5c30bc50fc61db83f0849b074c126424783a6091a124c1d3049112362e2848c89131714244448f8b8a123a248c5c509211f162e387c48f7b171c3de47c18b8e1f02161c1d505850b060ea82c0857b075415e42bf83aa0afa820c1d5208106be2e481ae835317240d441ab8b9206aa0d6c5c903591efe2e387be8f87171c3e152b98ac64ae296bc781223d4b561c3921ca35b1d0c8d650b183a642c2837c56320dd417e2e4905ea5a700fc04141b18b9206c2968c3e70a994b3e257869d205d4b361f284cb08494b2e2168464a593159c963c6730ed14b168fd8756a58700e404152c18256022a28ac4f50e42145289cc74722714afe390871923114af63c09088a57717141f2854ca44f47fc3f8517f8b9245fa8a5c71122951fbe3f788cf244d4ae62e185af09a6177295bc5c30ace137c2f148c1918623043f2c5ab231d17462d585bb0fca1742821c6a7107b410c41e47e5910a230c3f292b58b560232952c71125494ace0bb91baa5632324429c88d10a5452e27985ab22954abe43588c8a3a7170c8e9514b8f2605348a552ad908a0ff2955c69d20154aa607780f30045028e0518180a54f233c3f791eca54b16ac92d52a38b761742950c17723d94a7e38491378ef244da94ec5af0982117a94dc8c311821e4a94cc8b10ea544fe0e7913ea52f05148d351c78aa2471a94ac7850f061822423c8b5108d4a4e447808d0fdb20dc3f6528fa51e2a1a948c5b123c54a3e14e8a6ca51b16c48fb52198b7e1dec90c528b8eb622bc466c8cf0b7e23343d752898b8644a28e3c1790b3e16ec3bd91c70ba14a1e891875aa50b233c46691c2a507220c46788cd22bf1dec1bc85bf22bd470e3bd91c2a5031cdc93b9143a45e208e8a18822a4ff167c3bd927d82f20dec8c0d18124f714942919066a4f30d443d052778ef60dd48ef52338b7e1dec398875b246622ba8f1c5c3036a478a93ac5c70d821ef43e08749071949ce2ac877b06f646028d5c5c907ca132c8d55271910a49be46187e5031142262e4838b211149b62e486c101ee1ef42a391d6a4d72154421522f8ef616fc917526981a2008a282c4f30a09499e05a8188a46b15642cf87310ef616fc91a52658b86177c2ed926389ca06ea40dc7f3116a206c176526187c6100292fc1450a33158428c513b8b4a44ea92ec7710c72153292dc14d2275496639e876ca4af05340c347c985a2061a002c00511021f22854c1d32151305605a8c149807283405a8c02a09717041c0904aa3db17048f651b587ca46d2435c88d10d521564678854a4ab01a4544525386fe0bb2928c769235a44d2927c5770ada061a926c6af22cd146627a8518a49713cc2aa814d0e1e169428351a589ea469287cc4f521f14926329855b00d20f8c2508400a48f16ec8f4917920b5229e45488a6a24f14fc89352458e7e19743b452438a9a1da433983f0a48316dc3cf4515879a145228cc71d0a310bb60f682eca47f132420a51218b82448291ec757061f0c3c460523b87163fd291cc37b20cf16fc8335237a41a1d5a8b1c5bf22c548d62e888832467233c466922ea4631c2c89b522f86f21eba916c42d0b2948ae38c8608a4531564828870f224947962dd859d0eee4792913c7e3031148960a685a50e1e44ea187c8c311610c36186854b061d488e3f5888d119148863bc921f8e161e4a833d067032548763a491f18b8e47c290dc4f30e12141a90cc73106c6458a90bc47f020148561af839ca427051404651838b0615ec8c152118b7644b48f4520f8b86478a906c65b1161482e3878756a4131cc48a3520782f6481289bc5bb0ab2167489b520585d6480e1a49201903247fe4618822a3fb13cc1de8502902f233c40b51fba2e622ba437c8cf10de14d28fcc7430e8e18228b4c57722d147de2e184df0ac6176a41ac837106947d646a885b9152216a8f9c4dd08c941268248575031147c63c087bea3df02d46c351bb8b820e048dd51ed86fa412a8f5c0b51b09415e399831f20ad47a62ac859f0ba1479e2dd87330ef60dd48f2c7af22ea17428f1c4e50bc1222e19185bb0ab2167c2e8888b111a20cc8f0c35d0739477e15c9062a3bb156c326875aa3b716fc1c1915e8b9b155c25a85cca3b303dc83a51d789a2123a8eac77722d1474e2d784d90bb5474633491cf0c11470e2df87372385473e3c2879ea27f18940f2511582ee1ddc1bd8187222a44fa8e6c5c9070a4614888817d004546ee3bb91bb2095472e2ab84b70b9d14662da8518a3931dec8e35197905a20cc467888d0fde222c8cb8192a1fb13d487e51c786c616fc8e347f9906e1fe28e3c883119e2084466834b04fa1ec28e2c5af09b617728e1c37f0f5d470645a881aa37f) (ReplayFast.packedGroup 6 0x1f0c92c87710f121e1c31a86210c1150ae1be9198a8530dcc0bd888321464b82a13c17b284b0ddc0ca542382f60dec3bd9180a843010c0f5541f8e621d5aa0ec7490d8a504aa0dd0b907814e8e07393a308e5506633c8770a82f063c0de541581ce0642a09c38723621efaa08ca8f0aa22a42a07c8411005503636286c30c11502e3de87bf0d5e0d6c9fbd3f708e9412e0bb904aa81305dc0c9540787e21532a02c14d1d054c1e0b29306a807039c9a044538a064c9422954018b4211349928502a7ff214c46b53fd8a0648369068752a7f721dc42653f98ef221da9fbc85f0ff206529fac711029a3a029f9c7e3214621549d5d3ab03214fc60728194a7df401c9f6c62120ba4fae2fc8724a7d3189c1eb53e7869220a446553e5918a1f929f1d07925454f8645c93dfa33a4a8a9eec6f90e494f6e04d80d6a7b30c7c3ab53d787ca12229ead2950f3d4c4e895914f26254f4e2d991a90a2e1c0c1dd92f0a7a315cc22753cf82ee061a9e6c8c9279746742e953c98d821ef29e3c42b10ed4f1626e86f2a78701141ec53c18b2211929dfc0450c4e0f729dec0e703294eee1f192e6a63f16642a884a9077a4c7a896c551225a173a995d32b0a0d4ee602e81fea0db130c83653b78e7a1dc29dad1870b9d4ece3c093b18e7a1ef29d7c6710c111cb61f1872ca75b18ac1ef52298e6648a2444c85b11114eae2988470a7530dcc0bd92e0a74f1cec15f53a58d6211d42398531274715d40c851e78aba479a9d0c05704654e7e2b184df0bc54e768958184a73716bc84a5399871606aa9cbc6750ed54e5607388aca72748dc2835391808a0f6a9c7d35711a94e3623791f50f594e2e2a581aaa71313249a3468b8d1600129c3c16f0e920e2c18853858b1e119a9c1c74907161f129c0c6790ce20f6a983c17b260d4dfe0298084a6fb1ddc9b6c73126d94dee0429379802605429bbc7bf0f7a0d6c357819708e64dd642d87f4a6e74a542ca53718eee1eb29b7c5330ead4db635887aca6d700fc01c8462a6d3163c232936788be01141ee53658b62176a9b1c04101ad4d862178608a6bf492c3879236a6bb15cc3d6535b879e107a8b4d0a322e645a482553598d12183432b86a71122225a9abc85b08e54d563bb93538e621eb29a8c01902a1100e2018845908a140a9a7c0a521514d363bd934b8e621eba9a4c6b70f654a5e3819296890b42142428436a68f0f942455345a48a4a543d153438e6247929a0c3e308e121f632a887d112d4cfe01f83d8a67b10bc2ca533b8136037a8dac17123694ce63fb8196a66f15942ed53358a76176a840d0810a054cce2cf92a302ee4cc644190a303214cb6040932ca65f45d4951532d8ace19e4966532b8cb622149515329a3ea11ba993c3bd0a0a112c992c85110d14c8e40b9056a64311d48fa87b0a63f141432d931d910a173a956c5a1077a4ab428248ab90f2235a3e6c46f0dca1f34455531b8b3e023298cc16900454c5e39893158eee1eba989d24f0f254c4631383daa61f10b4244530d87c611d2985c5b10bc11cb635a84748e4f1cb42f88726a61315942f153078ef60dcc83347fda07e1ff415a530582d2050a981c64103fd4c0684286caa5ff1ffc81f487f8f021f02002c00510fd4bf63fb88d725f71acc3d952f98e921efa97bc5630bb54bd631183daa18707cc86152f1a5e21d4a977c5ad0aba176a976c88125da4bbc1dd87030a394bce025862b03d54bc629783fca5df19343ae52ed908e220432683fd0a5e1d6a975c6c125d31e043de52e7885611ba972c04907b54b8e216848aa4eb1acc1bf87b2a4e716bc2ed525b8d6211ba929c62307ad48e640087df018d47a61f2841ca3cf16b42ef51d7807600fc28b51d180b215328e6c3d1233d472e0a2851aa36b05ac011519789321a74225846f10aa21328a4c65d23a144ce38b9132a22b49b493a50f78b4a496a846c16f239941a62d59114a09f16ec8cb4d378b924232467c5c9209d230e0bd9272917b1cdc92948bb8b32452245ac55923cd22ce18d9054915b0dec83448a9899246d244fc5c523ad22762dd91ca83b7187c0ed48958b564472449c5bb23d1223630b90f6906f082c69b41958b8206522eac5bb0ba90f061d983c087870ecc1e143c587660f12238c5bd08e1141e27985068a0713cc281450989e614222e9c5bb0ba51ebe2df87ae833317040cc41918b8206420cbc5c1032d1ec62df87b08f5b16fc3d647b58b7e1ed223bc5bd08ed11d62de847488df16f423744738b7a11ca414c8371051205641b881490f3223443c47eb911a1faa425c88d10951f4e45687d2903f22b440f487d917a21f241dc8bd1075224645e889e90a322a44284873916a21ca440c8b51165204645a881090eb230c43a484f9186213a407c8c3101d21de46788769043233c410482b90562272420c82b1081218644088608fab22043ea45eb917617aa3e3c8bb0f8d17ae44885ea90ff22542f5487d912617aa2bcc87f0af121ee43d857890f321f42bc487790ee15e243ac8790af114d643a853490e721cc29a487190e214d20f8c7310ef605ec91c41c9839207c22e6c5bb0b994b860b281938b82064a2e7c5bb0b9d4b7e00c82c2a5bb1bec09f82f3058146962af85b323491ece2df87b28a2b16d428a51398b8e44e28e2c5c3238944462e49110a5b706e4907519b83aa))) (q (ReplayFast.packedGroup 6 0x20a4412882710f2236443691c10fd61ed428282e905d6062c319868f077e05840b380950009014615c814d0b4a0b7c4068813104221ac93b8507160a153ca7d928900a11ce619883190e72230482b95070b624a243c0853d2a05541e39c8331066e230438794fd829a0554a7e5057829a1694387905691832a8c4608703289e16c4944853d29de54169408af291832a8c18c88c115e216c4944853d0a9e4f3c57987812a0747c41cf87a4aa030a9c4f048c182f21de4a7f8a6111822344a7d91c315e553fe15c837324061a2a82bc55520ad517e0a685a50aaa0c64387833120af52749c94e21899e17823acc5550ab62b1239cc3310632291c51e85550e1e1ccc3ac939f2912290452185a10e711d66523870f0aaa0cc451e83190eb2059451b93cf29f629423acc331147a1ccc523870f0aaa0cdc18c875914a21d5c457881728bd1d665258a470e1e1554a7d8a370eb2193452085632512178c39384e1098e273c52280e7020238823acd4fb146e1ccc3ac88af102e415aa77c78129dd53f63938e9e98e71ad463954fba716177c8d9c53d0a7e46ca9c5c5830b020e249c594f987121efaa7bc7090e6952262d79488a9eb13840408563084953ce2b184e10bc553c63848ef8a9df1e8c1cf91f0a46f136c2f050558d3a1de43ca4739877a1cd691b85028d17059482b414f886e16520a3c7f710390266a29819880a313cca5f8929124a299c58182b902f60dcc2e085a30e221de41a48825104e208440891c10fee21e445f905505ba0b9c17581990f2e053c0a387350e72026402886190d1553b63888e8a88a716841de8452a9d71c2c89b505786e6415aa74c59d2855539e43c88c8a9cb1c9c77c54e3847a3e12a70c6a30f29537e1b8823d1ec5537633b84e30841536e29f85dea8571c2ca1554d98b3a22d26c5cd8b04a2096c6cc4d8b9e0a094c6c554d7827205caa6ac5f90e51534e02394d18c5207aaa67c6b3203953361b98ed2a997002400c8156a9931c3c61c54bd8ab252f2a63c4d5010953162b692a2a9871ecca60d1750b9d52fe0b28a66a97b15545754409883210242a654bb8c7218dc2a654b98b32141aa5bd4b515de15642ad8ac6a96b15442a98ac6a96718a439454b18c421e82a57d00f1f560b3c79548cd919a173aa56c5c90b8e0e5aa55c599272552a61de8504a94f4abc88e54a58e161ddc962d2c50f5d528e8ce85cea9431d5ca4fd1230b9d527639887331559526e0738d14a9330024124549789a204d2a4ac3bd2801524e26685e0a92315bc2b69066a91313642f0545f86ea415aa2dc5630bbd513e387870b15e150c61fc8eeca85748f491053f785720dd439b9201a4ee480417553cf8e664b148e14d6382f216ac0c44d159ac6044468a47ef8976174a21dc59f279d0f861f08a8e880705e40c443e1a8be28ec54385a5087606e40db8a9313aa29540bb87ef152e4a34544855307c22a649fb8a850806489454a5369a51a16c426c936922dd4fde9468a890aa616c42e084f302ca412c39b87f10fe6196c43983e3151a133499b924b15290f860db8a550372275448088ff25aa513c5428a950e1e0f823f7c17713aa16943f78a8527ee2a642018a950e121cc492ac77706f61f948a287ae88071594a3683330e82474c38191770ee22a2c54486490cea0ef4256855314da495420153f78e920e1c3df87c30b021abc36091f7151a2a24072837707c612849fb47ef82ee16943f78a950e120f848dd8a9887c31ccc2aa81650b8213cca0887f10fe6196c44088730a060f841dd942b1512158c26f841d0c9219dc3ac832514d950ae1f083e3077a2a3454584cd0d824c3aa08c16528551fbe0b281770b821694279856523a62a2c05a87ef15321ddc1c0904b0e6e1fc43f987f710ea235c214842b0f6a2a3435784cd09120f841f288730aa62a223f7c1770fde50c2995c6af0dd510ee51d85a509e6517c543941128b623fc4808a91152616eca448a8525aa2a6499583a502f21dec0a690f7030e1c0c38787e30fce44ac54a887710ce22143b585050b9e1974334843b252a4904545532ba8222a442d287a10e064caaa47c3330e8245da466c8cd11054cae0a6932aa91b1dec43b54898b4a522454c817924ee05340c3948b8fd6209aa44c90111fe513c54a948782f248920adc5b708bd05560ad800b02a952162d2929320a1520e283881590da205416f54818e121d5aa3fc88328fb45cc917547b8ace19cc20e54798c7607faa3bc5a520a2221489593cea8eb1f948a787f0a8e70024042547186ee3fd2a37c73101ca22b2a2fca8728be06e415389d4a8db1594897c333225d51ae43b87e2a8cf412c3fb88d728cd51a638187a0a8cf0e0439b92faa64f154c99354398b6250e2a2fd45f151d51963598e9ca8c7010c06b5461814a008aa2fca3b28be4144548545f910a44ac2d2817924ad51760bb91192751516ea088a3b152e51660bc92a4a8af1ddc8a55455a54e220aa29d37508e951462bf85daa89f462c96b83a10f41513604f8248a89745a4441544989861232a23c03f07bd51161dc8594a61b2154986544386620ea2a14d429254546661c19198a88316642e7543f8d821222a1ed18720a150ee83287b2a8731e0496b83a10f4950de388918ea86b18d48d854338a9606c2a18c90111fe1cf49d48a85070e50be199942d8f7e) (q (ReplayFast.packedGroup 6 0xa647c08a1d03662f1a98ed12b263949be1a792d505362a12506c2a714193e0611e817906ee03b40ca8f810fe2097c9375595859e3a7aac9cd8f04be3cd2ac8c2791e15563e6c3958d9dea0964766558b86863b32943d287069e1e043e095792b1308f476655879dba56161638eb0aaff3ddc1638f0aa0c342c434a90610b2955f62da853d039e55540f585ef0be655aaa4fd49f0eb555e634a8246aaeb547c09a556b8b6a1e04ab591f8a50f0d3c96a957f05722a12602d1892ada48946024f9f8ab2193c94392a29e270ae45a6481986e63ed2345c17b0d160dcc40c4f039e0609541288f129e073da412e8f029e2b09e413b8f409e1b14f4abc957d23f2005caba4e3b9e1a3e7c78a82d71c753e7e16a82d31ccd3c367cf8e5f05b23c32ac1cfa11f7e1d447db55818aaa4892abfd2d52a763b52abec01f004247e2abdc04102b155e6006800f23f1206640c91ff06894ee62d480bb0315063632093b88307060c2b7818caaef55dc25884bb15ad55de4f284af13b955d60a88023076a145aab9c559254555c694292a2aadf08f47bf556d8b6a55ae390879eaad311ccab3c56b0b9d559603d8134aac7166c2e7556187124aa2aafc59b095e173aaaec09b01b14126442884f2256167c824555b813e0362aacc6f308fe1baaaabc0470a395556023804b0a2d554e2fd86010d9555462fa800d0c0e054439291a6aa9f17bc365554d83fe1d1c32087c4aa970f1ca6e549182ca1ccc2ac8381250a52449515285a50a220aa25d44b2545552695f86eeaa8f135437955458b3a173a9cec7f1016a16a49ce55438ae611baaa0d1730f594ffe21586b1089e4ffc3d655378aba16b4a9a86fb208254daa9fc55d0b5a54ce8cf9533234d54f61d285deaa770afc37f86fd0f7d54e62d9851caa6f1c943138516aa6b469c8cf813d2a6701240a8543b870250ec82551fb8eae47ec3d65531a52a4f72a97c00701b154b682f952b036234dc2c883ed091554ae2a4816d091654a621a8022aa4f123c24685490b2206c287cc55f21f13b2613d82891d913ade1408eb6aa4b17dc33d55238b0606aaa90c37f2651547e02080450a2d4ca635b83e308564ca43da52a9a8d24aa2a8ed2950f49546e38381a8a5534aa4845d469035e06b40b6908aaa3347e43e1551780f601d40115515813603faa89c1ff046954462c7845eaa1f0294367550b8c4e1822a82c133025a116c27193c2a87b428c95052e18a7e15242115229a87a4b8204ac3ed01ea122a028c0512a16541404a8331063248a451e52c5a93a2ab43bd92c4aa1b17fc39454dd81025372a85c095148d54261d28faaa3cb1cdc8f25507a44e0d22a82c09528bd51a60be81690355517e19b8a4ca60b1c4445d52a7a81e0f02892c17d2609207615f86ff0df61e8a389c17b0ef253fa175c37302ca1a2c0bd881d0fee0662028c09500a2292204ac71305d60254028833102ee2a94575924b254e218a45ac01904911c4e04a859f00a20baca5e817706624a8c44188852146196c92591ed15450bae19b833115520cdc04a82eb0b3e1c4ca2e42eb866e014457b4095866e0bac19883191552299c04a835b07122c1439b92770ef60ae441291ff2382234417482830f69025619b8aef0e260554892809520be0cdc1988aa90e26055445a83a5035e0af42a582b923e2398c1ba8b04916b0cdc0aa87131d05025619b815506622aa40288af715de1c4c45a89e7012a517ca348ad922de1e0c15f9503857253be1b88e62a8d315442d284b10b9e221432d94690a0d517e1a782991529025657787130e4e2c0c04a8711074a38da45acaef036603bc1d688b5224b1c9c58190578e223a7a45ac34f152a091411e83711cad205615389e685d70c64198805105d6415c9c994bd0e1e492c0a688151169415e1c490569253492c0a6881585722052175c051297a055419b833106320bac1d291250e1e16940a6892928bd537e15c8aaaa8bf0bac18c833100a20e94a2f9124a957195c03687d5113544968929393aa0a2a8a892d12523e21e041a7854b0e861f0415f8aa314c22a3c88882b90d9e537a900c17d0b294496a5e8aa315d62bc4399859f28550bae028833705d62bac2cf920106622a8c399805115d652f418c87a125461c0c89244ed88fe13b29afc03901b14c662158472a4cf09b492dc275246f027c12642eb85d601440aa8337063252f438785a5029a24a69c98e9f0e5e47c43934925829a38e2175c31906620144a5e82eb15461c3c0a688b5954a5274a5542eb80a20bac5758af30b3e22d2175c733297a0c649af405182aa0cdc198831900a20e941d181b705d62494494905794ae1ccc82b8a6092530bac494881324031c9ca27900e92530bac494949d1546415e2aa935e9253051c175492586320cc419b815500a20e941d182eb036e28dc51e81478d16051c9d448c18b52499a409c5b10e710bae0db8713012a16c439c82eb169a2e8c58e83811cf10bae5548a67297e2c141c082ea8e731e043d240958e261c9c04a8aee8e2729340a68aee8e0f05b498c405186620cdc39c80508d1f12ac21583e324b50efe2d7923685d71cdc15c920080a32bbc0288a4c812b2c0c3888e8080a32aa415c8179029a1694279892512520c6402887030e221c1c3898b030b624a24a2d853d0a9e2b2ca778b050b7e1cdc93b877b06ea) (ReplayFast.packedGroup 6 0x1f02871c4f521c548f684b863f09021b2a242c595014e12128cbc731247a44727e0c42b0b4e465a6d4cfc71b5211247e0496f820a04c24b4c96912de26a435089c6a9471c3c38589b6934b528c464496b8e6e3f6a4b4c9690d3a1a8c4b54969934a1a7c4b4564591a2453c3c753ff89324ffa94ec3b507724a72b21c55d0b5a467ab1ec3b90c020edc2fd84cf2c7959061da83b70bf617cc2b184e1083a107c040867cac7f1e2c2ca563d8d921222b1dce3b1cea0b1c72156398d921242b1bc5930f4934ce495864d121d2f1e5e389ba906f34cc41b8eff042634fab1ac17b2c670dec3d796318a66064ab17c675046d58b61a783b0ac57003c00e80d701be58a626e815aac4f1c0cb12c55321ed4ef61bd93bcac47130c0ad49a1892651ec0ad89919342125c25489909343268424e898e82b70ed41dc815aac431344b104dab9b5609546cb562187720edca1f547b876a0edca3d561f8b3249c4a20561d8ac2145ab0dcd8b07c1446e0b78314937305342d2911a935726ac4cf83bd137103c60788435091547a626491e8ac331abc32486eaac2f16b428b43478a260f721a2c3470aee0d129d7c665275d50b631a86910c111e662b2873d28591e463c8856d0f3158560b28190a30305dc8c056138ba6461c0ca56118ff223649a4560f910645ccacf560986ee5822b06c00700120412b05c37706f22eeab04c5c70b920dc41bc8bcaac03091412380092c01581e0e982490c02008ab02c00d01bd580e0e18cc8ac0317bc0f355ff813e0912afec6250086079aafdc63b03f157e610a825b14d957de31d82f703f157d6312822d007a079aaf5c2272bd557ce03687d5100157c632081fc88df10ac3bb846eabdf106c04355ed86e62f6aaf5c63b00ae07f265cccb90b8e1724ae055e98c8207e2af3c05d03ed579634486a6abc718ecae655e180ae07eaaefc05703ed577602b95db8c7607ea2bdc5870af61e92aecc10b0569575e09586f0abab0424ae9c04d00d52ea607480e517514c1e39b9306aba345ec3d855cf8b3a508a1cac5c70b920e52ae6c1fb002e1822ae5c883214657260768194ab8f0d843bd859d230157161c98310a4fb16ac3bc927cab871b4437555c186be56fe1bb837917b556f602b864103f556ee02781c8ab730fec32b55b7820e0402adac053020956ce3178656ab5b1a54ad655b182ee167c0c254418aa25102ad7d1730f6156b632086d0a9db190486542e9829a53b2173c2e90a660b9aad5c567011102fe01883c1217202faad4c029207d569e30c95a5216742cc35355a5805e40faad1d0bf07b600fc11c45e9882642fa2f2c5e50bd21a9aad0c8410fad567e35b87b0ab3b152c3de87bf0c820c240ff559b8df60b02aaec03902325572accc6210c6a1a5482e87170c11565e71c8eb105a63b72abec5610b6a1c748cf556b8d7e0fac244554d87a2117aaa2c0f920fd4dce2db9372882f105c311803f07b9114e2a98452a993155c24e85cea50f155caa2526f8aae175292dcaaf234a2ac291bc05d2a99148629085310b9e461c0c951fb82de0e140d981ae88df128c358917b0f5a148c29785cf111211ba8bdc8d511ae216c8ce846f0a42173a87ac59f22f64a8a7edc557096a23327ecd25b048d3e0601f8623082e0f6a79dcfdb0dbe3f6279cc2650086037a78ac94f0c9a2502786c31d14fd25de39891fa92c726ec4de897712c6193c19281ed1e893c1e2da85b707bd3c0e0e981d103aa3c547b1827f1e7137be31387a09a670854106821b1a6536be7958c3f84b636da61dd0f501b130e636084e90de5302e01d80889813007400780de98073fbc7bc82591b5d2f1e4de864d132926b634a923692cf259c4d68997095e263a4d6c4b5095226924b3c9bb132a127c4d642e598062cd2171c2e305ca16d496b92d512cd287626085da943718a40f249758086078a4b3c3a911c7014419f42e58e720b8e47182b912ce0d3c96b8a9505ca259c471928725aa54ec1a791f10a861e043e092d70b8e28741718a1b036655e4604897501ba16dc8238bc69813152c79c818d036205fc5e38d95180b097c7b44bc781ae010c7814a1d978e287486e8f62978f09547d84a1d9b46097c7d84a1b86e6299a125c6950495283615c8fa092eb09541298da492cf238c18f82e591c64a1c1d292d52a760d3c3c087c11faa09e4abc8f5f05ca3cec0c682851bdd259612a8f9a91c74a1c1a792d51436238c14d8c0703722832471ca1b250e0d3c8f887430f021f0496a896511c62d2c0dc829913e5238e96a8aa70f021f048f88743069e4a1c50d896525aa1ae447189670f0216d4ab6956b003a3c32471c975053206e4471496794364b5c96a8967187630e4a5e94c9142f05e487b49678f021f041a795790d8247c43a1928712ca4b5c96a81b70b6206e43cf870312ce169450b8c351f022f1a50bc14d02f2155489d49678532285a4b2c78125aa0e644b3896518124624ab683e094370d3c8f887430f021f0496a926f143a156450d8b3512ce259460481791809286e50e926f05324b5451e855923e21d0c3c087c125aa302c50d88e511c646240bc956d244a285a605d287074a0d3c8f892d503661e043e095790ab254ec0bc823d14ae0ddc7b18f71058e0b2c78390f72afa2a8a50ed26f250e0d3c3c087c125ae4b545a68c0b187e167c3608c352af2)))) (q (q (ReplayFast.packedGroup 6 0x127c4ef578195922b8c25089e4acff1c2c194839d106222049b7967f0ade44829b7c52526dd5dfe23d854caefb169c43b844188821e52881c5172206469abbdc36b03295de69118188ae6f0eecb9b577789c61bcabbacd3104263ac29f9c0e708564fcc0c457418a4a5d02bb9c27b06955dc61cc83531dc55dbe2aa870f2ea55db627285e2909312ac424576b82ba064abb4c5550e1e05dc87b576786c2416abb2c32b2e8d2fde3268bf6ae2f5c5cbb05763877a5d82424c5a1077a1934424573d88565cf2bb0c5550b42140abafc74b25a15a9e13296a69093156c424575d871a1efabadc3911dcd5d662d3918e98f31c2c3878c78aeaf0ca40bd83612eab5d4c2929120aea70d840bd832920b64484ba08830aea31cc49ca574f899a4bbaba6d1390cf54ff62aa93fcadcb1cc40bd837b0ef65b949a588d111a647fc440875305960d22ba5c0ed28155d261949218a5e320dc5364ee99dd22ad2434c563098e176a424c50310d2196c42488b125e15d1e3278754ae8b1a6421b57438936113298bc36f262d0646073842b0b4e17040bd83610ef206540c887f10a5621d2ba0c88126dd5cfe11d834a9dd30ef47744451a5621142b9ec49b08e15ceeb978450a80712b4215940285e70bcc2a650fd8aba43f2b9cc56307ca131c20f50eb876e43aab9bc1452c2d3bbe2ae951f2da91f463ed87d09dd33ba49298eeea1371b0426694932136176a0c8c5c103215cd62938874ae6746243de567b8e921ef20c8c42b01ce126cb3d81910a4e21d43f85731899e0252b97c3bb0e06590ab96c6770dd95cae0fa83128eaf1ccc1918756ae5310ac3ae4bfd853a0a945fe57278e121e4a07ac0f500455c963a387c4ae470e0c98b52cd8abe4b32b90c4cb08295c7e24c80ed2cf903d68da81f300ea03d4b8ec3ed00c95c6e24c80ed03324dd4b3e571981021092b8bc85b10d15c5642d887aae2710ac42a88772e23149c973570f86c20dec62e570d8bea181c392570b826a11fc09657098bde5c1e126826eae0b18a4137570380865a8a9f5c5ed27d55c061948ab6a7cf4f9c8c756ff8be618143925693839e5a4ab7ec641046d5bee2f985fb0cf958fe3028601077258fab7cc5f30bf619eab7bd4bb0cf558e62fd83b70c020ee4b1c56f581ca0baab79c5f50bfa19f2b78c09b00a603eab77c315061a1d1416156ed94f201a44f056eb80a20ec2b74c413082208e49d6c04b27590f661ec83d7217e00fc3118238adcf37bc1eb56e58e621dec1bd928aadc709342f785f70cf95b8602381e8adbf106c34156dd813603eab6dc13d05855b6685f9642adaf07dc0fc80610c895b562ae90fd2622585ab69c41323ae0f6ab32c49907065992b68c0ab04990fa61f490e2ad9f073c0e9826aad9b0cc411c56cb847208c431d905c97ef193c5fb52f588224bd290dc55524355b2653c832515455b1e29e853f062101e61f4807908455b162f785ff0e491e2e37c878b0bde4f72b61c053010559163bb9644ad832bcc1de8acead7f0e1c97c56bd8bde17fc39156bb865629eab5cc30d062a05ac161568784665a1c11c56b78bfe091ab5ac30506061532b59c2a713c55ac63a487c2ac8b591498b56af8a721652b56c6fb2d114fe62e093f8ad5710ac24b86b722f61ecab54c4972ac55a9e04f80daad4b1a8c3c856a38c5207a2a52c73129495a861d18ee2ad3f09b43c28fd8ad3b17141f290e2ad373fa41d28ef8ad3312a425889daa7434e8411c56978ab2166c3879080ad2b0de4466569383a609b29d0d3a1010930e661c86eaad230dec9a6568f8d4602dc227568d81ce502ab45c3e501e14f6639993d8a10312a41de90810b9d5a263148724ad0f015c0ff568589522332a86c5ef2a195a0e11e834aad0315dc0ca430f861e1d52b3fc39d224220bc2bb914f243d59f635a9318acf710ac07381912cf34dd423853d18f2a15b49e856778e161a743c8567588560f8cb2f4fef8cc219b48d84c578e161c3c62b4fa59fde3df41a18fa4ace709242f781eaace30edc27b854cacdf03240678022acdb371c1678da6acd73f5c7f384491b5959a62f785f70d01599e0ea81d10625482e2a184f905860c4a5e5c361179525262aa920a928f2344422d1ff06911d7627985a110e901ce4a38949004501c642283fc800301c400080728eab1d54291875caccb1cc435896638f6659868fa9318a7f305ec9fc47358ab616841de870f0e69536e0d681af0b06536a9a3c4cb268d597e398877b0d624e323e6c69d0c9a12ac21583e30f9959762b184c70bb953de2d383bd29ed596e1b1835d16a1596629d85dcacaf133c2ee853b0a7e122caf1c591035152a62d094a897970d741b18bcaab9b0744ae655a783a2578aa25c2612b4d3f7e2cf944a9e773f7c79d468b85721a2a82ac5a720a953fe0bd94fea55b154c956562f866e58ba93ac73724e95956a5e8aeea28305dc8a043478c4e0d1a50ec5af14395676030959caa8b10d4aa24f39813e3ce2b29c0a504894e662b29258915305bc9cc41db8b8e22a20e3c1c703b52236018888cac2f1574b0b54fb836e53eab28c5b1266d14562af8514ac9f1dec1b1934aac9b425c977847d218a18fc26f86caac970c8c1b356498aaa5162a1cd439227951de0a69476ac6b0d2441391ff0fee2344b1a5529891e12341f69528ac8f1d1c3a191b12312) (q (ReplayFast.packedGroup 6 0x464e2db91f2a09f51542e74ee9aff22342663c59f27c656c2485d20d0a0d241e387884890e70fac2a6475b8ca60cac3ad48078b365aaa3e7c7812ada4afc372d1ad231102c632486e480eb02c41df887300ea242448680b102ee4f9455b85590b3e4a8c93f9477110622144438abf156a428c89588812ffe061c55781452a922ae432697ef05ae5df43a945218f0245ba0c2c1772325058e057904e8173003400f8150816301d49f280b10b62192c84c8ab115722abc255864d01722afc0af8ab3099e4294774415f895659d205cc5b121322abc3258ab90f02479c55a8cc7109102c6058807510e62adc93f8abe816301d44398ab70ab22ac42d492a3110a196c058924b156902c64398075156e2ac40c282010ab216a49518887108e221489588832146241c4858177020e5ffc55784a906ee064c0ca852102c6057c0c497c1016202e43e387cf100e01ac200864d2bb144563c09114830b01d453893e50b6a21cc55b8559156216a49518887108e2204442912b1106428c0bb97ff155e12a4329837703260654290853301c60ff420087530776019c8d087030a3a05140c257ffa7522a6c3a484f50abe0ddc0c9819502ba03b495d8ab2affb1e04ab69646a83f1c0ca0f579181025e42439c075147d15c6255868f0d6210ac1f18859271a15c443957fba34e14742af90beac8f591c3df57f9a3fe0d2aaa4c7812a915fde1958a70afeb095c76057f383b229c2be4ceb104063aea382d1630e0a0e72a82c13d01d7011c0ac407580ea4f94a8280eb054a0dac32597c916015fa690c8b00af931cc4bd6c1772c9e1decb80c8ad2f922342075c32900ea5414075970124322beab3cd139082b41743cf4075854a4f9407583f32a0a01d42d885e1099e124c20a835b0c96172c0bb96792fd101d603a97acab9b0ef45754075afe62bd49f287812b9a03ac88a83290f021d243de86bd0f7e171c3a7818f00ea3b72bf9d50501d60ca4b80434780920d1abf8c2b706255fbe25a855b0b6a4bb2bf6c2a5052e2a4abf5c73323b95fa657a83bf15ad5416a8297a0afcb08dc118866d03d554161949504aa931374aa49240a68f22bc9a388b8af7f18ac1ee5505aa0a063cbdf5505aa0a5eb60c797acaa0b57349f28edd0f02171c32580eb0e9e063c3a491150f7a1efc35e807585f25f9477980750b6a5d5c3c08cc78e061e7a03accc707e615a42a683f1218a01d4a8294311a615f963c087bd198e171c32583f30cda08bc3738d31026a3bc409983f7013643140828eed0a9a001c00a80171e0e15a4aa4879eafbf145c98891a6a7c31cc4945875b0ada4f82945c73125155eee02381e2ae03156cbdd4eeb8c9a3baab25c28d1d9957363a7834106523b72a62c6412b9945e68bc9050a68f45cc8ce94c4a41f07540e88316a09f04b409a80e3092611c2382c82f2256493a325c5b1241d03ae07593e50b6242642f084e50c1f0a945644415a25214f48f8414b8e0643f2075d04f2fbe0ddc5249701243203ac2e38afa81d7592c552817b123a24642e0921922420e7457d815d0a4a14cc0b1815f105a20bc4188749214644ac440819526de1d6c07180eb01da183c57084cb07ca41d49a3841521c62b5421486c115d616a457a875d0e0a0234325877f02960012ba9c2811d75413ebef832906c205ec2ac97bb2ece5d4c82787030e1e166cbf28a46afcf03b453b57e5a34a290a1efcdef07bd5e4626b9790afc7428c8a657dfafbe2b1c52083292f755f863c09240afbf156456353e5aee24f9455e577d8a66464a94dc7790b464a6a9f2d3e5077e5dc4bbe8709226e2adabbed3e52ee22ad4be1977129d62adabb0c38303294f96bb893e515610ffe1f1849507fd4f96bbe97df2ee22ad4384977127ca5d841de94f3155d4f9638493e5147d5f7e8f3977ca7cb219c9f242ed82ca0df4176577dafbe5dc4558977d156d206e0b2837d103647b2befd771147d5f762c0975cafb716acbed57198a8e14f433b9718afb71a8cbe092230f294b8e26292e2ab17562c76a577d8ab25e146628885225605dc2e087792efa358a0ccc16503315f664408752af2f0cacbcb57d784be36aabeac8c9233a1732be9c053004552062aa9480afa31c2442454f78ab653dabe7c4dd02695f363268a40af97059455557c9a3fe5dcaa62d4c5269528ce15182a514655f1e13e834aaf8b3aec1408ddeaf87136c85257c18b5202ec0c457bf86c25ef61c98ee6af770d8487a57b982f658d2bdbc4dd08c55ed62f98022af670f4428e57b189ba04c2bd7c879104d5eb61b0838d1dcd5eae21684c508c95df64418885229e5df298bd31711a247fc3bb836f0e6205ecbb988aca77b05ec9de57a9816606225b4cb69092a2e0abd3c08102695e9602e80faae2f0ef4b8b93baae5f547c06c478f88965cbc3c757a3853a2cb2bd0c2a514955e7e84d86c1099a15fc2c084890a8e1ef2bcec69d0b5602d4259818927a31fa43f6885111964f429ddc49527755e6e15182a513c959e65718ac908560f8c076967903295e662ac9784a437168c90d57978ca61d52bcac0d308c55e4e2d1918eaf23034c09a56598b5e1304b2c930eaf1f479ca72578d89821772bc5c22921995e261e89642af0f15bc95153dd8e4e163c2c0954d27b95e162ce92a2a9431564a50567f86d659fabc1d783094e12e4561578393b6) (ReplayFast.packedGroup 6 0x418aae8c6b708565742c80c31b07394d0e2ac9342a7bf148c9ef58ff86c60e72c7ec8d10f5d63ee8448593038a22a2c7cc7f10fea149e43a885b0a4e11dabbdd7732ef563de19191e0b1eb1cdc1b48704b1e7018c0fd58f1a26a1e1c9d858ef8e6653a29f3c77927cd63b63bc82b927cd6256c4a8882a65f1564997964eb1d71accb185825a0163cac12b8f7ea4f749ecb198882a6d313642d887a50f424da42c79824b1d31d24ba558e78b5a475cb6a58e5892e558cc388882b1c71cf43e158e18c76432ab76d6ed15893ea631183dc8daf110c1fb83c0897b10441eb433b8dae11b425e42fd849e09120fec53f05fa07f217fc2fd05fd07f619d81fd00c2153275bcfa91d6e376a7d4c28905063752794c0110012021a787cea71d6b080c75a4e3f9f5238fc79482d11e1d3ea67d48e61059e3a027d4c2d9059a3ea2c6fc0110012020ac6ec6d92bc9636e36b95e4b1b300cc01b8e92b1af05bc9ae8593036163560da94f2a5ef138497b58d387120b8ac68c73702ca05ec3bd82b92409633e455959eb19b014ca8a51b982fa06a2347c69d0b561ddc34791b910ad595e2679656ab17562c77358cb84d257f2c64d8c905a60b347d058c99cee0b1c73458c79c720b3476a58c59e563a0c1668faab18735541fc8ffcb1830f9c21140db803a003c06d475f8c421d7c39258bf8026006407f4a2f8dc60fec51758bd8db61b7c81c58bb82760602c5cc8552cf92dde2cc859b0b3e2dda998c1772662174ac5bc0a504e162d61a787a0b1671b3c377522982ee48a2781c2b91e0531b62d485ab18d9527e2ac949ea6671564999561386e2481284cc1772c253b660da90989d573b6475555a18c220fe400095a1078162c613881e2a247156432685cd22461d4ac57c8c9233a5102bdac1cf2f6a07a26accf4f041a082c10190191ab23cbcc56c03d315718940f458a983da0dc47a758a7a3fe0d12c52c4fb09ea0562c51c6dd0db640b2a67c379299d628637d82beac2b05ecb0a589f8b4e02d498e8d62a45716d4ab6922b0f3d62766c5827314d9626e0268025021201b2c4cc0a5049950ce2429432b12f06d49cf4f3f863a07b415c8f3eb02f220c4478821106a0d241ce82b7302d625642a917308e562462d5912b229e4ad4c48918eb1271f8c45f92b50fca62460a2814aa85f0e1c3a48561285d623e05a8da185723682c46c6c12765622e244848d07da03eac44c01103f5621e395961d0e496216131986105860064b39588384c60912c40c2152b4961fe04880c0b0fb015c10f80889e373c6c1068efa9d573a9410c8eaab0f70cac54a4e3d9c7a0b4478e4ed9842a084476c58798c8a501ac3bc39906524132c3ac697048d61ce2cd84b10ba561c62de859b278d61be2da87810f3d5b06b608adcb0db3a7c7f482d31e6d61ae09d8150b0d313d427c872aa5f70db497d586786be43d29aec7490f8911ce23a84730a5e4d72c32d7c70f61595e07b9657036a15fc2c1848b30c715240d44197832e065429885330aea15dc23b91f50f696186005800904c609242ff82c2b0bf0fe41e0585d857a0afc00985f903fd4f2e9e59274b0b70cdc1d8585989ca4c22c2bc5532295451e2919146a9d31564a7458558b3e4a8abbdc17b2ef5614e1c692d6b0a3462cbf0584f8cde198c8d8527b82f61dec93d85d4b09b13548b353a390aa428c9d156d18b3a174a8e6c71f0ac24732471c8e3067959f624c967cacaf06d4b2b54b98aa252e2a54c5532951439e34c96d0858b0c0487382c50499490e9229242a58b156496253d38ab64f4a4b1d6fb12c54bb62ad92ecaaa3007caa8559983a65662994c4952651548639b9520aa5705a4a9554138e92504ac25c6af0f69612629787b4a32316748c89784b08f1c748d258398ac260e2c22c6fb0e55610e441968187065a02c1cc71d225d58ce0bd917321461decb19582982ca60a2b40d0a32d0260e2bd2c0a52f495a060729680a4df12dc93758418cc60f9c20e542581da5092b8cc5670ce61da43b59719067160fe33a8770ac63428c8b987b10f6615dcb18583d8eee0c6c8b6476f866a1dbac1dc5cd155d60e68b990a3070614b48cc58378e7e1dc2c1ad1870ba560ce9d78238af675344bd981eab0630ee41da8466b05f1ddc3ca4d6d822235b2c16c703223960ae39e92590ed219d419c5339ab3e235c0769338b0531cdc83358278ac246a29e5d3cb11ad6096313845eb047005c00e83b701f6122ac10c6690ed51c363868004b03f0c7c54d581da1464f929a3c559268d5a2e265968a8cbf19ac32f56a780865a9ac0dc4cb025d60662ce9220b02f0c64188465f8cbe1822c0ac4310159604e232842f2da209c2a22c4f7288960463a491a907a214fc90791b0b01f1b04a24580d87d64a52c05c4bb0ba9602631f86cab00f153400a83f0b00b17cc3028728b007167488e580189f21ca2bffc42d09195fe638793d8aefb1de4b55c69f0f29576607689deab6319dc20e5449885a5122916c5c524594eae42a90a30aee15cc9d5556987a6145a9d2c0e72749559e87c90af2349552641d8896a747039c9d1853108e94f960bd93e4a8ab1fd4851885b1106559c23854258f7a1efc357835b284a06542b785750b9e2224239543f8e920e1c3e154258fea428c42d88832ad14f960729424a41b1344a1f51f382521bca8d0c3eb113d))) (q (ReplayFast.packedGroup 6 0x667626b8464a86b1cf4c7194350f7d666e3b48a1b106d431686281b0b32b44cc3b459938b8e57a4b6b858b27613d060f68f40a7b707b49ed598f85ee57a2c65c03b02ad5efe38e87a0ab1b19ccaa35345aafa1c742da8def2689480e90182e6aaaf07e4af486430f8551163fb93a88a9706bc0d6854b0b2653e20fbc1f92bce07dc2fd800721154f6e15c8f4186e23d029c8d1c105cd498e00e802103025112903c4c927ad46360bb92a4a1d349dc0bc88270fd6495a765c3a305c53b1650d87a09d8706dc52a4e2183723882760ca1b2aae078a75fc1b311513af626c92ee9d4316a49f94d7f86ba4632695c2b9240d225e8f3926325dd20ee2da8738900b137c97747d78e2e46223e3d09b0d8216049d8475180a20e8c8f3465988b64bd222ec48b0da1072e31193908393010c01340978396025c02687c6804f4d4406b4001847a117475f8ebd1d86185c01399951d42093ccc981c9045208ac695958d1d8a00046bf865933390726765861707e6078c0f2800b008e00f42f886251c4e34ac7628ec1107220140e4445db32a3a84127845d33263b2c0f1804705ae389a32cc8971c4e010c3eb445db32a3a8475e8ec30c2e009c1f98201049e56346bf804329a23b2ca1086251d8a1b7c3a88659112e20ec7608e2708ba34ac0409985234a0552760c03521d13af6cca8ea11d67093c97947d7907611720e4c2d11d7a0b0417082f11d66013c318820f0391009e9ed8d2b332a3a84127958d1afe3b0401398cb216a3b1476183f9043629ca013c24f332a3a84ac68d7f00865344765861527b634ac10080270f5218943158ec51d860fe436f845d107e226ccce998f0cb1117601583f907863e2427e843902b200648854027849e6654750958d1afe010c9ed8d2b1c4e000476190bf2f7e1174bd94001804e080412799951d4256346bf8043333621043eb800107f23b143129420b33b080410e822b1d663b1431883f90dbe195accdc027049e6654750958d1afe010ca688ecb0c2a43a41fc8ec50c4a07aa9edd9951d42093c01e958d1afe666410f8eb30502375c08c93dab333093c01e81e2b32f0154041406f810a004406b400180de0004026810727b6375accac2571d99664e12786292842563acc6d98d1b055fd6bfa8ee0b32317fc39540b7b32202dc05d89ceb32327740598a42b31f1d4475f598d9dc20964760598baa921962cc4c24f01b9661e1f98084b30b093cac680dd1aff361412a8d7eb3071c0ca9a521586521c2c90a59818e0615848d352158fca232c41a9214b2ff0e74c48882ea0cf0dbcb18452b8a5614a483344738ff223643fa885b01ce1ac4239597db29241948ed452d91a21fc43bd852d2299605e0bc9816b2f7159c3a08335283165e630f83c3281f503c0e3597780ba03facb5d96b2951555e0259556b2eb0d3c3d253839152164c9c1444d8e0e15320b1c3e30856058c226597387c6128423a53218d6e4c82cb8c77b0f615a3e215968eb12b6254a2052518e7a4942a70c5ab29c165be2da871d0f3d65b60df8074a8ff51fcab9596b90c665a642a93bab2cf06e484a52e7a3ea4b9acb2c1b923cd5cee95887948ae71fa43f6885111961e543c885732e75658e13f8f4cb2c306cc1d843a783660e9acafc7690eda4ebc19c595d8072021400880d8b2b715940db85e2b2b306dc94457438b5202d4ba1595782f221da949d2930b9d65562da8594ab8f05dcae35953a4462252ca8d0a32811653e3f1912b22e622143d78523254565360bb836f03121f8c8519173281214cc98a594b88564e3aa4ac55b0e125252ca4c0e52ec1651e3bd922f328b0de4ca1c8d123fe641aca0d4bb0cfd64fe18c9866af271de4279870910f22324bc953f382ee02d424d93f2b1ff02d49f291171ac54fc61b593f0a2f345e4c7f593da10a4ebac9dc693086d64e69139904b26f159c3b859358c461da2c99c5ed0c6a1cac3b455d18b36125cae843cb879661ac87c43cb8b22160c26b83cb01a211829a4c379269110962b38424b0bf11fc36656e18c525b82ba0c1d503a20c327c4c61130bd3d4e7c4828d1ea55c960fc95e92e4958562d983c708bd541ec7886e8a85740347bf828f1e994c8e2d18709241149266c5826b150d487e27c82c2a40b0dccb0a817b2a0d22de45b9248904b1de4385832905721ccc412856f243e50ac45f8525264520963998349240a5d0441254a382f663b24dad4a31369029e05380fe97cf2fa45f8871117cd2fa6385870f17d164c685c80c4b25f315c632871118a926d64da8711139160262a69085301164b68428479086d64ae1b781770eee458cc94c5332241649ec3a95790f79649631b94bb080e0f742b08682a20b19fc33e87412209648e07b91fab2431c243f292af2435647e8078751200d64762e383870e9215342c587beb2371aec9eb409987c61284073809886cf0c6c1b357e382ee4a9492b95bb8a4a5f8c3f152578b4a495a3fdc0292b761fec81f42ff85fe5b5aad2c61904c256929c7c6b701d24e3c3d6591990aa45cc973852f0f59645e19987410621206e192881aaf1b16bcbc656ab8b565aaac8ac4af0ba50bb618e82ecb227457cc88d14520a9643e26686eeaac72174ab1590d8ef658d60bd837b2c69642e0db913cb2130d3c1d449478ef60dd415c89472385641e0bc9682b20b1de4b4159038ef2) (q (ReplayFast.packedGroup 6 0x128c4918913093a124c4d0947b1335398615c8e60b3af1cf4cf999d6b3ff137ca3d452d8b621594932452b86c614b42958874b3fb15948e959fb89c651eaa18d4311de567e63bd86b10f6167de1da89bf2afa26c2cfac38b25ad67ce96b81a1227967c61da800f00420544b0b59ef8e82675acf6c5610e8259c2a40c5612ce9056e26c815a91635204384929b116167ae2d899e4b3d30da48f259e7a9f667963c09262a8ff1cc4a3f521182f2167c90859e38b6a67860a8851cb3bf06dc2ef563b9c7658ec16482cd1e39675e2e185652ce162b611698acb24f1cac89357f5afea3a9ac57c145223161160d99685870a0ebab3ac7410b9205bcb3856738aa64a92b1bc0e51ae14e760bb939d2811550e2c585870a990346068807d026954be2c1963698a31ad4628552184425eeaa3cc5b5233d4d162b287689f830f8c1de8fc0a62b18a4c2252fb84c659ca945c2292d4549e62ce98af286d493e8ef814d249d342e0858d0aa4d762ac90ed6a30ed145d604d952f2a290ffe1f183bd08560ffc9358470a137167c438c77b269645d4ab9486f9042640a427d09b076a55f2421d7850a464c5229ac6750dd5019e2de849507c613cc2d083bd10e221bc29a884f1086216c033509b8ac24d12825c6532515305e1189479047130560ff90a0982703dc3664a8981ee227a3abc31b236d15c67a4985d1f4111de33a86f2882b166cb4242e5952e0b9420a84770b6215c43c094fb06a21e922b8d2912cae06d42b88a0f0b620efc2f084930eae308460b8c130ef654823abca99151a59d45454477882a0b9454b8a3b08ee1d5c18f8a948eaf1d5ca7d928115311d5e23b875694231934945475794222754543817923c220bc89588c10ead284654382a314211d5e8f0882d22e6470c418888115322a2c8378a890ab61d5c38197e088ef44f40db8a3b08ee2a3c0aa814d14270d4474144778e3a49e220ac47715090b9623b8a9705ca295420a8a8514260e641f0871d27aa0e943d04a13828e2a5220ac477150a2954543836714750b9623b8a9705ca295420a8571a27a2a5220ac5c10c9644f450785b10ab601d471085e1077e2a140b2873315262a34545864d0ae23bcc20a8a9890bf4774457917325f50b9654b8477251214f42d885e1141e0fcc89e82e510be2a6452a8a851476412c3fc88d924ea2a4a42fd67925d23bcc90b885f1bbe03944ea42e5a51214f42d89493291203746c382e52136284c97481012af2675a509ca13182a2d0284dd30714a93b0e1c88bcb1dcd11de54b85b11d862a643c08749324e4224b3d99df08ee1784325921733ad11de54b8ec315321e0484492d50376550c54b8ec315324b54cef8781211259ec357921d06b628ec0bb85b1112e426c9468a8d151203b423b59df95264b541528a86acf31e04b3c59cba5ee06eaaa1ca971d862a643c0908914a94d4e1f1849f0d62550c9a957ed8ef65ee2b32c73106521c12a6dc553142d3b0e54b99cb2cca536c398922f11a2196c4ea8a3b152e5fb49258a87151e15748f3974f32b23b0c84388acafdb0a8c4ea5665a9b616c494892db14aa225c51d9769151d536ea6d97ed150d536e54999df0b6206e471094db077e2a3452a8a8b01da5992cefc7311476275454986b333be2a1ca6d8a55070605dc3d990653291536e54986b30f5616c40db838529b61784c2f83792039677e15989d4b3972a5cce58a95227a677c1cc983907c1677e4ea82a3150d672e54b85b1020e2a54cb38a8733965fb2ceec3791d19676e2b299d98e8219d419a8770b3af3b3413d8ddea9b706dc1c294dab3ab11ec36659d386be3fd2ce8c59108bd66ee00481eab3470e1c3a4833333461efac1fc1b723cd5cd6cdd9872acbf6074441516ba0ce45aaa73d2a30a4a45329ffc565307d4df60bb9120a6af1ac4c8c88bea3df1ac42399352a3d7539c82a4473acbe5cd446841978d6211cc0738196941f2a242b18a0f25124ae45458a970d3a53cc51d8a8b01ba47ac4ea4a0f941e4e7c59e4a0fa73e4ae460994f301ba47bc5075325a6fa10ac35893ff11aa042c9ab48ab899a178a0b1c8ab245d019e1ff806702c5141628293252e85673e0da9858b39b1ddc994c73706fe4ca2ce5c9d5152e1394b2859c987320f82212c56523ee137c33991770b5a1dac2a38424b38f0e2cb5859c58e125c5ace1d55529a12ecec358009317510563c091390b624a24a2d853d25d21b9c20a40998d6a026242fcbb7177219345d8456b83a2073c11944778ad60f8c23b456b90be1fe40ca8a5488ef11dc9dd856b0852670c3f190a3032a2ecc1a89368b387062405791931515511e0d18100884b10742128627288d61e6869987880e3154c1de849507c601c2ce0c00d01725b52cdfc021001e0544b6a59bd82ee10ec88b8192a40313ec90059bba0f22302411c7370ef649dc41187b4b373089caee506d8b6e41b2695c1651a55667e2d1999eb36f1cfc32e87709a6b34ec1018d34b36b205c82c53d58b6a55f438e85190ed6444c1da862301721cfc9ea59b38bf21d2ccd8c2c3062166be0d983aea6f700ec9bd59ad813640f2cd5c82120c524a6387831f1251413e2cf8177209d66a6b8d84990a62502a7c4c02b1f11504e1c396b10d7a504acd3c017004205ccb3859a58ac21dc2cd1c73d0ace613c3b859a1842a3d12ccfc5530a0d) (ReplayFast.packedGroup 6 0x60144b8c3b51a66245c81b8e970a024092295c7790b7a10ac8f5447192661ac4699903482b724340c8891308e223d44af929902f2170c2de8971252216c40ad92630eea244421585a9126614ac47c52998b8625c494899ea92e31394977897125314f6e0da83bea53318142f98723076a2444495892f122e44b43848355201d25c697781790b7a10ac2d4892b125e5e4c48b4471921a06444898471128226544cc81791126220c851897112ba267e1b095c892e326544cc859f265e267c449888f106a63dc4b88749257a05bc1c5899b12731de41af981688e3247c49c89130aae5aa4441885508e124e64898191121a247c49c895e91db0ed447688ef226e4a7c381953913c1257e15188da927312742ab89392532269c4d489450b3e619c997832315ba25cc3c08749257a257a94cc601003a09341da962909ba44b41aa8f7b152d24e6300801d049a0ed43c69287110a44ac94c894509ba44b449c83551ef708f47bd5299876a358c05797b7122144b626e979488e3125421583e327760a242384f6b8106107a764c7310ef61564b4a4e15836a5f0a6fac4e5036a42926f9d61729a6590a6f3c38b31ad376e3c9914f253126869fd97428f870ed41db856309be56c20fec3b5077216bc26c845e832306444868ddb03fa0a7c47e41fd83fa376c083800f002e44b404289131d9212946fa89a10c0200742fd824d1bce03a40ff87c29bcf0cdc39e860500420e1ccd847c3803a005c07f86010bf658bc27786cb1be6379c1478e1483fb376c8968df51d921cf429f87c303fa1dc448984a50c0217ec7b586750d953dae4878107001e005c04285fb0be619fc47e86e71ed507f600b8df50e7a171c30284f7004217ec199833703fa0b040b9838911fa4f6c482512d9bea1cf42e385672ce244b43e1c021002e50fc3e1838902e544b66fa873d0b8e159cb388ddb020e44b4aa953b58ace0cdca0c512d8ace0ed400783b722ee19cc19b99970845257ea12895ea1031e042e385b724c53dae0348d5c9e8715448404ec99342247a683c0e70ef6341a6fac9131342376c4998ec91be9341e2538d069d93247c25288f5250249e493f8905122e520447c4df59342247c49789131bb612941da957d122e166447a8179029a44b26edcddb1bea24ca71dc00f0042054471d4e3d871266ba6facdf500421814161800f02a238ec71e8905122e23d415c814d1cd138f639e86050be60ccc1c392d5324e0c4271dc73d0b8e0ed42b085170b021efca7c8387334d383e1f1849d28a93826b1d8e3b05960b3c71e4df5832224326edc1911bb624326f5c8832d51376e3d589a1122618042fd83790d6e1b4446d891f1bb617246f580e31bea05bcb3a99ed0ace245c487849d312937d635b8605004217ec00b82c1120a07fc6fa827705723d0a6fac601003a09346fa4deb8c0200741268605004217ec00b91fb058224140ff8deb04f637d615c8f6a9bd737d413b8dea9bb717ec30086d1003a244c00b88f9020a03b47078e090742180400e824d1d92376a8a6d3b528113b3e1698ece939b084c10b8f1e9343244c4d08191121a453421599f10aca16f448b88f511f205e4a7d99592cea273449989050eba0dd439b98fca29b06444d0890d122223e40db939a9343064448989a1229a243489e85b1076a55f40c785c30372498c3ba878127f310ac0bd85bd122e236c499875d0fe24ef28a6c90d33e2453448b88db125e23d48e5c5a327e54536cf8818f0372659cc2c94f30b02453449789171246243c49986b11f8145362b285c30e7a5afccd349a1831e06444d08911121a67f42d785650b8613dc010801d030258fc39e99a72aa650fa4d0c191227a59444d0914d09b6236a8a6c97f037223a24d0c91313422442683c7f911b21fd442d86b106f6612423a49a1a0de056c0739651092616c40c785c31246243c1f192630f0224cc3589453277906461da91cb11f205ec4d081911a0e24bc482957d33de245c0ae914d0fe244ac92b88f49a0f26848e58d0711f1448639e975c9a0f0b842b285c3334e1cf49838932832326842b285c3239623e40bd891303222414cd3873d237624ca0c8c565032224442d799fd12460acc46d84db0bb5064621585a70322248c82a869d117e341c9fc41918322236c1b0817b33de0574007801733fe676c272890f11fa022424a9121042e35724d0c9a1123d49ee39e97dca397268448991cb24f551ee3889156939b1dec3bc89cca4f7247c49199cf33fa67fccf888f511b62444487891702f223041de87e910a25d0a8e5c9a1122616f448f856533e223d448b817909e6169415988db036a471489e8911125e10ac3bc91ea9343472c48988f91342167493d94c928f6174a93dc17b06c2572a4d0d1cb11f20d8448983b5125e2684abe927b122e24cc2a8873d0f0250928e5c913076a472cb07892f2afa1e0447a891721121544c33831b1209583e2e4960f120a05bcb3a99ed0ace245c487849d24f1583e1ae960f11ea0c6c87a547b921e124c251947b1245583e47a8551122e155c487851f0ef2003c010817923ca24440a890f8a3cb125cc3888832da1472e1da960f0b3a24cc1b188f502f2457438199f3120a470c8f288d10a9e1544895891723960232cf9d6750a9e4724bc2560f925e244c1da957d1266245c3bd83631342583ca2049a19226))))) (q (q (q (ReplayFast.packedGroup 6 0x413e3d6903fa3ea65ca816d475275140aea5681ff00c2434a810c5ed0bf21cfc33299a50e55404e76e8217202657ac69850139dba082475d4f6b8b3e45327acc17b27ca0ddcc9c4f5382ee5ea27a2c16533793d0611596a29e37187c95381c69dff186481f4efb828242b2767d10f210935f612e825f1af934d610582091a69351e16682d11e6d34fe2d995689a77351c69d8219042e34fa69dcd471a76086c7a24d478412082c1068d469d933b2410182091e353b26764821133413b2677d82191dfd3ade2f799909c3756547224debaaee278c57a84b315a937a6b4c89e3095a2b1a6c8ca9f14864a0456e4d6f8c3256a26b2c9eb2502275a699c49b2d1d27264e496532af23ada681c2830502387a680cd011eb20a246f44d0185060a0470d4cc5998a0a0c1408d6e998b36441448d649393098c4e4950f1d7633141408de2998b33144e486cf2a1e074c00880090032007484682bd21160e7c67dc2cd1d9d33164e48e252a1e0a046e94c85873e51a25ebc16f2ddd272675d82831ded271e5ec8bd30e122f5a4e2c59f213126ce8ce926e936315448a549aba8d20af476949a983f23d024d3c7e324ad26861c1933891b7236c4df499b8b6226660dd85e0932f14f4974499181d2382a4b8c85911a64d4a4b7d6ff33c1259e6d78a6c8a370ed4007802102a25bfc28d495f8d6e0db43d948e9892e23a2491c6b726a9244e0dc9858922306e4a794197894e065a487c177032923f62d1947a91e316bc0da909491df192493048ed8aae4eec42a8dea91d31adc470c59b085645ecc8c87ad1106148c2e7446f8b3611ba238c0ed2ec106461da800f004205442d9961c82b706e41df4153832224ac47a891302b6054c2ac81790b3e11c425185cf1106428c8b984a511c223a449948e182a6167c489855908e2128c2e78885229e6064497475d8b8e25ba252c77b26d911c6252892282a7247c252892302a611c2363d6172c8613fe0a287030ba911c6cf8891682a712940c88913001e181401085f309e613f40a984ff08e21e3439188f502f214ac488906f2df225c2238c8f5125e05e4252815b0322244c30085fb11c21b1c3ae847120de2442238d6f908e11d76470800f09fa00840a984ff085612643ae893291c316c42e199e689ff0ed42d085a5128a41bcb7c8f151d2e13fc81248db8e1226c23aec5bd0ef647ba252c8db123e056c48988f5094a2384b1481790ab22444b548883214623a4499877b0eb923a6c6992d511f247b4482475dad52221421581790b7a63943ae8cc5190a245c0d985b511f2498c93f878112652386497859f02f215641da929f226e5e6448b8703110a44ac470818712220514a9c48e1a29e44ac2cf81790ef2358cc72879508923402252c8f50b3e05e42ac88db02b6064448983b5094a23844778779253e5e644f088852256453c6b192b50f2a0514476896711d213a44c8844919f66392470c59f0ab2238447887312ae6220c8b9934891c3634c96a88e1210223944748497209d129647a859f0ab2056c48984a50b9e220c851890f12be24cc48b929f125e634c96a88fd11f1257e25289330b8e257c49785b512df634ccf2495f8b3e15642e7888522560ed41dc989f1ac6244405785b308cd243e47a859f1226129476448db82b6064448986050be6236c0dc94f3077e139432591e70e460ed4488890f125e245c24a8709077a408246dc95f02b6244c2de87c303fa23d447c8911121e236c0bc85a929f606dc215893323ce1dec48b84f3077a26824afc15b0b86244c0c7896f03721f0c0fe99bf12be498c2cb88f512224fcc46d495f8eea257c3c088f5125e244448b91cb11b525be4cb800f273e063c489801d002e25bc07e80852936236a4b7c997031e007400b84e512dd265e007802102b6479c0a9939f2912063c0c88605003a17ec2f98c0901b213943258723132e09a437982c30d020144704499782b6003c00e80172dd60224082813292bf4fe448848fda75224120adc15b121a26541da895f29ba0a7447e47c3876a003c1db80170ac61f0c26f8f6a932b24344c9c2a51245263e46d82b31245253e007855f076a253a4b6c2a313c1259e0bc83b50abe43e428d87030fca23bc46089a892bb0ed4007894f804216d40a885168bab16ac95a87ed1196463a0adc191125624340ad8d3312da253c48f89131246156425185d512462214895895d028a4c6c47a495d910e243c19497ee929f056c4918d3302b6253c48689991226265c35a819112ce139cb7c895d0c9a554c8154889aabe22249dd495d92ce139c4ca8993131e5104441885512264c64300801d0bf6005c12686cb06be5c7c7a9901312ba0e2c0ff499792ce139c48983b50c0217ec363903120461ac44d5494f921a056c4a782a51365253e486815b129e0a944cb494f921a056c4cd82a5129d266e4b68d33123e05e42db8913093a587c05798309333064415289c492db244c0c8890d02b634cc4b682a5132e27144dd89c713661274a208709253622124b6c9230322244c1da83b9133626f44cc89c909464a1c2ce8885229e4154bbe89a712da16ccc18845f01a613ba4cdc3b511ea266c2d9892f123e16ac4499137110a1c0c89592130a39266e0bc81912df2244c27389671a0640b45e3864d1336263c3bc91e49a6706440ad89232df2003c01099f102a6) (q (ReplayFast.packedGroup 6 0x547c0a880130272501ab8cc5ed0b161604a99919f002604e41e69406a8d716043c095510a361edc3c38725236254cc31f81392a8550ae07b854aa5e3597c7b0c59f11393c8621588c119de51aa1cdc1bf1dc509ae3c0839906a60d7c7fa8f210f020e641a98f6107364bc439e858b0b8e1ee413581bb038a068c2b28d7f201a382c1498f4c9aff1914815426b8f721e041cc835304d60d7c7b0839b1afe4bc419c97d306321cf43ba8fab073a20bc8a7838d036a5c643c9870305a250ac741856102a95c662ce85ab2e322d2aa15c769045652ba790c3991ec24bc479081a107194bc6be98d7f0f020e641a9835f1ec20e6c44782f91fe9223e19a873d0f020d4c3c387890b26162c2c085c7111e0e2c17b81bf03761594cf785db25ee550c0958129099e136c97897812fae0544a1587692a1620dabebc00700120fc412694bb04e2666abc0d781000e00241f8824d297609c43b48a1b31395e060a8942b0ed2542cbc052f1802600640a183f1049a0554ae494bb04e2362c978488f8b16171c18b8c03111d5f4e6bf878107320d4c1af8787057e0bbc7fa4921afa623ec33a8920afa71e1c3c49135275e29f2be1c73d0aca4e64bd9c6210ee13d2e1648e8287370d7c3c0839906a63d2c3c0839906a60e6aa45d2b52916640a7a5cfc91e960cf2bd7c55d22055e0e31f83f09807164c0b78c0303615e06933896698071d24601577d82f2495c551561d8042003c1da81512c395d1605c98c4ad635ac400981fead63054400381feaceb06347a655158b561dd42c0912b229e061c94b8792aa1743243149886a8571d94a5d8e3f039e59d27f6d6db062d09ae6bf839904d63c841c6835b06321e047f64f2187321e041a999d29aff1e041cc83531f920e6e3c4839b1466403413e82891e423dfa519c7b91fe9223eba281be84d750ac3c0839906a61e1c3c485931ec235fc3a4816f071606c451985cb3132071408d826b111e62c400582c318070c5ca7696b0911f1e041358749111e300c10e831684d709ac6c58a9698070cd43c082f132c6491c581488f84e22a5c601839b1b3520a6414888e94670d7c6bf838b0b2605bc0d88749241e3d84a15878107320d4c3c387890b0228cc83596db004239e40a68af915e206d42ae90970a2e469cc5f83eb2a1528ce3c0839906a63d846bf87890716164c0b781b131321d242c585c706220c5c02e8af9036a5d1410e8a33052e5e7c54b951504d55d1617f8565068135fe3c08f611afe1ee4ba28787057e0e641a9971985725c647d357458f022aaa6bfc787057e1e041cc83531afe2aaab8fc5610e7a164c2c085c70c7e66527b0c7812ee137ee6fd98991ec15c661ae82b91f46068c1448dfaae2720844165445a88a209aa15c781149d3fb61a98f4b8f123fd47e482f70f723d34806942b05263c8612680a51c1535367a58203041a082c7908fed1a9a00f4b07521f89f6487a9b3c4c1085a4d9c96554258db250929efc77b06c60e748b193df106550160aa9404adff1de40bc97af06955be61b18b32ade3044406344bd8c4612f299fc413267d33f66528d050a0233f2b77c44915155ba630b96af8db21a2422486a6ad3300241265695843a663ab47c24f2af159d63128608ace3098cabc563f8c8207ecb1ec0110d9d58ee1198ec914d958e630686a6ac53087caf050ff874243fab11c4f909ea150c29b96218c524a2c3b88728a8f71124a3d4657907e228c44d85e50cad583e11598aa81d713d427d80ea840f184c10386310cad57de093826eabab1b9c2764c1b89f213d431087650e5101b6388870b18350136026810d00d9572e02098a49ee713d427d98ca89ef00e427b84fb01365f4a784c5372d5d36ae12782550f5235d26cdd7d71b56094c7b94d8d9b1a096c12f82531e1136366c48d8d04a2366a6c4c25504ba3622ae4d0bf2dc2467aad8c5ed0bde1b2207dc017003a03ea8fec55323f956a6c219050ab4356846dd9023088e409a241c5c50a82120c2ca55a1ab4240bc2228dc2ab43110c2248dbcab2b0e34b3d8392aaef266c0e047fb8026006407d46338c661fea876c74521d955a6180985caac30f5c9f49934aaa750349d954c18b3a1564a609354aa731c24bb1498f931e261415388e687870fe41e1549b8136047423f9976945f045c517548183665582a3dc02b2b41515604d98b6a663167c99853e18ab24f8278dc0371e35514e01295d4a86f098cb004d338b4e34caa12c5ab305d034626b80d080e31684038482386ea208a2a5c3890a95507601b9978a8331574c7353fba536614236bc6170dad4fe618f98eea3cb096cc404f438b363d0a840c4fb23c9187e30f9080a5f7618497d53458e7a4d129f9c2ef057d4eee08c96f0a74b10ccc8d536d807a61f29a9c2252bed1d7e37b875e98db167c63653398b62524a8a5c3b922954c9e3c69770a63758e40a952edac7a054a945c03d251502ae0559744a39b16cc8e652a7ac42054a94ed29d02a54a6eb118152a487054c921529989c65c62937c3b53021498625a92eca427129c9d2490b8aaa242a905c5bd2e2547d6a0e943ea3df16ccbd9475b8ab61d6a8f5d7832f010f66b7483d8a3cb151490551cb8b424c9a8bdc0d304e945362aa97f8a297608c0a951378b4650da84cc3292fed42362d887a49ddf16b4777508b808e0542840c0370789) (ReplayFast.packedGroup 6 0x242454d8ab724922ad477181bf18060cd4be952498aa24a92740c1f5062932860aa872b1d01223e62385810aca176c8ca873d0f020d4c36d80fd02f209ac3c387890eea162c2e3890d12122a6c6509249111e1824835813f212e52ec92e971f05de638a650c5ab02aa2ad4279814d2ce6495c6508aaf0fc641bc2638877156210ac559488f988e15942c085db212a1e041a980fd04d6223c44b81bb1572136c9558ab0911f09ac8ca8a9b121224346238581212a05bc44797d2a32b1e1c17082bf0f020d4c8ca57d38f0e1e242c085610e7a4924304858b0b8e5fdc92e81a131c55e660a68ab4a6a300249a856d9ad125b62623c0fd04d61dd46238ab724622aea9f7c2b91855311ebe9878106a61b6c07e817904d61604bcc85db188e131c9f74c47afa61b6c07e81790b5609ac2c097d720de4bdc62388c90fd606245588f21816a2762623c6db01fa16ac1358c472fde59dc6268f21144d5fbe1358a291e42313abebc78104d603f4be9835327df2aec5578ab90e1619349f7900e988f488462357d38db603f40bc826b0b025e7cbcc85db23a65f4c27289d8afa709ac5588f2115655e662a7855d254a2ad2790c5bd0f020d4c36d80fd02f216ac3ba8f20a82715849245407876e054c95380fb0d821242924c7b70e3e1da24d4c28b1d751b6e3c39413057e03f4a039249149228f415c93f9149a26a45258fab0db61ee48ac46db91e623d43c3878931c63ef41cf8fa1063a1b6c51c93af1f6d26a69249407149203f4a098a3d27f229344d498e3071251ae8ad8a369353504c51e9249280e292407e93f9149a0ae43c382bf28d61ee435e83af066e26a451c5413a8d649242c98387115223d44798a372f32292ca09943f0bda1b041bb8a4501da0ebc1988a391c22432c6ac5799a80e292447988f5249203f4a758a4d334650bc5208a4724f312d493c578f866228e2b2fd65f2f3155ce7f781faa8d7501c92480fd0f0e171c47a88f3149253ac526873d2ae628dc1c481b331c6273cbc782bf147a0ae4be98a4b097651ac93c83192fee291abe9c0fd280e2924a758a4d2f1e28f415c8787057e49241c498e311e623d43c0913523121af41b889ab1f460c6418e83571472077cb43578fa492501c52488f311ea03f4cd1942f1482291c25b9278aae7492407e9407149253ac52688f311ea456c51e99a3285e290452385570e224642a03d24901fa53ec51b9407149a5e048ad8a3ca80f49242c080fd29f628dc3898a3d070e1d24385874f0f0e1e042e3978f0372273cab9872727d61c94313855d2f5e607445f92210b4e290c50e9406af1f03f4385874f0f025e3a924c26b147d300e3c0835304d61e242c981bf038a0e2c0b78c03036241ac08d9899001662c49245781870e0cccba087870f0251b43cc97c333e21caa4d5d7811355456615c9158a33f1cf42c585810b8e38ec2b09113234e467c3b49533066e0124c2787b702725ecec92867eaed751ac76a569b8e1655ce1bb901eaa135a6c80754ff9faa0e947fa54cd870e1d24a84943ea88b50fc3609225870e1d242c98ebf02de54240d898bf20d541e61c49469236654ca07ec78101fa293a7d3c3332f6644ba6fdc147163d24be7d3827d051237ea3dbc6230c42467a07ec0fd04d61e0455e87b714d253ec57c859f125e2aac83c88850f0253ec57c838931c655cc58150798eea47fc519c37123bd24be3c0826b157a03f4a1f47b78f021dd4a1f8aab07a30dcca2291de81fb1e043ba97d32fae2be40bc859f20f22c0ca668a6929fe2aac07e85590f6e1ee41bb92a31dce28cc44183a521465dac18840fd8f022c0c0bc855914d24894578859f0f0e163c3ba8581056e41acb6d91030a76157c56680fd07a22b9c245849306ee173c414834887a315642cf8775093a173c441882106ee418a07ec01900261e04534892d125e1e1c2c7858101c65fbc56d97f907a2119c22f847f023a03f2bfcc0190026503408257ef8952173c4419613a146509aa66c7812fa62be483c8b030ab2167c0bc892d125e5f5c3dc86af0f0e164c2c78581299a0afc83596db1d7e417c4f480e3244a2bc4881855f159a3d84441888510aa44accb9818911822b9c0578adb23ea11fc1e88460a99b5f5c3db87b90f02164ca848aab29be5332a84c16f062e06c4188833129d953363c09079160605e4beb87b90b261dd418f873328d606ac0ae9612a8d754247d050798f025f4c57c97d70f721e1c83c82bf15565fbc1b88aab29be51ac5348fa3074a26aaa35c37328d65332bf7c781125a24bc3db85c72fde5fde2c985810ac2444c3b8863522655fbe3c097d72fa62be483c94df15561e1c15f87b902aa2bc4a77c14d29dd41e63c08179125a24bc3db87b90f0e1e242c98333285e668cb5c8af1159a19040a686092fde29a475f89e924ae41e47b057ef8aa2167c21d913b22561c0c442876b0b9e19a425a8afeafaf09ac3c08abcafa709ac3c08abd0f721e1c3c0858129f629a4497892d2fa642543cc83a506660afc55594df06e63e8abe9c5810f0253ec53481790f0e2c0cbeb97d313d24f943f8912b24ae23040c18af115b602bc2ae92ef09824422bebc145029a5ebc57857d3b2ca4bdc578875924495e067cb946b874a3e8a884c7b70f0e1e042c785810b8e440ca3597192212119aa03c55d0b1e162c2c0906f08ce))) (q (ReplayFast.packedGroup 6 0x522c4d583571e1a0b4c0ef8f108fd31e1c44781e1288a0afca7d838901fa1dd49188aa505720dc418f89aa87d31e1c3c491892a310ba63c3888f03c2511415f828f0f0216042fa81cf01721c9471f8e0911c60e9483c428f911e07841c4944505d2160439e888f03c20e24c7187870d82054c8c49413226a1af4a2294fb0db603f43ba828f066e4e5c3149686851f05e414792490fd10a3e5518bfb14f109aea8a87f083c30fa46ee85610b021cf444794130b1e501c13581e10db603f40bc87870f121e043ba8921276e1da418c8337188e664c5d5915b120629bc8c498e3051e0e8c75a4bab94ae2eac5294ddd84d61e1c0f082bf0db603f40aa8ddd14c2295c0a68e609bbb05e48ad8aa32efa4a941bb8dd98fc6214629299508fd32a945fd8a7a87d3078436d80fd0fd205541f447e98f0e078444786db01fa1e042c08dd925b65e7cbd792ef09b237740a292b50fd22144742915b13ae2a845428d33153d3a164e88a5f14ba34cc52a4dd983c203f43ba8e4084d7078407e87810eea0d5c1358dd91bba39067208a6314ce4fe452b4e41a2b62aa49188aa49bbb16043c0896f111e1e1c96d91f70aba5ebc97784d91bba4d44b6c972f2e1125be010800f076a25ba6eec5810f021e1c88195510b16171c3929189236254cc09c94bb0dd53766135888f03c21b6c2c0873d282658742b081790f0e24849db839f31c64624174cf03120509ae447878106ae1e1c0f082bf0db603f40bc826b0b1e05541f4940705d2298452b8921029a0ae41b88e630f721baa174c17912420ddc12787870da616ac3c0877505d21cac30586270c521bac3dc915b1546053488c8e871d0a390410a8d57806e1ff2490c6d30f0e1dd489a892112062fee18e8bab8572480a174c76b073e0ba41e88aa287d31e1c15f87810e4e0f641f48aa915de0ae40a687111ccd0fa60bc87132b022a8a1ecca6714c224a452b41e1911e1b6c07e87870f0216043a4838703c207542fa81cf0172483cba0853f0666554439283d59c7e54f4c1141e18e92223c1c3878707d205c4a1f86bd0b1e501c2c087810a7e46247d38bab22061c9c1ea81fb2d7205ac161826b0f120f640f08357074a098cac5462d9d16396c1a18e6683c30eb431681e1236a51545d6ce0b0cbf0a047a6462d848e078c1f08fa50086097c12a8d9e87b31d2444783870f0e0fa4a1f858f280e16043c0853f23123e9c5d5910304d61e241ec83ad1fb209b4c1283e087b3223ca1f87870b1e501c8c4874907d214fc7d387890b021e0413580fd0db60e1c0b5817105862eac881872707aa1af40fd96b907b2197c37385db02f20d5c1d28bad2cde022c3164bad911e1d241c3878707d205c4a1f86bd0b1e501c2c087810a7e46247d38bab22061c9c1ea81fb2d720e941ab878904d603f436d816b05860f6432f86e70bb605e4b84826f00126264044812d0c5b52dc69892a52dd90f6639383d9106e38fc1ab83a50c5a09bcc4c8bad0e161c445fd4bad9d720a046ee462d9c7e099cac543d987b2002401c824d2e120d5cb0d83ac87b3020cbbb808887ab223ca1f878723120e1c3c0805128863fbc1d7835703be1bcc316823907b20f54095841301092eae447943f0f0e163ca0391890e920fa429f8fa702d61b043c085810b8e0554b8c81510f6e5a2401d96cd111e50fc35786c107d21e1c2c7940723121d2429f8fa70b0205543db816b02a200ec2e397190c4e4b840209109070e05c435e81fb01fa1b6c3c49351049a1e04b4486c71aae1dd4b828837175a48c45d54d5786ee3fca1f4c88f287e1af41c387490f0e0fa4b6d8311062e0cc40fd8c39800e4de21f4c58f280e5fbcbeb83770b8e16042c587810f0e1d244478387287e1b042c794072fde4624beb83e91aae3fb43578c392d1218847f993dd09ba04040de957306623b946ec8ea9042a5f9a7f9c0fd0db61dd47f9923115c22b1c56a80ed092a4c649ba890e98731604305888f287e1b0435e86af070e03f428e926f0c56188c61c870b1fe72bdc5658ae511da2b6261cc6d30db609ac3c08e8b1fe6405c796814906ae093c61c8215020e1ff26abc88f287e1af4360858f280e5fbcbeb83e92ff2153c1c386db02f203f43c085810e4e15a496d95730662022c95296ed15de0ddc3858d5687d3223ca1f86bd070e1d2436d80fd0f0e1e042c085c723ee0fa40aa8727304760443889817829a3a7ac08caef29d62baa1f4c3e90abe440cb6d8311062e0cc40fd5573911e0e1c3a4878733621d2444783870f0e5ae4a1f91890d7a1e04009800b03f655cca2193a103be0d5abfcc3870e92162c2e3991d30f20fc418b801320d55fbe447943f0f0e462435e83870e921e243c085812826523cc8b8333226a41acb5c876b0026002c98a81fb30664e8423b812b075d5f5e44786db01fa05e4533943f0d820e1c3a487870f021dd42c585810b8e48c4ac08a6314c247dc7f6c55d2f5e61e47f64bad86ae2ee4a218295175937c611e8df0a4070dc40f69202afa7034c232511982f244649f24a33904228cab8fc1792b010c3e18787e4aac712ec782550b9e3e0b2478b5195895e558c82a4f2784fa3bda782c5ab0ba654544424efd8e0637862ab9190851f3c9c77e8293051e3784c4c8f04988f5b84a854c03857e3eaa447d195188e1e041a986db01fa05e4135888f121a) (q (ReplayFast.packedGroup 6 0x3f4c4b282d1059e3dc473595631e312dbe59f81b30532280228ad51506f20e841d2954d06860d3c59f85151f660b1c1648f2d1d16411480d8255048e3e0a28ac3a1074a55341a1834f167e0c3416582d505ae398c78894b925e61ea482297bb17223eb431285151f62087c7d78b6f04aa091c1fc8d4286870d3c51d83a1074a0d3c1a18f371f420e94a8482d1059e39dcab18f1e9e6f0d3c1d083a5061a3cdcac18fbf05aa0b5c73495211e2d3cde1a782c705960b2474f8f372ac741141234343aac655cc12a8fbb05960d0c80d5575844244faab9cf6f05963e52ab1c9651eed5536893991692cb09544b283431f9d4e9e89793a70ed922d615f82bd0bfe22d2a8ccefb0b29545683c8a50a9df0ddc5904fa9808a3ea2a5cc4fd02a90d363bd837b1d1a5ee416494fe85530e941d0834f069a0e6427e83e1055253fc1bd94b885531dec15482c92c6a52e651b81b319530a644e742a989fa0554746837b29de28dc52481b31176273c381870f055a0aa45268a4b272e28e21a6c34f073213f41f081550ef616fc1d283a109e605342d2817921d2329c7468e7719520234ac0837b0fc61f9ca77882110ee219c1a6842929723a7c3ce879b15ee298c552859502de3becc8b54ef89fa05540db8a37029a67721a6c2cb069a095474d51cb8856472a6b6c117021a35b2a66d59304ba096c6e154bda5de16b42ae84f50b86475c04284d310d2104cb0b94b7a6a261ac0a754a98c4a19f2a45c73d326d265e4cb9288a88b1d240b78315270653b40d7543f82ca5c6a86cc5f921b150ce46487eb030550be2ac93d8a7cf188421152f98ef665f24d5c9ab25f14f760bc93e6a79b0f445404bd7a8d205bc0d78bd73366432a9acc0fd2d7d4c4e39e92e581fa1efa967ca75077a29e2965c0e926413b963858ee487a30f445294507829a141a937c59d20aa12bc9e6523186ba477cb89990087a329bc1e88a38a44b1c0c81643d18ef20f42890c0fd224147d6259869d0c59467e2af807d09c655d289ac1b5227944268c58ff2a1af159450e483d8c2e3aa441e86aaa1870b1c1658f36a0f30e84171505786be0dc41bb8bbca02f150ca194ff38ace1cf49634fef8df64fca7f6c5ab26253e96b2192e521f93c3626693089e0b0534781d2571d7f41eca544eb980a611fc0908e609d6b1b54af24ea98c2e00c41e04e878daa4d62730c0a501fd390653f8a7b2ca22a02650ca4b0d6a29124b7c5b708c921162d8965c902b15842a647e98b664b2a02dc54d00b6435a3c3c5b708c11b6e11094ec8c5b15d42bb973b089d0f66aae8d5487ab05e4bce426bacaa52f42a88af683c354cc0aa414b8b1e1604aa640fd911e1b6c07e87870f0216040f081d5039e02e40a58749070e483cba0853f0666440c39383d48297078405c81d3039e17d40ea888f0db603f43c3878104d6052c27e8711029a1cac650862d073e38220a5c1790b56240c48d891506e2052cc76426b82f216ac3ba85811362240c48a837127f263b4cc0892683c3223c36d80fd0f0e1dd413583d90fd2078415f89b114c22a8c1c4915883c30f6413581e1111e1b6c07e817924921dd43f4859314c22bb475f95008fd305e41e8924915461d241c383d102f2492455194eb15de0ccc1bb884487b309ac0aa888f0db603f41ec87e9102a456c55148158b5616040a6911922b62a944eb996732422aa23f4c3870f021fa4bc08727102a0534b4d8aee902b415c57783770e163a2a3f4caeb06ee053474643d984d6078444786db01fa164c1ec87e914c63ae457a47e9a9f65e04530964914cd0f661358155111e1b6c3c382bf07b2298c5528aeb07120ae4a7743d98f0e0afca7d8a6107b2295c0a687e91cc109ae0f0888f1d5239041358a6514c6659415389d084d739040f0888f0db603f40bc85ab0f0e1e043ba858104d61d241c38eb512de3a1c40a8af706ee1c2c91088bf118a4f9c851882111020adc9f2968306965d944f18a91047629ec19890c32d720c440fa816b236259bc0ef826e902b223c36d80fd02f216ac3c387810b026594bd78145030e1fb4465922110293a1e3c387810b022bd4cb297af13ca051488c426b9c82223c36d80fd22b605e455299650aba275c13593e49c833aa40f0888f0db603f40bc85ab0b1e1dd42e58e871c82467c2b087031e060f445538f05092612bc25a8a9f2c2a2a72781ca571dcb0ae41b893e69d0f3aa444786db01fa1dd42c08eb51d0e48c45334e87870e1d243ba83771d0e21167ea884502ba14941889191056e0b5ca45484582f25024cde87f10592211275ad61d285d1fa62c0909507420e943f44ea9911e53ec1c481e10f0e164c7548af51d6a3ae675f96b29d6b0afc8ac8aa49d5303f444781e11d520e242c9858f0b0253340b799c720d606c4912802129d647d423f942f15fa4b3caa68ad89d53223c1c481e10db603f40bc87870f02164c2c085c7057e456455389051d521cf4c7197f7233e158489983370eca311cab1864114de275c41b91d729013aa63ba923115513a1e18c8e85a9fe3b9a6eec3432afd2eae1bb837114ad26ae3c387492d7250fc32081fb002605c4cd8492182f216acbbc87e48fd315942e3873d0f325e04cd342e981165bb46aa428f8aba54ca0f0c28f111e07841c486db01fa1e1c3c09445057e0ba43f4892b15520fa415c83711f46) (ReplayFast.packedGroup 6 0x393a149c293005a3312149cdcb1c8e0a4c739402d805a36a40604d998d2a1b9cb7e86d09afb04bc608d50f0ddd145608282e102960e647628331208a1452380c58f2ad64a5228acec5039e1e845b794d1114a18a400781c907c216d428a87a50a7a14fcb9592948393072438082531b651c067be81c984be09546cc4105a5aa04140e4834f0e023954608807b2bea07ac37986eb0bda17bc26886d0982304cc09684d1284217b42f786252b851c060e4834f020a1c040838c111dd2377cabc82891ded304612d81c89763006400580de8393041438081c907620cc47b287a125165a8c067812c839307241d883310e023b1c72b41c987620cc4380824f1b3a3d94bfa410597621c040e4824f020a594c1cf97f4981f055405c8d7c9763072412d83b0966f0b5c7574105870a4b547b28b37020a13445d894212aca07aa5d8c6252ab10416b0681eb0c4a2cdc37586f3024208dc0f981f5020a3f6c3684b37a27e079437595590bda17bc36841c98e020e147b181c92c5a0d3c3d0833128aa4a2cb518007019e525c08241c99ec61c041c2864b25aa594c9798ecd1e4e3bb413b8ebb29da1b6c0e494dd1de634c41fc8bb118222cdc93f8c0e9ecb0e7c1988ec49ec71c040838ec72ca63ba61cc86d30f1a395c7588ecd04020ad4404889121be3bd2763d62d069e15eca9787a104da0ccc933950d21ce1e14756c4f532a9395e5368eb12f92084417b8edc8e030eb41d7834f0662367438086eb0dde44fc72b811d02423634744d77514d9395e1d78331075a0d3c38086eb227e4b548fd8e572c163b9a15dc6070e8a0aec01147019d120ebc19883ad069e3ab42688e57227e1bca15dc2bb0e013ab696a83af06623a2476383ad069e1b442f68eac9d8f0eb41a785ef1d5b079472b4e89875e0cc474494ed075a0d3c5368ebb2f92083489f8ef29d130eb41a783af0662367496a91fb1caa395c7568e8902621b9c7588ef32bf2361a756ca6d02661b9c41b82f12b153a2653681270de618d4af08e5bac16356272bc3ad069e36741284e55a19a078c01e812c9ca709747c84da39bba3c2a6ced5ff048a594c098812d0022002427180889b2f13442454d85829a492c83d93b89afb4a549154d43829a169483e924a84a3000412880011d8d09461288eac84b70aa41a78d43208a57fc6be8ead04b636126a1c23d05523b32602c1790e6225963bd823d06f23ba491747a985520eba28ec11903510aa628e907902960b8415487a9069e0c340aa8965214e0e84a8147a982960b84154834f12ca4bcc83c957d1be614542af851d15f605e42cf8a99160a2b3c0a38a6b036627ac05992711ec114760a582e125020aa228ac5b525e6670ca3c414b869e259497983a50742052c28a94d30f521474a3c96c7150914761a7814b339114561a7814b150a0d3c0a5896525e60e941d099c90b6a0d0c28b88a52d8d052e83c8da3155a0d3c4b292f3029622943d4834307420e947e9951520f22c145798555290e2bca1a1c5b50a390c360a68af2839300f410f81e28297052c13c851482970d3c1d28965208a0c345b794211aea07240948155235e052c920430d869e0e841d28965208a0c34aba8d97043e0d0ca698e891b3636741658c0486870d3c1d289651b2e080497983431b36395c1648f671ed236547b2947b1a8535d66ba8e551eea0b447af4d759aea396c1648f6c9b2f286cbdd8d9b1b3a35d616b82cb1ca50d0e1d283430166365c6ba82c91b293a268228d951b360b2c6ce4e579cb2097c6ba4d9d9b3a097c7c74d7984a609546bc4da386f214564b283a507420d3c8228f630a2a094c7d88e8929fe395c1648b6f1b453d8e1d088a50f52395e82294ff1ec63e0c16b8e569ec73d8c74447a98f5217c4b6d4f63a9fe0b5c12a901a8a2b53fc7b182cb059214547c15045848e09147edc5ef33753ec6a6982551f613a2612a8e889f633ec47e782cb20353f4e7ed9575061a22947e94fdb8e821dac3b888a50a7e645a7e9c741224e0c526eec25104aa3cd24b2c3a507423f4c4b28f7704f253fa4b2cfdb1bba3f4c1d0904505a6259413c8e5d215e3e524b2ce8d215e2592822cfd307423c2c13c8f2e9fb73f4c1d0870312ca3f6c16a95909fb70e941d0870312ca3f4c7dac2791eed37767e983a5074237747da82791edd37766ee8f2f1bba0b1ca7f4fd3874a0d3c1228247003217fc1619351181b6324a858e4490332eec60682b910313ece381912e9f5f006400580d69f5b1c0ca364f97831258cc3f14f378b6a0552796c09f22153c6609e8f11807605424b2d4ff12ca407a745d21f2a31398e2cf818899f329b41f0871d30f52d26c368b35966a0b5416b8e44966b39dc16c8f1e92cb0b5479742a9868654541d283a1069e62848cd90a7166a4e9c28c85650ace25941548b4892cb1cdc4b2831d1472291c5248a410ef60dd49cb85991fb6292a59ac343069e429c8cd98a12a2a0e941d08a3d12ca0c7c526496586ea3f4c73582d91e310d0ea8a837906860e841a78965166a33de15c8fb492cb33dc3cd879d07420d3c4b24cf7aa2a33e41ba83a119ed33e61a18a3c99ef407ca7f82cb1f690d0e1d083430f361e74a8a834f06f2259451d4b6f8c5250824b2d4e319f233dc85880e104891456a698e56868754541d283a1069e55341a18b3f0a2a2dbc58e837b1f2e)))) (q (q (ReplayFast.packedGroup 6 0x6312480c39907c20ec40288a6d1d620854779489183ca04140168399039e1e8431481eb001e0724375889103660f842da884f257e1e94a9883970c82352a448c10503924bcc762820107321b4c08383b100a213f47fe82b5101642dc6db888d201507ee1dc8d1683cb22440f294b1020a50840e441e583f622444e494b107320f842da890103ca1e924e4d5f50762272409a4891820a00b44488d8b1b3a29b44e68d9d186a041401683a31b51392e68c884e9b5357ec6a54d9d986a041444881fb044a08bc09a83a31a97352c7a782791e79352e13b827f1f0930d608288911b1600b41cc83b107c224042da820914da30d408f8d359c16348e13d8f7e9a033ddc701828d1e9108261048c372bd608441018f4884133c7c10b82091a7257ac7804891820a0e6444883b12c560494ab783e10b6a30d467cca6d19ef30dc78f82171a7130de10982111a9530d6a58866104620744a8e49cdaf9257acbba4489876e0ee42448152912307ec01687a10eca0cfc02885b50f461e9415f858f318a144c22f91ae83f704140fd8129024e0ec44e48891304a3a22448c1fb02520ec4268815309ba52c402886610b6a1e944489294939308acafe41fb8f4213440a984e3020a00b40e489c907621d940fd822b067d07ee3d083b1296207ec02889cd14da18ecbe441fb8f421d94a5885b50f4a0cfc68c81fa939304140e487a109a2054ca58802d073204ac1f085b50e3a1e940f28d19252a198431d833f14da33e432ecd351e9107960e781fb03c9092e04f90910f490416082824b1a0230d4082802d116a0aa472581552af21974b298c0d1e721bacc56812c8cbb041461a82a91b39092e0829579020a30d4154824b09c61e743cd90b11c961bac31089c90bee197461b8248939330d437581050552092c271879d0f3642c47258d23020a5adc61a81050552188412584e3139a0ebc0aa89c909a2054c01681d30e52462c1cb4c35820a0e6461a85b50f4233dc2718e4f0dd652c432e89cd07620f840948daf1d8a36a433a87288cbb17e432e87289c9f0414abc4cf7820a0e64377934f21ba04bc0988d9919ed36760288d9c9c9b29cc53b88ed14e930d661a87a49c97137485886ef21ba464a723c3370ed5373e6e784889bcb0cdc9cb4dcfa69e42c42454da98bfe5264a684d23986e0912680c5b5239e091a125c6ef269e092c0984cf79b5e0f8261bc00901524d4478497de986b0414c3a49c9855204140169653139257acaff812c939b01443b28680829716848fe4105820a0d3ca9787a10af6052c0d990e7139a5bac27a85b50b2a1e14933989904ca4a2c09649cd820a00b419f834f066e27320a5c10503a630cc0a5802d06f20dc45564c33869e1e8401692a7231620ec471414b820a0d3c016814b00a20cfc4e6c7a10eca1bac34a86cf24ce0024b51414b820a0c641a787a10e0600b4cb2871d0f460afc4e68649278a1bcc375977709a21abc1cb8cf7153e2a74552859b11da052a4e6cc3518662734a5f8a4d27ee2c124e6c559139930ce6198af6986b2a949628aa8820b00b40824c33828e298a4e6c7330ea622bc9a390a3275229aa0a5cbc3186630dc4618c34820b0d3c1d881b307521e840e98397254e462c41d810504ca18a40a5824d23f2004400492e9260636640f48d7d0dce08da0a5c34f2a1a1e82082c34f04ea3f6409486b90ddd00b61708105029600b468085b5139a3434b4f99749a1b61d43d249cd85c204140a5802d04da34346918d010f4616d41cc87a10f4a1c843c28d190c1234946c58d3d025636a4375866119f229b44e68d4a9b5318d4320963a9a7b1bbc31a86f29a4b04a48f986350ddd348eb158d8b12011e8e2da87830e321e8a68bc3b71b2e054a686c331020a0e8c68098390b6a00b40d982e102964b543d087a50e421c643c28fd904da34346c581292c5647cc3778635285a1a0460790f9112134361368d171a1934660ea97449a2f29b4b0594c51ab1343653686eb2b4e396a680c02d05c204140a583991a020f8413a826d019204a4c594d01805a0414170814b198b093c497cdaf2bfe6092448c01b2c09207e1bb837917d91456215817929190cbe2de9728852712a47b541fb8cc24a52016c1cf05c204140a592d50a2a15eca9787a10c5200b48f9811b0252032406786ef03d2583c31a82210cea42040fd85b532ea42142c792950da20edc6cb41fb8c5207a4110960f039e6014a868f23236a43b4189402d820a14546cc82e102961e840838271125e4324b7096a3000e00246be812309c600b436786ea805b0b840a58271049e0e64369878d0dce392c1d1824d0bee1a1cb3481fb0e9e00b4149832f112234641058de4865f085c1048d0d0122345a149c2b51016207c19782931123024466242939bca0a0c700402d805a0a4c15a88091122373c6624293852634941058e468527085c1048d22805b0a4c6808cc5005a085c1048d3c805b00b43f087cb1b521aa2149c2b51016202440f87db065e0a4a725c3a9066659a41264d99825662b4379492f85c204140a5851504e20cc4873919304021e84314952f0af6093c0e792d507321b4c0838d7d0246138c26890bf02a6366437582210cc219d484092950b2a16d40aa950d1e46093404782b510121f6c4488293198a373c164892e9b9f392c14182811b9d392e7268e4b2dd2) (q (ReplayFast.packedGroup 6 0x3ec66be8fb115a53fa61c583e921113ec67d88ab506be3fa49238aeea03736745784fe9956a0a5c547841712d93f6e2cf8ab515e64cbc5774fd3a7be4724ca7818725460b24291914320c53ec67d893590b3e2bcca3f8aee9f633d947b0d48f06662b14579877b24fe0de4530816f070a66bcc8b89e1056e3d84cd588829ecb0e1c9894d7d95a635f47b28f8f956a3e0e1528aec9ecb3d947424f758b3e50a45304f6595464e4c1b8873d01fa3d94a7c8f75057229845478f7da75208f4c5387f09eeb16dc1a787389afb3dd46be488b95de222c55a4d7d9546379c55a441789ba44b406991710de611a420b8d7d04dd3dd67ba8e84848309043534e859546172c135859f2546220c8518f6715e64ea45778a6106e20c7c1c48e849eeb2b4c7b38f6515e624549fd4f6d869e0eb27b5d3a915453d967b28f67a5022a8a7b2caa315e22bcc8ad873d01fa53e45304f63a822461cc054f5781fa4ec2396c0ed0e593d2e24881529e8344ac0c48f33815e09c272dce5b11253c2626a972c9dd345243b54ec78b264222762c88530a93abe26e84769d131acc53083832c62220cc2a85250a464bf4a044e73819649a2731c45b04e9396ea1e88829caf12ec9e54e5587124c4a727c3332d09392e1c198ea9c7f0d7c6ce4de786360d7487a91e10a4a148ccda882c9b3b05e4c8185ab0f921f926ccc6b7209d365e29287f72331357e9678a7292cf09d44b3430b870a4aa2184c309061661e24e5c3e30eee272a692c73115a22b042ad864d2fb225c268cc5ad0aba4fb43db8fa49a030f8c4e5c38301da4c823c7c6b10eee169c34e842b3232213445f878e91f70deccfc47cdaaaa5724b5197fa894b17d4b868fa488e71294215847289071ad43e640a780be15042ca8483014d187ea07861e913f585c22d92ee882b1afc8d041ad882a06b44e5889f09a21bbc47d80f709a204bc6808d17808662aa680c6bb036603dc26892671a2e4a3a47dc1b3024a62b46d78275251d227e4e58415035a03dc0fd889f024a545cc568daf04ea23fa44fc1ad113e073c68c489f81ee134409789cb0cda07ec44f822111f6508244fc0f709a204bc4e58675082a06cc0d68d171a021b0444f8de707da0cf460b4d17849e609485890dd091934064e5867501ee07ec268812f0c9210540d981ad2cae340413680cf0d9e54a2680ca8715222a5454c832906da4f8261bc327147130cebcc8a3e93971344379441581ee13444e58414976344c43d04591839e075471f441589a203dc0fd8c37035a05440ea8bb0835b03dc2c88c3309a207ec20a81ad186e272e09980390261255e0fd9517026525465bb92a2929729c418d8a6e91f703dc09780cf2cde54acb8e420984123b222c8cc33082a06b407b81fb09a20d442c8952d2a4e033c367812f007a09ba2c8cc3306a210540d680f709a206842c888fb04d23664097493fa1320c9c53f48fb871e1b3c1a881fb04de0494067966f02a20fb403282f7060230322c8c4d10ddd105688a8352835b30cc0d6841503a6073c1378350882b073c0e88125082a08d41188675063224244989219124d1056b2b890911f623cc48d89310b3e0c9c9ef41ad81ee134409980f709a204c461980f7082a15240b78d970b220e3c0d64415815e340435780f72cae06a40d781750b220d441c7835b2356365c06985472cce34944e589511296255c4a1893f0e6215643bd84149397345c4c589cb248e270268bcd17123534960068015066a022268bc77b1cc656bc3f14c3381ee07ec26881b3026604c401c8c371a021b046194d0181ee1344246889f0b22618a61bc0f7004654acaf180949867648c47989312502240a5d8c1cf318927365d8957a912307b417341e591223e8478b82d51f7d04161048a6c81bf23b456f402d81be0d3c082826d04e2033c3d096a301be0d3c082826d039e09c40f28d250f4218a408d81fb252a65d42da80cf23e63d0401682213142055468089019e963eaa0f2c0df069e041413687a1039e09c406780c92a5e00b4b1683ad18663d0416081fb2a360e5a06fc105005a079415480df120227267588ed53142466c4aecef905b238e2480c2a92b0e0adc154895c9123430c78f82cf1fd1037e0f2810525e6037c448913f278a2402448c1e5005a429c1548105112225761cf958a9123079497980df05520414448803d2f9e240615489011dea361cb778eec9123079497994dd01be00b415481eb0c4a1bac379889126da048415497c492030aa4ac74891825a0634bf240df83ca4bcc0168043219a50845b786250dd61bcc9e28127235e037c1a1801100a24c0cbf241e59122079402194d10f410b0608e86f283cb041401681e511220b04c1289008c63013c31894aa920329b44ae82150426080c6af89011ead2576799821b041a34e47808901824e015c98186f0858300b40f2890100a21e8c44893c5235e63145d882c0920327341d8489183ca041401688911b16272448087a31c96410461b8d1926a252bc390850f12ba3674a988d170dd604e43208da9aa2e08d26cec891020a362c0f289010b6a1e9268bd5310dd618fc31e9542986f00b40f28891020a362c61b89011c960cfa61bc3b12c762734af48a6d0de2138c9608c371e66086c69c4c35b0f629b24e6c2330472015c98195d6939322440828d8b005a079448087a3057e) (ReplayFast.packedGroup 6 0x485416d423f9fb62bac11f82db95e24a444b6423f95e60db4b2788d123fe41e20f7d66126a9059e4458aea82c310ac24c85a90d6616fc0bc915f0ef621d20a4c0e932e500161b283230e660ae49189059000a0b9c1a2877d0efe05840b3936f029207bc11f870c800b05e41b282b920b2477c16d88b305ce0d140b081670ada1df43bf861d03de08fc0c5802f00093dd6442912b08053dae07980649d0b3a1482a4f67b396516a239c77b0b7e11ca63ec2a518f93d868ff904498ff026455a45d991520e2c0b7874909a6176484499c70b264314aa1469b81323e3a219c4330d3531ceaad826c922f500c9ba93bc91f715648ca44b38e6212cc34e87770b4e4c9204cc099148d12b625686b70d6631c23ccc4c70bc512b66398c7e813312b43cc89170b6206dc7b0949315be245c7b0929113c206dc9858493227a53ec04c8ad308562bcc577877b11f53d8648b81b70b62516c89e94fb01322b4c5768ac515e62bbc0af8adf2cae54023ccc4ad02f2245c04c8ad30f3200b44f080b514c23d9c56f8f61099a2bccb28877b06f62bbc9a588d70fee4f927b3cea113c13d864f085b101321e04bcf997502020374b1b48fb8e624e3a3ccc9170b62026456985a914c22bb43cc8adf1c4254023ccc5c1085612643cc8af30ef61ac447d887591a2235443a885b2e211e6696a82e315460d6ca1f44ad95e21e647b08f6b095a245c0db90950b0646147868777273e02645698ac515be4ca455144ad922e02645698f7513c21ddc48b809915a62bbc7b38731036e4e7c56284ad070a460ca49994b15bd3dd63bb81b70b52595c8f184e50b06178c29f81a90356038c1ad817915be149e2df842b0d6e567c468852711a93dae48b879929f62bca7b0c9170f3253ec04c8ad315e22bccc898aec9d0b22fc35a920a8f33245c04c8ad315e229843cc8e8515da244cc7f89e09d0b02645699055117e428c7b5809915a6415445f96331d091e665308af115de1e64578935915e62fe6b19837b17f25a42744c0dd1b6d3a169ac8af2922f291c575809915a63a14744891731a64e4c1998e4f070a0aa41d44917922e24542d48a6124fe2bcc96a8aa327523dd4851855711062b142e99109095e2bb2744cf611caa3a249c94f6195e2298493f915b15e63d945514e899ec23a22742c09915a62bacc088a4702f22bc4742802d2e6a2782742ce851d124e4a742d2d51d0942460de8ee2a0cb2304a3e87e2a07f341c9de501b81ce0f8c250940a9f534d2435b80e9207d3b1e2d5870b1bb5320669e86ef07d210b48484be5a5662bca5f0c8bf22e65c8a5eed94920ca5c8a547c6350ee102665f28a8f291202645764a8f948e2f9404c81b7037227846408aed20de13642d78a8f26d20fa4377842d0d5e3b1c5ee8be109424012763c77b06f658cc3d887e3117e23448ff901a951f2f94547914299032a3c5794bf991a21f8c45f91ff1b392a3e04c8be517f22a3c5fc81b915da2784a7d84d92f3e0404802810f1c152fe6a448aec951f2bb41d091d30a7a4b921f4c6f308be3ea4232434d87d2591a04cc4391d8e02645f29115151e4e6c1d0815527360d348934a8f948e2f9404c8bf9222a450c95c85af0bbe153c5478aef158a19341a78af30e62320457885ab289e376a8a1c3a1036e0554530834d869a2bca88acbe50b5e0264369906f222a159486b939b32ce54f40a983a10bf944565f294fb17f20264547834f01fa5afc5788aef14c21e663898aa28bfb15943cc873d2f8600542fe81d1001a073c3b8867f010a08c25fcca470132096c0bc8be5222a0efc4f08bf915e102667718be501320e641f0911583720ab44f0510b8d62413a6f7d57930ea4ec25fcc77917ef16acb5592232f510ba63bd994522bd02665fc809911c62f94837809917f22bbc17496eb03725402174c6d32d921a0c5fb8fe281332fe41748be50b5e41bc86b996713c253ec523817914c22a8c5628adf06e6059404c4bf9a6b20ba25f2c4391d8e2baa2fac3791fe90ba621c8ec705d22bac0ad84391d8e2bac2fa85af02aa41bc88587a10f4a62843c194b3318917d62d785c302aa159483790d732ce442c0a9952f0f421e94c50871b0b16163c3c298c5039e11a49b991bd08ce5c0c02886650ee10ba621c8ec705d237bc2fa96eb075a0efc5fc838518ee31ec135864f2dca2f926f7c333076217d60dc8aea85d310e476385f515d64ae4b7582e88beb055421c8ec7224e063c0de85c30b5e4454837910b0f421e9494e858b0b1e1e0c39485ed0bea37bc314846708be631406a80cd0bb2130485691b500260fc42a696b505ea0ea2885d10b00a20ba288ac4391d8e449c0c781bd0b5e278488a87a50eea450c5c9830d1d05450e0bd997ca24f2bac0db8a60a22b0ccc885cfc91d06240416b82d3201e4c5479550ed9f923a0c48082d7215a403a763cd7d148d22a676388a8a1bf437c89591ff229e0de46ce50df910a23441bc88428fdf167c3f749c582f2167c1b090c30312045408589c4a1871f8c89590a3110a539a848c42f0da141061a78ee29f6305e4bd44d7d9f623e3c6be8fb11d123d948208aeea0fb0ddc83dc883110a208483cd12b208b453c6ce5041a5aa53ac5784c818ef61de46404e898b3e172c5768af30ef6457c744837911a2235c0b7838523fe4674820826b25454106c8b82b720c5))) (q (ReplayFast.packedGroup 6 0x471c32e47b5a0a22214895888322e613f48e1977c8cbb4a6432e8ee924061c0c0a683630ef605e42d28dcd21ee023433985230fc645cc99587b4a4071d049648dcc9dd34a648748aa48cbb4a641b1865d1dd246de381814d0ef605e42d290f7011a148ca5a87e3309a45ccc254ee9a55a480a32ec5a5154a3ba4381865c9dd3247c48d85b724821e0c7748319236d4a6657d81790aa2227497e8f2995ba3ca44f592990e824b24997529982f20e6494c932ea5fb05e457d855107d2227638190f687d316dc49989310b4a13f4920858f0f0645249e2954707d21bac4f58acf0926130c357889d2c3e2ba4441810b261947a6339856723d14ab619a93969d3b022c74e92fd259d10a6357827d15c25bfc26880f70852123274ecb07230e2bea3bfd3210efe4ab4b28913d011613f41cc81bb099e048c3668155029a374c1448e9ca6430a943bf92ad226a4c829b3c3350ed94d2639b943a80f701ec60b532f95ba3c145675325825a41fc03d95170e0e46e28d1c5b723454c8615189e4a5d70d8c8a092eb32554a3e3bb87e30fda4a3a232c36114d50f26231846507924d8298ec5af26cd4c3e260930ea60b153432298f2a49302cca1996aa9fdb05347f6513ba566492489d5271864245b23bfd2710efe4bf61b19146865f567c19788d0a5d70b2cbdc52e389b65e52956d2ad24e14b3e8e38af8a58b2be4828888322e6470c55552ad854a471c57a5293904245ccc32528fa2e6232ca1287b0a4e3022c918c2a51601451e2d28711228e515a8c5c31b31e944ee5318a6b14d267a452b511b829a5212173c81710420b9a88bc6772eed3fb63888feca0b303f48444c838e22320a822c7bf06b64112794c4b1016a587a735c5ed0cda5a1a447c3e3092a4ab2145c28b1b25022e045814d0732223c0bc8e6b1e52495c3f688cb20b2299cbf1913b16061c0c2d88f67159649047828ad8a0b34af489b8b02915306d4454472d893e1cb2794c08b1e5239ac3a48af7029a461c58192bd25d6299c57281770876445c4cf4e6b89fa055404583990b4a61dc19e8aa9029a26e47158a6706ca39ac0d18dcb011a0ae43f1827b10420d12794c08b1c9b0a9457e4e498e920e2c88d4cf9834604d243ac0391e520362406c26d1a2e09c224ec26d2e0609c2045c875073212742b2931306b6022c0c792650afa203467c82f905de1f1c7244e2d8ef2416267cc39926260d6c3e3982a901b21d424e808b26260d6c9cc87c78e063762045c08b22e2676c14e8a5281170e6404583190aca1cf4c158e2d0e06673c15185a5101a275a045c88f27621af435c86af262667f43e385650e7a171c21293ff27325f0c9db86e72ca24c24c348e4d339e06841a9808b0a9a0fc4003801103d203641269267039233e2726ca5b14be48c452e4e498f8e054c2b2873d0b8e490c00a92509c5b5f749324591838a3b7224ec49d0732063c492449d90ea4c4c27e8155073212741c581bf2492164419a82f705de05347128e291c5a392471182cf142d3926a1b890384ee389a2c8c73d22ee298c47b8a5b230e05e47828a6927f6297224ec8750b220e6419c8319111e4ec436081530b4a12747248703231620344814e498cea0e64c158ff30a9e5f842d28dcd029a1bcc24992929b9b2b1c56a886f82f23c1224ec399111e1cf4bae93b10d7a4c4c24e876707320d4c27e8155029a327c716902b034639241408dcc893b0e6444793b10d8260ac7f9854f07320d4c27e81550b4a05349fa8af915ce2b34046849d2639164643785908cbb1974406c14d101921be381873d22ee52d450b465d86362a922c8c4fd02aa0e6444793b10ed619a443782bd272e57ec39e91770d821abc2c897e124063934193865c90df1b040a986e5039e382232ec013001607a4044865c8b230e6444793b10d82054c27e815506a616444374e0f81da383c4cf52698772501a901c29d14f545468a8978490df19a4a5a98f1286a1b941ad82b710de0a74540486fa4065e144378882a4072a94901832114f5480e53d81790ef2480a924c55114c548c60a6996a9bb305dc92b8dd921ed488e2d8871b0f3d47862fc9126a34346c49d848b38e221752173c2e704ee0d12406c2b91166520c40685250a4666d289dc1770b4a061cadd913aa333488c3c84c0187a230028c3c14d260945c61c593129273271452b4875af3621d449c9143a26a06d4bb851278bfe1b2a49cc875127243167c782a51bce2a9a7edc0f725c524e639e85a502de0e2c96b8f8f0aa24a8c152893915fd21d643a90c51fb6594426784e10926159483c878114ba1cf40bb8ac115a20f8cba550c590ea43142b2907914ba5f8c56d511586ce2a92862c88b02ee0a9457f924915e941e626d92728a6310ac076940b0a624dda82cc99f065e1fc2822c0ed335121d643a904502f24164b2884e11e0a296a82cc5a514c6154495188852256495a822c1771fb6594427082a51e0a2b227edc399124b13f40df815512493e3e1528af495df3c1454e487590ea222e1528a6490eb5f8c3bfc2a515fd1df685188212ee6243a386d26f14c9059e577816718fe1a6c3868af314c205dc04c82a313c201d40df979f15be267c851882d2ecd1c36530861d8e620dacbd642db8cda1bca11fc4d908c9059e5778c7f0d36026411f835f05b62bac0b38893154641ec95e8af085b7) (q (ReplayFast.packedGroup 6 0x2e4009817d027251a40d4838f01fe1d042a683eb014e504c94a460f82c6022c3d7896d11e223fc1cc81c50c1e1464abe804907760ed438e85b50ac213d42e488fd0e8205bc2a69533017261ac42181a915ba029cc5f91cd301923f61cc860f11f923fe1cc860f13d523c61cc860f15f51dfe3bf9240885335f405a8428908702d482498728f5f058c1cc81c52ee11c0636093b088533dd4c394417816a47d4bce41638116105c0b188f1036a44d4ce791e7085112b61b19891312620bc410839d32060c64bf84429836a595c3d58ad30d9a12b465f8c7d0b5216fc3bb82a518e205e41b1842b319d058e20b808b02c610a428c81450a524a0428c957d076a1c742da856109ea1724a9980b9154a004c09c8741054a2bd4921941332de1344380452986c6167c3bd994f011910a621485158b3e05e43bd83631fa510a61cc83530b7e2be43bd83630b560a9414b8af51522145446887af0f62567c294842885ff41ecca788431ec223420d6c7410ac213d417f831081e303c40d641638b7e1f1c57581790ef60d8c21c85a9329e100c8e489510ba6147c291843d02c520d625793ca8af306d48f34417a286022c47f841715f62bcc28c81450e3a167c47e808d2256221414e8ac321f62a0a17fc317066a0bfa20bc8ff082e31b457d8add0af20a745414579960e05e41af89c120f62ba49968ac2888343d441788350a3e44ac8a785790882358a47fc417011626bc47f4915b11a4ecc35780df122a442456249afa5ae0e2c1cc860f15462b4c7c192a71bce62349d986af25ae0d6c4d78c6f32024424416996918d1183e2da871d0a3255f41da860e91ff1cf420b85c9073223fc8b892a701fa0d4c9899771276249b467881a10346067435e8e0b15de1584c158d7f0e2e1c7c7a6918903a60a347bf4aef86a633c42dc8595327602ac0088f7f03fe0a347a648ff882e31b439e88ff218a05bc7c78aef054a2bfc1af817920f627049518ae30aae5a745644aef854a2b5a4e0c779092e174c44188212f8e482a4cec48b02a523fe20b808b15a623fc576926f15e123fe04582a518e9105e47884168eff1e1428c871d0ac213d4a9980b902724a548de94bb0ed1183e05c80fd21121cf48cd87bd0ac213d42e491130ed254cc8d6833902fa64f220bc4390116183c20b929b11fe1dfc38e8519308e15848e69241248a05142c79295232627044ce80af0b3e155c9f1818291ff10e49fd8c7b1afa26ba20bc41708721dfc57d88ff15862c1c27fd0f909fe469247fc883110a2084895914f1c7e2c1a47ecde71559105e20b91cd0ac213d495391710e7a17241cc80fd30565dc498993b124da1c5c0d086bd23122bbcc0347ad91fe074cab744178872105c14b87ac8c1f10e404588fd0f8e1464c238c7b028a183c57d4c7b8e3a5f82561c59f2546155c56748fda46210e42e488fd1f1e03f4844856115861c0c38b8aef1bce2aac60ccde115392bbe2d991cd0322158427a90f9078e249405c860907964cf2561c5b3234e05148d2860f8b3e023489588852546155c30749b9828a1c0cc13492589ae610247ec08b0f8d227677e95328f8f35f457547ad9afa30623bfcd7d18f50ffe2a9849507fd08fe2d7823e8a0b5a7c846432183763b8a045c32101150fa61528aa687af16f49e343218ef60d8c0a685a5011a1f8c4109063225620bc8b987af073a148c1658a16855f46e40d6408b81162c14282877f01160abc1f487c706321694190817706de64aca118af90aca67f456d83d70e821eb21ebc31907ae0c821f4c39902f223f42968afb0aa222741f48f2891fb360c53547c7873214b449247b586d245f23d6cdd91e0a1c0c9638acc87af64ac4dc8aaa864329a43bb918728ae3fb453185230aa6234452d87ad09be4932157c77f0a0a022c2d28399055e14b40df832107ae0dbc3da94230e8245dc27e87c714f605540a683271c551f1e9cb91b71b991ed619083d7073214b43da8ac287af0c840bb83990a5a2bec2a8889d0ed60fa4339932e86430e6429681bf14d60d8cbde42af95de3afc1b782af0e820c842b287c70ed90c865778ebf0642571c967432195f21dec97542af8efe14145778ebf011613f41cc83911dd2172ccfe8425055e139447e832127d260841eb432186de16947a08aab159a2b6c72083bd06423f2a7a0c36f329a4acc8089015088a2a7a774d2c52b8e44ec5524ebf95de022c6c1d7e3160d2bbe282808b14d60d8c282914714d12b0e4dc8aa491fb19d48ab886f89ca1bca32ec2611b0514560bc91ff2e7e3d02282c5c90efe022c2d284f30cba1594cfe99cf11fa4a34b2885b1099a2bbc3a0816f1dd21c0c560886f016a14142df814d03063afc3f18515158521be43789da9583536c5604aefaca2133494699fd21ee45b428290e902f22bba8b6c9eb21d2275a87bd9fd15ba43a454f45058b4a13f456796c115d205342a985049dd3054c92287690cd21e7c2c59295002a490a47ec39906a613f4a0242afb3fa23f4212831922ae0abc3bb8ee922da43da74ec14d0e223a728fec9db238f1ddcc2b42af93d20abc54051578cea23f426f86f29d3b654c0c148fdb3fa23f474e89e9159a02d40a68ebf9d7e060a74ec7111d3923f656d88fd153d43de1578a6e9dd3275c93889d29d3b16948ab8895153a232443591fc8cbb1dfc0458e9d2532) (ReplayFast.packedGroup 6 0x541a561c57f32592a8e1008d589113155c4444a79b1ee017a0fbc1d103ed298624a9494924f18bc74348f18b563d4a412c35d10490d961b291e690e734540868d0a8efb16b42ae827504da027cb97461d8b56299420b8a5c88cb0acc53243eba08e5cba1b2c46506ca0fac02f861d14d10fae23281b507d50d962328365160d11961b2887311e229ac23281790ef21df4c49487386ca06d402f8873054627aa1b2c2a3124e0d9497784e513d1100e42d84028b27042c68f4365924e0a8c1cc88970b26017c97784e513ae0c8c1b2997e946b0a0470549af86de017c194966520b64df40a288310a4a43f4440941e92cf193425c93d290e721ccb27492785460a9457f89e5036a05e43bc989314ca428c41083612ef5022e9798df280bf022c053805f02cd15e69408b048aeb03a45f1405f854615d405389e70af2017a44fc7b70cf5009ea8f8027113d222e2ae90788b2705bc3a4838b2112671c2c987892c9a06c2439d89111a119a68949079037515d6152839900be225c0538afc82931adc0a445158aae383a220c5c50e9621ca201c42b0ae90dae2ab978486cf49fc582405f80be029c57b851516090c463a4866880bf017c4b3874906ce022c053816706d649a44938a67062219a458143118b3e430c1af888b0806367413d9613117d017e1cc80a712ce0dac0b7838b0e920d9c2e3808b02ce13d418881c5270644440d786c101fe017c02e854d1c92153cc9f4311a57a05bc1c587490b3e171c04580a702ce13d4581835f080641ecc8192a3056e153c2ab8311062e2b2c18c93052a96110456c496786ce029c6f38aa8922b0cf47ea488b82f21de41a584038ef2167c04580a702ce209c410919d0fd622fc95185d308064ad48c787950a9e111c0a2870323522b62334c5b50f024ba495f879e88a30edc1dc8f4a86d7029c7264367814e2bda1b1c73d0cd21c5c22840a78116029c1b1836b06cd114639e80fd2e650fa694a908c86d715941cc88970a5a222c1b5874107d21db4381845114c10fa61f48a6086d7222c1cc88970a5a29843d5836a911715941cc88971116676414e8a7891170e6444b8af30732159493d926488a3450457843e9863264ac578436b86d62a8a1b3c0a706c60fa41b3888b0b5a0e6415284510e061c7438b89af1602425448a92ef0376311c1a98129053a259a4d7d14115fd245619a871d33e216b42e19095262603f448a92ef1ece4084aca81bb09b66704b6a896d976644ca48ac00b001a002419a871d0b5a170c98980fd204256540c09132872343f4b2180490aca0e4247fc17103e60c4a382c2f93281183e2d593dc88a31d042d6839923ce4bbc7b394130376136c7d24391a3ce4bbc3b481bb09b64bd21b3c36307d216b42b280a707320e441b3913d2ca21c7428c957d1ece4f540dd828f00920ce483c812b00260f6c9c090bf0bda544a1b3c45106ce2a9a228c60f08a20d9c55544518e0a1c0c8a084508e0b16ac0bb90fd028a061c228836f251d0e461b183e90b5a13d42b285c3014e0e64382913d2ca21c7428c957d1ece4f540dd828f0092270419c9079099e04ec1ed93810bda423c1c88bcb14ca62f480c4705814e29941f48363014e0e648f392ef03761c148908a6a8e0b25b45e484cf09c2136c5df8bc30d1e2f021f4c08b1f050dae5f28af086c7029c1b1836b07d215842da871d0a3255f48e79245076a1c143a08669181d1c161cc81bf0732614c76143e986c60dac053808b14c22bac2cf83e9135d10a61648ed487d335f4c46815312290dae1b180a701160fa47c1836b085112b620397b288533e0c28c80b92afa0ed40249351236a1c742da85612a6a0e6421489c1028a1d04b878afb0e0a0c64ae24429854a2faa1f4c0a706c6022c25683e906d714640a2836b138210a21f4c9c10a32051451a88ff260e0fa2382c17732521c1251acbc523162fb24e0c71d30dd26bea118af2885310a453547d78e7a3d5c3eb8ff292db60f453449518e7a3d5cc1587d78cd21f5a49cc93913ad23fe1b38c3c8cd3158438f86690ed123f62ab92a290871374be94575892a4d02228c367155910ee35180bb2fb653842ba845086d710ec895888530aa0dac29299bc8eff0e445e58ff48c1f0e6489044418ef205e42cf85bb08820e721b1c0a706c514a621d99bd2256149476244ad94c20d9c5514363873206fcbb84163895e60d2053c08b0732058c0538565095a59442d8896d0e3a1464abe860f009210141b199fd2e9e49148e792f50ed60ce43688534880b55f438e99f10b6259442e4874102de425ca098529080a3e921b1c5192afa01240a283990c1e1c74cf896510b6215942e493d50a520c6497a87690e5e1dfc1b187af85662c023bfc9eb06c70d8c38245298e3a47343bf44ad82c60fac053852902c60a8c256460f91fa1eba256c5ad09ea15942e4839910864cdc8fb84cd11fa183c3a0816f30f212b44f548fd8b5a47dccfe99f10aca1cf48b8941301fa60acce087172e65210e3d7884311e31ddc0bc83632526624a421c2a514691ebe2d684f50b921cf484a80fd26261ef40ce81a1210a48f42ca460f93d660f44eb45298116058c4b643eb854627a2053c1630116183c3d780a707d610a628c81450a510fae053859f08522782053c78d33ee1eac2e48399038a2bac27a85610b6a1c7428c953326a2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1426cb289eb0aba4bbc8e984cd15ba3a84574443f9afe05dc2e0818f000a2af42d587771b062ad461984f328ae1c442a98895155e22fc464906f10ee1fac4358ab1031610fc2844d83800a16b48f392ef112e3d9c0dd84cf09b62ae45578ab10d1e2aca6bfc005157d359ec0e98929ac758ccc4940718ca21c440384d598e22654c92b4d079a0e1ac4a0a92130a66216c46a93709a57001455e92b31535347e32792329a2b09ec70543918e821c741c84473893211ca626c6b30d6e3132687d78926c1342e38e815497af0e140d98bd6917b234c8e088bc997f3d3414082770506382c7bf950f201901ee00381dd00f531f69b580f3011131c609c95328f1f12643c74c03b14254d24b8c005156e2a441a78bbf307231ba45bc7a318051f2645b979689731adc24d80e92cc50a3e14784b914c62a446378005156e0e1457d85f5869e17d225cc78d05ca12e42b287c9069e65645df983917c91f260028abf14b244d44ec8bc9080a05e455a92570fc645cc0028c7122be2ae225cc78d0f920b92200c64d0ab612e4398910b12e20f8c423810d080131ee9408a1492171c3c326890a938b06dc1d647c9800a1f2452c8a6714d61cc40bc922f11a244ac32d924b01321574cb289d111820a9c52e91d314c91f263e4834f13891f260028abb157e1cc40bc922f11a244ac32d924b156a15743e492888ea7156c8ee864d05961d4a3e4c55d000a06d44ec88c11562474c1538ab88af3560458145278ab6193476342b7a5022aaa147c579051e001455b8afb15f2298c1bc914702de0e1453c809915ee1584c8b82b71f66183a147c7c9051e29a4535877706f231d40bc8a6728da1c0c3f29293117d0a3e0db918502de0e142c1817502fa06bc84a8cbf051e2c0c3bd83792696234432d8c7a851f038c0db90950b561ddc63e83790a4e2bf48af88d1229e447489b8703051e0262293d0952912524c56c852715c931f62d581b70e1631f488e4cbf836e46142c19095160e2c140538c7d919221ac63dd24b23ce02623e4c005157a2afc52c81790b560de453c8abb18f62ae48af88d1225647fc8a799030f92447263dc005339e31c44ec4c758b561c2c88e88bf119245cc43593551246492c3598a5f01325d3c5324c71800a676c14f8a708af315e4637cafb25022a922bccbc90af22f9652b928114d515e60db857917ca31bc6388aa915562a9c9cd915f32223642638c1b7250215e2637d281155631a61bc8a798e1629e25f2c579273e479c04c92811556471c54e4579960e2ab42d5817906e263b438587110af2459404c4bc9800a2f0e54d9281157d2efea02809894f316ac90449c5836e3b8a4cfcb0713d62c041ea8adc92bf0dfc8aa49398c5a5f0248ec74b1d01246e8da969c9233077c7354831a01a59d4705482f8a66654240bc15301ee07ec98d467d871e3f521b2c17f03610c463db867c85cf0b9c45740a78b56488202fc4dd0dd1001602f9749054a001440b882f014e063c1b2839900be06fc03a8bbf1106428c82989390e921e043df835b1785029e1b280a71236247c57a883106222f240b3483186ca4452417c3650732063c0df805f15f6271403a89ea902f017c1b28399031e06fc993817715f22efc441807521464fc44f44005933e257c1b28afb14c60d9495e8aa51232247402f8a79105a20bc4188817104244ac4078881000926be06997ce92bf257c4cfc05f0ab20ca4c33495f86ca017c90a8af890bf2a741de8a9e8feb16942d48ad28f5f56c498e4699910225c2334c69f233223c21b2c05f06ca029cb8f81668807267c07684030fe911963fb819286cb0d942d683991ece16b41b28ed90f5d0d9633483650f5626ba1b2c2a50cd2119402f869906ca15742d68a6516022b240bb87810bb6124c2678ae307c6051cc748aa688cb0d942ae8399037644a4232885e8cd319a434c87af036a42942498be5054a017c398965715ae2b2457183e312be1adc9734be586ca15740da91290d3248c23d7c6992f3519a683787af073215741b28669135f0a9434c8a65135e2c0242fc9d1135e27aa3d7c05f06521eba3e6c64d1fc51ebe053805f0b5a0d9434c87cd1c2a0e644f289db0c9a1ebc4f59679257a0cf47f147af8e62217a232c69908ca26bc3d747cd8d32041cbcd469980be0ca41cc8365112e1a6495e8df505462f9234cc05f065215742d683652e9e4a241cc88971bea474c8fb99f109ea170c0538c690f0255b47d287193142670419e8c470f9e5ff441d9733033a068c1a891f90b2a1a643e689d7057237e47ce82911ebd1f360538399067a31bc05a8d67021a09bc3758d0f045a1f32637c0a707320cf454f8ad1057203a46fc4c698732225c6fa8c6917cb2f944f54c69873215742d688971bea474c8fb8c4718d131b69bd941898d3029c1cc833d1b5a02d45f28adc988f15742d6951f01b24d4477748e1892e2382577c37315dd2b0e2c48ac2927f0e6449f4c3d8c1a3ad2607c38b28892fb612f8d8897d71d047d343c38c220f0a5f2d21900bd099e1338f2c97c711247544425b3fa109236bc02b0dad184e30991e497935da402f4bc3a48e017a5acc09916b119660228658978313249d24bbf9126017a053c74f014d2ece35e86b90d82054c3044af3a7661ae435e988d02a644c22b9c5a70ae52bc62d393d095df1de46954aeb8912) (q (ReplayFast.packedGroup 6 0x2b948e58aca8a4f2b643878d248a132b5c6c28afc804f009c04c8155177e05341548e38804f056c2d8824f23ce022c1548f2b187e157401340b186b21424058852732ca244c04c81550cd2053474d4527849e1d4a058c56533fa41bc86b907923d6149c05882ad13d102c60bb877723761a7cb558bf713ae231c4ef87410666229c35880b10ee1149e2b2907933fa279457f884b11e23eb455345098c3a1424127996501ba093c04594cc8a1305dc2848579013114262ae996523a6142483782ad13ce27a44ed87310eee149a284caff13ca2bf438588f086b30d6418685088ae70aa4459450986b215cc2848939013205545df814d0552259c98584cf0da61b34a324939849e65948f380b701ba242e1548db68a1315cc0ad906f121602642d2814d055a279c28489da9217056c2ae9959055a27422b9c5b10ae602640aa814d1272259c48592db14c9242e948890a92cf093c05b80dd1af524e62b98bbf05525224485cc0515f915ce127855d32ca479ccac82a913a2299405991d31d111426398890a86b30d6404c861d0ae624e42848ef50cd319a457f86a315ad14260dc8508927315cc12789130ea7037405b83571b6d15ce2b2906f273667f483c81b70ae629a4532814d0eee4922334c69f0d422b6a30ec0990e4e05540a684051d3d15ce8fe89e8880b1c44a278b0286b365941ac9165080a06dccfe89d1055a2992284c1b714d218744e84405b2ca02dc8f392ef036e124c5348a5d0b561a8c2b9893886b315742d699df14d231d45334197851e029c20283590a121d4c0cb45098a1205dc0028ab10b5202ec7cb450986b219a40bb85090d36222e0bb80052b022aea334c88b02ee0d642848668909705dc8b4884b0fc615b4bd44669800a2ae415689d88a13001494691d3155e157455d8ab50e1e58921acc177031e093c00283590a12259c4b88669141e00140aa8c331cfd283e127818f02ee0d644b880050cd2022c7928abd1a562ac4bf980bb0ae60cd49dc82d31f8d25c60028897157a356455a49678a120014cfe8abd15721ddc2ea96aa91e3654c47848958942381a284c00515762fe455e4405814e101428446698cd21a7c3508c488cd331843518c44880b001452c840502aa30cc1278a12880b16b42029095036a19a2202c405179119a600289d90166093c1ac8e89000a2af4cfe8ab90d3e402a284c0a70a120a3a1a8c24f06a114260028c0515750a3e053889515f635fc334828f160e0c3645982a922790a3e6bf86690aca14240bb85ab051e0264186871103161f9c3f688671196667cb528acf20de2b72284c0b3017627ac56e81b923890a3e6bf86690aca093c2d685090e06590ca9a92f3051d19a66bf8669141e16c4127855d32ca479c4f582a9016636dc01380dc8cd32c146bf8b070e161424393830d02aa3a7a284d9650a1227ac3348b008ae71a8c2b94895814e2bec6bf889512ce02640a6856514d625c453cd959160d22566bf8895141f02640a685a5160a492c0bc886d1b0a1fb456e818b02b602cc4f549718b5629ac0db995b2736124c56e80bb0d462bc431693b892cf45940db8a6a912b35fcc1f8a6a851f52bca9e81e4814f0a3c053896715f625c444a8af8887f10fc04c4967814e259c54849a7933e3f224b3c967014e269c147489586f622524d3cafb15ee1dec0bb837b2d2223448ff834b04760d2453c8af9069e44ac4cf8fc905923ccc0c1499fad423fd24b3c0a71183001455b443f82ee10fa44ad0692c665fb445f82d111291756b1988be88e7034cbd840a7851e029c3c682e508e60d3c2ea88b3977e60e443bd3d50a3255f438e833723364324a5745d5869e21dc5df817732ca17544f387312d221dec1bd97008bab0d3c0bb88b30baa58cc3f188c1054e2b5a459d2ef0aba474c260946f15fa40fc5724877869e2efccb285090b8227aa425c381305121160dc962c88e72f242398753a27a59442d88177031e00141c88f6703762ad46198aaf09b63c0c558452d82ee4be21f5c4f507d511ce6bf8177031e001455d87310a5a2764ac08ab50aba225c55c837b03e258ccbf68525115e5b943a986490c9e2abc53884e120de020455891530b5211cc559452d8e6205dc0c78005020e06ecac08ab5112e2ae41bd93952c665fb455988af108a1d4c557443fac66269a0cbd13d2ca2063c002852d153606ec55c9349099e1ac455940a7851e029c21f80051096065c54b887701320f84a2b8553141d21de2b2817732ca27549598a85225e1c0c44a88c90fd6230454590d733fa2a346838a92832f15940cb809902aa21dc5df814d056e0ccc8978beb06f61cac74686fb074230349cd8269275a2b6c6bd8e9b08923a4a43bc8b30131065e0bb99651ac627a41bd96330fc6230456d90d733fa2b9c0cb8afe909710fc4258877013222cc581924b10c645ccb4848b3a8ae1c44291925490ef65944f38bf913d1212e425946f1605212e0bb85791ac602622eac5ad020e47dc6368c471aaa04446db45799ab215e2053c28f014e10fc2b28b070baa27ac0dc9965238a53cc04c8155061a5b043888e9f27d23a4a2eacb070baa026418688b28bab14242e0c2a71601029e147843f160a2c1c05389eb32ca02641869920814f2c1c582870b020e592404c855d0a122c044cf80a709fe175446488c5159e0514425888112cd) (ReplayFast.packedGroup 6 0x81c13a85e91ffa2f8c69984f0840f044c6aa804d1b6e402c12f82db0b9627c459c810b08922fdc7058ffd09e213a47c09558822701346db900b04be0094088811313f227c4802844917f209c47fe83f30822401c36f860d043618c44ff87d11e9a1324705805d1cc101360268b87009a5574705803915e101360268f3900863dfc637820690571b6c6ec42079b9a0362026cd5520163cac014821304ba35bc400883f0faa081c61f8a2f07e6013463242079aaa402c795825d042635bc401882b10021f5441f802905b6172c06e826d013e036402080451d063ff436b90051bc240346f390070dbe630c103804d1e9a526c7054de78dce57542788e0b07e601326f0cd5504ba084c6b788031056186414182891e9a382c6f09007318636126f0d8e1044a0b4c7e44dd984ee3d326e6c09b1a29362686e900c98eb00e409395ee945f402c8028c750dae01347fe8e0b03963b8c80386f3023628ba6c2c6d52b651f4601289fb0fa201325f1c3f317ee185c5f1825f1ac620fc6ce8d890216228c80280931c1636147bf4d9d80620454222941b018d362601899310781361620d8eb9200e30f48064d8384ee3d3413d863b044235fe8658e0a9ac700c412f844917c642e40634d598242021a699d00b0c2e097c01882db0b9613a46998e0b21ca1f843e596af201a1afcb14865e9a6700f40299559045a021a695c12b1dc5349610f95bc842f4014012811105b6172c12f86170892031c3ee87e1216e1f4c3e58f892d5e401c80686e709ce11fc7058281050a3d347fa93531f92085ca2940bf87ea02fa679c0c72176636a05fc4450c2202fa63ac3fb07ee401c0e58ffc98df09ec632ce0b18c3046c7714c49851240325c3c1251dc511b62368b869883111c3708b7a987f04a47714bfd88ca3dfa5fcc0af201609d4224899097ef111c22490051793104c7fe4113888e044a5dfd00d1d72382a4fdc091021202f2089c11313f1264685f8ffc80cf154c03348dd88fe424a40fcbfd17e60a8462c43219886314c1de8c4085b70c844fd8a4914260b6a3e1c23d14750b6e77181b705b6068c7fa87eb12e2671ca8782791efd0b6e70582db139e0434085881e85b7382c77181b709be1f0c83b900513220f6414488dd201a09ec140829d1efe3d344f786950d9e190416d86d100223fa40ff4af181b2027c6914a8d83463b8a545d63d2605288e1418f4c93f70c8452489fb142706d47714a0facb62d8c1ba8b4293f7292c77181b710d926464fa80e916ad25c61af837116851fae1af87ea9273630c803486d854e0a944fa47998ac61e6240fcd5532ba36da255c6b310d9100e418834a87231a5cc4c4321872212ac51b89390642100c40f84e52ca2225cbcf8a3f148605ec5228a471c5a293a201c81f112e33ccbcf8a3f149a05ec5218a45148e10ac20185a12f2629049468a4e92cf01d4526493989560e6a485c9d9155e01a453848f1a10627423bfc77f01ca03b4511477f941203a45e8469f95aa573456344ab87223b8c52481b9139e0f6480284cd09550f6608a810f022e0f62255c69f09550a468068e0b05223dfa34fc1011c1615ce07280ed13f512ae58a89ed020226421c8c69f0ae60e6c2d88f67147e204c3bf84ab07225b9c7fe881f118f2c4c58883bd162d12ae5268a4b14862944520815f0956291480284cf06412306be68a4c91672c6c58e864d1621229e0aa885398663a0a2b9c69f1492214c2d8857290db2e7c35a8b8c8ae7292c2b9900d0d9a38842bc48538d3e204c524483184ee09ec13e883081c30384126484ba21e165240fc3931fea0d843f5c37916c51d4e388900e8d3f18b47718a4903721a7c50182a717391a7e52592ab148519761528b1a8c5b5e8451f45d58b4e60ba2d2c3931fe915e615389ce87b3382c1ec8db68ae71acc5284527a1ce4352232c27d201910fe00285a90b56312221dcc6500ea2f620c5c5a5243621b443387ed118a062c2bb9726882f175482a400180023b821d3cee10cba3a9a037c03900dd0c36127808b25de479c0948dae851f082c780419784ee3942053c24f04b60d5a013c30d032e009c14780a718de301457b8333082e0e9c531837b0ef605e4ca38533320e119441343a7870a0e9a20bc77b18de093c1ab82a9005a393c57a881f14c6650c8ed435986fe269a186c027014e093c4f180b306b20374186818f037a361a186c0a7049e0d6406e802713c602cc0cb8a63082e242c186852715ed105e013835915aa065c14780a715f21ddc21f8af713c6538446488531a662b8435185a9016610ec20b97db07762bd431691e91bd110fe4f1877729c223244298d3315c221ac45f917301664d5492586af0132538446487eb0d4616a421d97db03060eec3168145092637a49eb855f0afe145a1acc02713c6065c14780a706b2212c5528c0515ee15cc57c9839087d15ce4258aa506661d040bb88f11ab21c0c284d11301310d66013819714c60d6428485279c9e31ba284c02706b2029c4f180b3032e0a3c2b98af90a123a7404c45098b66009c53183590ac2029c4f180b3032e2be4637838502de645ccc1892086b3009c57b830d851e1cc4ca380a6832f009c46040b1870658442384027851e029c0cb8359016216c40bb830d004e24e404c8155177e05344b382a90c964bdc710930b092614242938d850d42))) (q (ReplayFast.packedGroup 6 0x35bc02795f295e3010c7d7815123dd28d604f826528c50a4e2ab8292945f165405486ce94470fe4cc58f8893f727fc0028a26810700a4041900493e301548e849ef807a5a8a4cfd559288d264612780d6927f160cce849278ac2159c23448dd8b024e12451c0051495226e0028c4490db160c9e0406180c24412430c62521a120fe41f8ff907f6353a41fc3f507ee354a415c13902ad205684c893f1575200e27a881490035a8cb4c849c8fd31a54849968b04991f7ebd18b5c80d721b403547d5a17e1fa423447d1b15a04ba33fc7172225038605580e08cbf16cc3db46578bf264ca32ac5c70462305cace90d28c27093c12345e58c4a433a278d0210ed511362e4844c88db1c1c0d8445d8c6a189434043d9aa1e1a54873845c810f021c6a8810f1a350f468da8312818f4c3c29d8a1c81870f4459840038186000c063433b8a86162c3de42db8a761da212cc1a30385086e6768ce70a02327a10bc29f13fd024630c90b31add023e1f983da810f045c0868e068107045c3fe406b93fe0a8c5ae404d870a0ea2019c6a72176024c12c80c4805f01ac0268439201600bc10d90070dbe00cc80286f3010636dc12f8115010e40346928f4d0502382c4ff811f1dc5021e3068c3d19e6228c00187df0185020e017806b05b6402c806803304361bcc80386df00d600bc0478119144600f410f96c2806700bc0358033201a349410b8f4c8067402c026806b005e086c0418db70676097c8038439187a228c3ef8a23007a013421c8057043e00cc0438e0b020e0244061433b80d62f8c5e4408381060b6e6928f4d04ee3dfc141c26521b9020e8068a23024e00de01e8057043e020a019c0531ab100be805804d08723cac12e8037200a086c80380331b6e045401792390c2500ce795821b200e085401b86f320164014370806b00663d341408e0b023227fc59682a304fe08cc4cf8b5c80673cac10d80370de6402c80286e100d601349b5825d00660a0c1368b3c85071a5493390dc806701ac02b9007042a4014370825d0c32013421c900d011e636c493862f023222841f983f5010e1ffc44c8ffd04463bfc32a8fc90066647c1a38e8284370a0c65f408fa01a40140268e0b2ffe11b201bd00b1e5609740268439006e36dc13a802f04363d3414190070dbe0854309944b10021a2434687df201a3dfc062808f2151086e017825d0c3201ac026843904063bfc40088030fbe1f2c13b821a850766e4035421ba1ca63745df8f7e806f402c795825d0c3201ac02684390072116c0938ffd006e086c80386df042a3bfc78d880307e61f2c61e86a7201a1a347bf8eb91c160a047a680570109086e79580372016097430c82071e9a080c77f88030f966374806821787b23ae451a420780ae089c63a406b840e355402684392016085c6db802504be044406387dd0fc222643e987cb06763dfc16d900508c61b8402585e5050601ac803860d043656e2035cdb704be009402684390222031c3f087cb0fba1f4c19d8f7f09e23d34027820b00d513c634a8635044262241264283a00a402c80698db050630f430a8f4d200e403c11096a28677097c3468d83200e1b7cb1c42db8872097c16d900d0676401c10d950f28a6382a19dc6e70c6a2374705865f0c6a189496c822120ea19fa16dd8dd050630f430b86151e9a401c7fe900f0442012cb514217a016081c10b824f2ade43746aa8657200a045c0268439201a13c485a820105b6401c30683fb1b0a226c430833b0daf594c7054657809a116c6c484f19ffa185c6aa804d087213c4803821b31863e24aa48d8489e357f416dc2211445085e8058217200a1b8416d8b3d0dde1bcc278820685b7355410b9005022e402c3708207009a034c13289ff1efe1bbc3798d151056081a10bd00b040e3554026843908b63ff430b82db042e401c36f821b3186195c7c44217a016085c80684f1abfa08847a690dd07b309dc7bf42db809a116c7fe8617040e355421c82651efe1a3416d90070dbe410c7c442db840e09947bf804d01a6355410b900d05b60f641008d1687b3081c4f782211bb10b6e1038d55021a20ac705421788b63ff430b843931ba228485b82831f123d34803863b044257f41328f7f04f635fa103cd551e56084c014804d0872402c12e8eff10021f7c10396f11b6d081e026843920163cac30c825d1aaa00a41098eff10061f2c10390050dc21a9c343868d1fb23dfa103c04d0872402c795861904ba355401482131dfe200c3e598dd201a081c10b8e0b04f643747bf4217a69e526c6ec8f7e840f013421c900b1e56186412e802904263bfc40187cb31ba4034400883f08b63ff47c490070c6a081c3ea826d11ba382c08695d2840f1b4c37386a70d124032089c0a517820932026c04d1b6e402c12f8207200a111c6208b390dde34f41388275022658a4a878bac822701346db900b04be081c8028447167209d462086f30c4a1bbc08981071aaa04bc01286db018e3d343ee820b216e2c9c36b81dd0cee0f6c7fe42078226081c6958d54840f124c0898107009a36dc805825f05b6085c1f98d631ffa1044803821b040e1f447054217809a36dc805821713210b6e6db80252016097c79582132b4a20043ef89fb1c16081e0918ee2822701346db900b022640141ec844713f1044e0898d55009a36dc80582db0b96) (q (ReplayFast.packedGroup 6 0x5dc58185ab01fa5afc80d967315521d0c04c81652f5e62bca0a42ad88021ebc1568c1d29f627443a392d52bb20bac4eb474788020ab43d78c1d29f627444f480fd2d7e1c4c4eb42ad8802054c3d785af20de170c61084f525de479c2ae84d9036e0e9415483a1183a03f4aa896bf0f7e1f043a38743113e5ebc9a88c3926f60ab4c5d859508ae343cb4496cb04de57c411d883714a61a2c53742ad811608e4af888372c760ab453e4c2188021ebc04c8c2101fa0554b5f8c3d0f1a1c243939816987b266c616c8e30e4e513c5e8814d1ce930862008c1d8b96009a4cdc34f04b60b92200c7af139e29142008a511336305e1538a4a933729144e794fb146e039c8378a410942522426c83a102020ddc7064401a0de2904526899b055252243bd84011495266e8378a410942293452787770802292ca4484d9036e0e8480a837b146d1ebe2d7906f06a6305c4cd80c7098228742f092ef2aee14ec29e9073034647c43d7499b86a641bc2e58c1d000a30844cd81bb09264a2429e89d9155e2acc52c802707c605dc3c0968c984330740028c1706a616bc83785cb15722aec557864d004e4af43c0967915362efc19e82b9248262847cc4c1d983a28fa2bcc5791495307660b8a4b0566273a60bd1d30aba2ff42ee8a3f2e3e2aea605c7311f512ff600282a3139d2fe632486e897ef0a94bf446d7800a29322d1c5a30dad01668eb90f900b202125facfcf0dbe3f325f1c22926da0c4a1a5c77b0695016602a8059212d2f760bd8bdc97c319345a2497d893216ac3bc81791d09250e4be800512852f4e5e98005162d2f365e6800516211e4e5f0879297a30c7c5554bc99ce6118a5dfd81f20992ef652c807515752ede18f8b0c973717bca924b3d989a3142596cd2d022236024cec99d2bda30b24cec37b13392a361bd8a68929325245334a27a29e11924cfd92f0e4e055473a491bad16246a0fac23103ea227a4cec375177925261bd8b0491331ad47e0444b88564ac422545d58d3a175241fc64d05723e6234cc0051496294451b8a41148e1cc4194965712921a64522480b800a48645024809800a293a218c431019a08fa3fec027147d1f6e45f911c8fa7001451b46d78b4e2b4a356c005149e294498b8a36822b043c08a8d088d53451423245dd82ce2d62232c5a32e4d106e00289ce87f7123c246853b0afe17721e1cba30d6e2e2216dcbd10d6e2f6a162c5a30e1215548cb42b5849e4d3cab74215907e0852143c02b0785097662f80051735095e08c98cc83033ebc0c042278b8e1ee451742159ffe35441fc8ff6840f00f40f4411782d246e2048c3b707722672008c01128e5020e01d93791815018e01e8b2c80c335dc6d885011b69017616d8646805f32fc017900b000a018402e80830402088410f90071aaa1b7c03182831b6e097c08882b5101620243e987db2a1e382cabc80250222402c12f989b30fe0fcc3564063a016017465f80830442401c30680610dbe087c6aa821d040200bc002900d022e0ec41d482891c1602440318db7020e048c12f82b5200a202c1fd88991b09045e02e8cbf01060884803900d2016018437586df043a3f24017800518b2312470582871fea0b147d582c90a522a345ea4083997e0184b1f8cbf00c240341448e0b219617dcc4c405d80c2017434a8fd880bb045c0418061197e40341038275050e0a247fa8e0b058a017404883b12dd60cdc19886a903fe4faca57420780c2403414486d6822f3cac805825d00c200bc0028a8704ea027c367802f000a3cac805825d150e09d465f900d050e0a247fa8e0b01223b8a041cf2b201609740308cbf2c7e4034041811714da09d414382891fea382caf3809105ee0ec208bc0831e5658fc1088213042a3f246aa900726a657ac31d83ad06660bc408b86ef220e52ba08bc41b2581020e795900b04ba58fc0178005150e09d4805825d0c3200bc002900d0db2020c5fa86eb0dde638432c82071c163ff46aa810d1aad020e1098215177d01868058cf519e232fc04186d3022e1b7c803822100c1045e04186d31efe00bc002900b197e3cac12b826d0dc21b7c36c8a87200a401c8068117044a0ea46918e0b21b60e1cc2f4117805e00145438a6d0422084c7e48d552bd60cccb6f40839efe00bc002900b197e045c5e482010106087c10e956f1aaa0ec41d48d231c16068c0488db701260444012827d056a403440487db0182111c8028123242d024608d8b3c81072f2408b900b1efe00bc65f8f2b04ae09b40418c1d0b3e09f48068091144e015c11183a9260601341c38bb728463082048c02f000a3dfc100900b04ae18643468225044e0ec41d48d550052348c04887fd1c1602d40838b3d1b6d020e65f900b1efe045c5e48f2b04ae186423280830de6289c11183b1075204ac4cf8d14944f08e46918331031a382a041c201005e001411386e701063552030c62500c257ea08bcf7f005e001465f8bc917c6088410f956f1aaa2a1c69182711c161194a4d86f3200a045c6308a2697c7402c7bf802f000a3cac12b826d150d2f267bf8cbf17fa53b468a4bbfa00e57746aa46f78dee5a225d6c2652bfd2e1e09481a8967b01740d196dc80c7068cbd240618c76576c031806096731d044014b2dab564872593c7670f411ab621c8bf88d5316d41c887a48bcf1aa42f386ac809f) (ReplayFast.packedGroup 6 0x53ecb5f82dd03ae280c4f6871313e50b763c6834f05c9075e07380fd0d325afca7d81d705ba5bd451b42dd854e2a9a0ebc0c701ce1a64a7d80fd2d7e165c1ab979f020216fc0eb857305d5075e15c831f2f3e53ec3a78b1f162a1c2c215849b06e203a42a98b112682215c40791ff0cb60b7c16e8345029605140eb823b01323bbc13745bf81fa5afc51e459796fe2c4c3898b468a6305ec298455389be20143938e1687ff029c1a8406980d20ffa279ceed0967112477a4453949a293c5238a45338a2902227c2771d75039e2e5802701cd109634e879681cf29442e5802701cd105e8ad89d682bf05dc9528ada81cf039c227815f1016031c21284f3082e4c248f3913d0132154c2cb84b308a5165e24989f716e22db426787770baa4d5c5b34553a612124c89e8b6516262dfc4fc8777099e34045ba441789e61094227880b018e0aa40dc8a0313f227b420b89fe89e710940af880b1226273a212c0e7101610948f38099133a2e4c0af842508a744f45274425889e031c2298a37148613cc0738a41089e28dc0638a43122e2914ba7880b018e290c0738a4108a612cc04c40e7983a039c4058911139d039e60e899d01ce10942278a3709e7105c52540e7884a16fc227815f1016031c52184532612479c84a913d0f32124c04c8597163e2e745c584f30856039c358931910b61dec0bd887a88a7266c40544259016057c9cf83a50849113e0af880b0aca06dccac91e70132257c4e5844f1222595cce78b07159e2ba444c8b00889f2d4c4e5895f101606dc0af91e70132656c2498565089e154c455884d13d62b3c58080b50e221a742294553889e2d4c4e5895f1016057c0db91e70132656c24980c7109a27ac56796c115d202d42a98711280121360af85651016257c53c444f96a6272c4af880b02be06dc8f3809909e642542cb995b09261594cac939f098e2c045748b0713d61a742de842b016a113c426877932ad2d4e4af8a509397257c0638adc92bf202c0db815f23ce02642b299590b96257c4889657339e272c0138a4f149629145208ca11f81257e2e5802716a6257c405815f036e479c04c856532b22e4c5274bd9a65229025e5ca3900d229025c9c4b314812d4e4e7880b036e4e7c60b495f901606dc0af90950b0646142cb91e701321594cac80c716fe2d1c388895e962f4fa4929876a9017307440548c7800a2ac2460d2530de521ae0028ab4901728fc0af83530d3244d44054837863628f2405c5650b624994bd047fd828a14646194735a2e6470c51e46ad8e820e3a34cc9cf054628fa259c5a70965164e2c98d128b43356c68984491ac115de27e80051865140e24a83bd09fa65ac74786af24a61ba20afcc1d02be2932259c3bd0aa61c44a53850282bf057c25980c70aee0aa48f380990b62516c4e7864b0e1e290c5208849149515de0af84b30aee65944e745778aee057c25980c7139e29444888837149d15de259815f139e031c48881b723ce026452785a30b41057e25980c702be202c34c85b125ee15dc44b8a3f06522fda2bbca51147e1cc41948a430d5a0dbc8b185772eaa1c3c52346ad96221cd458b469982be172c35687fc82bf12cc063880b06a606d48f398d52522057c56e8b9316e6241c5cf415facae1a640af8b548d33063c34c480b93ea0ca4405483787322d6438485550b46447445f88c922e621ac2819723118d16863848a430b422dcc8c792af2ec516863848777058a447418c88bf22e64d2c1ad99ae82bf2d4c5ab815f16b912ce2e58027149a20dc2d091e7055206dc0638bcb133a4bbc2598a3717b213345258d190d3a23048194bd994a25d4452244b389be131c5258a51096629125e5d1e713370aa452745a1983a293441b85a10f271e344cd45a1983a294441b8099139616845e58a4f0eee1c243c94bcb906e293c38494e5036e28da4e5cc1d133b031c521489f816a1f8c42681832e6e5d0a41bc837113e2aea477c3d7109a5d0a44fc837157e28fc0bc80c715621cc483248378dae0014ba48a508f7716c43cf4747800a290a238c14926ea11c2063c0c7077e41e40dc85650e8e29343d7c00515751d1e06390790aca0efc0da81b909b64bbc3a3800502ce5da452c4747818e0efc0da81b909b64bbc51b8a3f2ede291a2fec7d3161d13065ec8005163d10065e5899c818f16bc83780c70aca67f42ed8a1d0bbe124c0a984012a7a06dc15483a10bfa13044ef89db13a227a44e589ea8983159424981530bfa307451b8a51148a29045258a4f0d621ddc07393a3209e341c45f872f0ade60b43b64401818e41bc20084c1147e2abc0bc83530f02270455a96272481130606399fd2f3510060638565143a67f45fe8a3f15662ae455f86b10802208c54d4401818e159450e835317fa2acc8378aaf13b2242451f85af0bbe06ec0a985db0926170c3a0816f055a2ad42a98a1708021c0c034936714e10ab68e6871d10060ab4920440182f2154c50b92570e061f9c3b4884711dd0ab694a86390ed1031e2d787af055a130450e85e125de14f42a781b70552026420080c7149a299c8c68b0288030e8497240c7855a1ebc2d784c10bc24bbc04c82a9018e1abc2e58027149e29443bb86a926a90ab63d785af20de10041568ae51596279c60e94fb14ce05dc3a382a90f020b8c4cb94890f76406a3a3d4fb14ce)))) (q (q (ReplayFast.packedGroup 6 0x1c0c04c835b2d7e0d5c06394fb1582004432a826910e627a420b89d080230044cae98ad2e0d105e0a6939d082d060e0af879303050b7e8ad8c2e8307060c58180e702be03f4b5f818329f6299c16ed15b1551060e073801b02be060c07e96bf32ca1c9c04c8155185a057ccb28099037253c20c1c0e702be031c2e181830b621e041a782a905ba177c4cb853720c266120c1c0e702be53ec00680c70b86060c27a92ef23ce15742d683a101fa1efc3e085470e865ebc9a882df08f262ec2ca42dfa6a213d4275993b0b2a04eca998f1121c24f9c392418382be187400d415f801a006c07380c706a6057cb288183226a133c463873d01fa12920c1c15f06a6006c073800d018e44f42b280fd0e7a488cb2893b1262616c400285c303764224ceb819d034227040aa88c70306131c23c956110d616542bb84f91946554c1de89788307231c00284eb084a3c8400287fd1382055439e80fd03061f8c3f388551022111415c879f0e06628416f8c9b063210249db4445984e114cb3e415f86a6006c073800d000a031c0af844525de479c26781b5097a2aec0028a9b028e296225ec0fd0e92231c252c005157229645598177208911162d892f70d361ebc3ac948682bf003400d84450376479c34d888b02bd111600d83530b62039c07e800d000a031c2e19089177e0cf4222855d2ada0fac25296791f4a628446384bd1b5a02d44fd8a29107e287a25ec005153512962ae85c30b6203f41f59089067a00145df88690f76628446384a5000a3c846d044a5800a2a9c50a8c27113e114cc5c44458036039c07e9089067a00145df83530b62003434d81550aee1114b3c8e6f094a24a43d744a5954e30943268c2a888b006c006869b0aee055406387f501ce03f4844833d000a2efc1a985b110d2516c22290ff1b96114c4948a2901d2313a229cc2701d22852222c57701fa422419e8005177e16c42e191f110fe54ec80b8e5f02ea061c3f3886724964fba212c0051571057e0028a58801b129407380fd001a5afc1ff82dd2f3e054c06385c3084a057c25280e700360034bcf80c70132055422284e512222b645728acb029a140a222c01b02aa003404c815f094a039c1ff82dd29f65e7c222845313ce3a845724453829a114a252c00d01ce159439e93130aa63d5a229c1010e4e282c5f385751ba11116006801b0132031c3fa80e729f629744ee814d2231057e073801b01fa0034b5f83ff05ba5e7c0a980c70b861d3c0af8445084b479c2ae85ad32ca1092222c74f01fa5afca7d979f01320554393845309ca06e448888c12eda14f43de86af094a05dc6168709029a350c74a84451d2112965f48a5f2e2e296a229c5550e9e0554229918d1859114e080874f0e4e05545f488f1029a37420afc01b01ce00341ff82dd29f6031c229996502be0262229c74f01ce006c07e800d2d7e0ffc16e94fb2f3e054c06385c302be02648f3855d0b5a109640283eb18da12941d283a1069a17b42f887b72f5e5b6411c935103f25c24b1d415f8aaa057c52e400d8036003421287af0aca49942d88352801b109400d80051576006c00283ff150e039c07e80c7339e00341a94425884a006c00280e701fa031c2e1874f08a617742ae85ad112e37d41f5908906a60cf45df87bb31422764c478a9a88a7006cbb480c701ce006c00284250e9e296427e81550aee03f40029089067a2efc4cf85b1251a1e7c9f48e6d077a2aba225c8632a710d561278354884b006c00280c7156109762d3844a83af374c6ff82cd1bc5006e07380fd0036075c0dc996504ba16c40168997227a38843cf950d0d960bae2f694d484bb006c0eb99650372039c07e80c704ba159439e891326264ec4984839f099e5f0c9cc87710e5644e4893425db2ca0264488825d14862934525944f1092290212ec0fd122265940dc979f2eda14f43de86af08a6290a0ebc01b06a60974b2884cf01ce44d40eb80c70e7a03f45258a37148629140bd904484bb28fc07381d700360d4c2d892f72cf203f40638531067a20dc212865d05d612f40a3825c8cbb16c497b9679067a20dc21280fd0b8606d4b2b9289132e14dc29f917f327616540be82bd141914c607e88a90cba292c25eca43149a16c497b84bd2ada3e943819756897b29044838a46884b2a9c5a287cd16990bae58e8bb711663f8a0ebc01b06a616c497b80e701fa031cbcf91e309ca499444b96510a7a4ba4357879f0e06075c5218a4d05d62e0c5b4853085d72904b8b8a4483af2c4c58e8bcd162a5c5c5e9401b81ce03f406383ff03ae006ca7d96bf05ba0bac4fc8a03140227b44f985a70aca1cf498993b102f60dcc15c877907420e7c1a4930927321dc441087030dce22fc21289fe85d7039c1ff81d700360b7407e96bf29f6031c17585bf0aca1cf498993b107420e7c8f393092f864e643b88099242e1cacc509139097a17fc36587990d321ac43cb82a716da0ae41de80e51bf91e5e1538b1a8d630a9c5bd4699969e2d1c5868aa7168a1a7407283bd1c2516fe5d08b1d0b2f456c5a642eb81ce0ffc0eb801b05ba03f4b5f94fb05d6159439e93132762154e1d0839f26121b9c3b842eb97422c745a68f130ef20394902401b818e039c0eb835307fe1e34172806b01fa2934006c5b10f3e2bcc00d800d039e074c06c826e83af0ffc07380fd0d32) (q (ReplayFast.packedGroup 6 0x374c73482bd30ba006472886cf051a3972135c0c7000a2434484817508ea09ac18582ff15710c2e2b0895085ff031c002847502ea09ac4e08abd0ef22a6c55984a32da228cc441426b88ea031c0aa800518662a6c15c8e69057e0af4c2e85ff0032394412682771cb9031e0ba80c707124c4c0d9946931a603f49538e3d27165afca7c854b23660cfc471874301de48dca9995512d121d7c6d440c782ea06cca1581750712634c9898475036651a415e826b0796167c0a982ff080a0c2c252848102ea0e2498998d30b3e05e4257855f07124c4c0d9946931a6031c4968b0329020c7c39983cf00fa527ca5086490e064b84a919532818f031c28f9194894b2a9c55588fb15510f2e0d98175071211d4989946931a60af4135840521f20f1c2af84d702a200ec20f83cb0a9206aa202c47502ea0e2498998d30b3e101425284af95fa4fe457f44a582ea0e2498998d30b3e12942e68883110e208444084af16060c7cbf544af857205d41c4931327f222ccc8144a595964fe4566448195ce4fe45724405954e2aac5548a9d2faa4882135c59f013205541358727029a10144338e67118a463ca6f4475a0b205d2185cad912f22b6a17fc2ff095e1f9a17fcad709462b420c3c6732eed05d60028175157e0bfc1bc877b02f2167c0028871329e2aec3fe818685ff00140ba8abf21be2af2157c77b0b3e0bfa0bac175036603c4185802d0b3e0abc5838aad0ef205e41b893f917f663b45828a830e063792157c02d08e903c626882af0a9205a407842af81ee45fc157447589021adc2cf83790ef6208ccb888c11556234446b89b1229e467404c918f29921c0c23a4481a5022a82185c81702ea06cc016859f324625842408b0712622c14574830b0ab2488442e86b089032584c91802d090225840d98385230600b42cf877b06f2567c46888d70cb6453c8ce94c904d612942af919f2aa20c2a252cacb24422b32135c59f0b96026413584050a0d12065738c6915c911d68d2891688074b3436643458b6e3f6c2a0922c82eb00140ba8ab9157e167c1a288f1153649d446888d7229e467425285cd0ab22abc55d8403157a611c41a8ab08807001488e85d50e06496a1a2c175068a05bc0028ab9157e167c483915f0e82235c8ce84a50b9a15445578ab5308e5a74558816115650d160b7800502ea2afc2e48abd0eee26c455a83451672241a1a2c175000a2ae455f86b30b3e0d4c8af900d11ae1b34240919d235660ea0bac175124a257c0ba840310aa2ab415c834521b20afc7d5834f05362a621a2c0f705720dc42cf972108ea245c2e68883104209f41a24855955a0ae41b886cd15d21ad423acfbd203a40348cd98a1073e0d3c8538b48880705d44af817906f20ba48af877b25022a14468834f23fe100a0bac1b3230a05d4c9186cd12be393c1c2847516022b8c57e83790d6e1cc44b28ff1069e2a4a23ad1fb01c606cc727918532460e14a67859f15d22c1435a84a30ab2173c441888510aa196cb3e847524962b741f1809907962b3a4afc98312be24964928aa692bf260c2cf895f160e2ab40bc82b90ef24fe41b898ed32062fec5828703104e2a0c8ce83370b9a1dac33c891692bf260c940837912bd260e1c2992312c21b342cf898316022bf46348afe9307533c5838ae9160a128c4bcc559134a48824b0c38503660ccc1d7495f8b3e2aac5538aad22be451c46888d70132453c8ce90550fca173454f8703234a2a72492d2811601245e56792811539241e2cf800515762afc55c855925061292311d0bf04e912b631184ac894b173425248f18b3e001455c8a9b156a2afc2a8927506fe1cdc35988d72986467425a84a491d357a4afd86ea918f167ca3f8b0291832a844748a9e91670dc455446998b3e2c1454a83790d31227e556947f155106063698b3c813b02740c044f18cca13c2202c4fd0809212612f884891335b4c99f4837800a20da445d877177d0c36008830c90f7159c492486d8b96505a2c2c585158521ae00883b08e7702645e9467f8e7619fa42bc01126d118c6008908c8a0b6294a5b41adb22e06b21f4c01107d100360068504841f083c318484d8b92405a424cdab17d920fe39f925c907b0e1c4d5481180223fd2407d21f1d9d0aee30282ba9017112441e4633840a18ca3fac5ad2f5d1f9e24b8ae286970de41a547e38aa2291a3e6d633146d1296aaf84a48f772a34527909b16051ebe06984dd10d91e664a680051305074661480051695006e0e8801a88e726bc23984dd18f91e5e590800517b51e4e0fc820886cb594c1b282448eb35aa4a648b8101a22dca358d6a929922b740688ace8d33653c7d8465d980a299a30ed2830fdd169e398837912ca15bc438457591462ae2185c1b30615154e94185cc894b2ac42528aae8a632ee493f8b3e8a5706fc773450381da2b82275c59d22a112f627a8561260912963f785cf13b2128c8ec8ab288f715843b440e782f6039a229c011084911160088a48884b00145244417864645f210cc005148d060e0028a3c82bf063ccb6415d9dba404c10c8ef281cf0ddcc8240c78b4e14aa00dcec912c10046073815f0306159400882a9225100460c185650b86057c073801b26260e8484a857d0e7a4c2407e93b1001a0e7c3b8913923ce4e64be1872b0bfe1b2c23d854d02ba131c868847f099e) (ReplayFast.packedGroup 6 0x84c147453f939e29345278a3714a25c8c1c188d71b2e52920fcc1f92bf65b5c2f6873f30d21da2294cd3904063502291d06f09b216bc640451f854e29f225eca39096b0a845254069946e290c5208a450ae601a2254c29f054228c224bd4d9147911c65a893f917450fc651c8a37149e11c41f88a3c88e32d4421ec37d134d0fc60b288bd23a90bfe2ac94a485db156c82542dd97fe031c59741ef8d6e07ba0b1cb0713d22b342388ae6811b03ec98d401f803e031c534801f002a058c9ac808d11262c0a0b1d27f160d023644190a327522aaa00fd4eb003e031c00a8a66803f007c00a94eb05b9007e93e801526b20bfa00ac01f0d620b7c39e80fd011a4f2400f801502c62b6c24b8ae682c7167c16f80fd2d7e007c989835b2f96502455590a311061fcc8e0873d002a031c2e782930a464ed417693cc811b007c16f931306b603f4b5f80150b3e5f2c57f8adb02c6502200fc2df002a0fc43bc826b01fa4c4c1ad96bf018e38ec00f8a5711ee477c3eb808d104d0fc6135931306b615841f8870324b20c641cf89a687e31f948c88851117d0b7e1f8927f05be2c1a1f8c6b105bf0b7c00a83f124fe456c55643f1a4fe1de40bc826b0ac2167c2dd83f1291e44bc38187e512424644464851f0aae467443c8c67087a174a1f8d27f160249bc56e42df802a031c00f8be504d61584063948f225e1c0c3f288c9011b467452e84a914b5007e063870d14b9005616f801f0aa600541f880fd2d7e09ac2cf9119028a43e4046814725e230c20c4cea305923a9200ac26b0aa60b7c063927f03120054583418985be49fc2a98529160d02369788c6a803f023400f874f018e154c53487bb11262c1c44190a3284e038c076980f15cd02362a982df003e1564c2a888321464ea4443884711022214895817907e2171c13585b30b3e2bfc55589e9070e03f49ae808d0312051405790f9159a193425a926127a60c64195853f2d8e2a0440797ab0979154e16f801f0ab241f4c2a43f1803e0b7c93f94eb160d0b7e00f80c729d629a200fc0c704d6154c2e68015003e2c0c0bc826b09fe03f4b5f82df0aae615444190a30f51007e063826b0aa6173453380158e7a49a407e93c92d7e3d5c35e873d239a171c2d986e5002a007c05c817321f20fc440146e59eae15841b195350dc917362a985291606174413584ff06ee167c57e907b0b9a2b2a2e8c0c714cd14a6135931306b603f4b5f859f02f217442948aff15565f2c8f699bd2146051444190f90b9a2b32294c4ff0a520514c138703205a30622e8c26b26260d6c07e96bf018e167c34c86b10ef213fc52d8a570b9a20a48ef45538aa6174458285530ba2031c93f8a668ba3174493f80c714d209ac063859f106a13fc48b8a570aae55c241ac26b0ac2031c2cf948f225e1c0c3f288c9233a23f452d4553906a2c1441a927f018e09ac2cf8bf109fe154a41ac8350ba32c1c13584ff159e155c2e889b9232120d693f80c721be29a21e4c3c7234a21ec26b871707911fbe54a88c315311f9e53590e914ad1ea68f68aa885272b341498ada8ebf4a0450346b1818e29a216ac2d51c45154e5f7855317bd1a660638a648cb717ec30086c9091112a625492868c3b65acb0c888e8beb139c09a45d598f628b22c8cc7304e9154601190eb1ed506be0d78c132039152eac28ed4855f00f4bda42ada1ce1652146c73f25a1031e156828d055e0cf444580c70b961642156c0c7051a00144ec82af055a172c0e28005153605e488d82b92e6a2ad45588561138216cc1a98c031da10abe15685cb018e0a34c7d42ad851a001455f82ad246a2aea156c2ad000a0a345e142ad8e82031c146816f000a1724484890d13b22afc0bc911b2e6a2ad45588561055e0ab455e42af851a00142e580c722362ad44ec81792e6a2ac42d981c5055e13fc1ad8aaf28d22272283cd310222361a25ec91d0d9512be29e87432205129602180d889030e4487398991d5a543223ad05f0585092eab7824b1b5d10163d49442879f1c0c889430b816e36da146c30b051a0e2498998d32a760f3ca758bd129be5daa1e7d15915510c569fc89d686174d6414642b782de0e142e4856106661d04cec84bd06290a36063859f051a0adc1858d65079e2ab4582855911262214443912b11023ec49ec8a990e0662d21e7c30b051a167c940889e86170adc146859f0b960c2c1e78b05112622148958fb107962a621e7c30b070a0adc146859f28fe1dec2fa869887970d3c017430b851a031c2cf89eb28fe279a15bc28d056e2c1c17fd4eb16090ade86f88c6851b09ac2e58561051a16d438e953327aa00bc1548c84851b09ac2b08179051a5cd417f8d910b660adc27f89170aae464494b85d0856f0adc58342ff82f20a34b9a826b0ac217241c2816f06661d04c8b831506160bfccec84bc861705e4b9a85610b3e1fbc30e8885160e2b748a785b33306463a17fcaff15ae16cc27f95351dfa2b22146c0c713d2437c4f5426ba23602620bac6bf0d762ec2063c0c7000a11d454d826b157624a455a93f9157a16d415c833d111605d407e8fa131421e7a135c17508ea031c0028909121a2a6c135828d13820c2c55e8ab90b3e00140bc877906e22fec8ef8a71104e4cb48ce983a851b05d413580f708ea031c0028c33156a05542a8800515360ae4a2c8abd2766))) (q (ReplayFast.packedGroup 6 0xe1c25a8f650952007c0338387096a2bdcb5d8edc896b00441d544a9887a3d940338c0f139e293c5248a372cbe2932240ca6f25022a0a21ec2ff08790c9600885c303da3f247a68cf1064a5b5c2b289e6887b057453d801f02ba28e21e5c01f16624fe4591415d80ce05721e1c06707610eb65ca8ba106cf2c74ae78ba280375bcc00d40c39802007c061433f8e66206a162cebb2c96377a10bc59b10e106be2f781df24cd056e57c8a63154a1c4c57b4069851e16fc03493f91bf501c64a6895312764fe44aa4069a9d62d3a033c06700a201a4cb283cb00ce0804034805132ca085a033c069035e172c00899650372019c4899967227a159498489110b02133c0ad8071004e28e2038d39b227a026460e807082b71cf49d88657212609c4136880d019e4872038ca4b1486293c52080711489019e1628a7f058a01a40d79965037200444888067005a056cb738a731abe29f43418eea80cf28e460e891132ca02640dc94fb26b20efc53a8a731502294c53797d102ca1ccc53e80672f3e29da162c069035e0b1419f935918390b16526833f26b2659404c83190aaa29441b3802d058a293a1b3ca511a3e292a0d7c1af0786009c1d641af87860eb40d780c704d610f41b384ba887b0d3cbdf4367875a0f0c21e83670ba110f603481af075a0f0c135802d069e0c6421e8481160110f632785590b6a615444388812e8e1c0c9088145234e0d0c2af90c90d0639f21e1c3ad078609ac53d83ad078609ac0d78069005a0a8457a43c3835e270438643ad947201a40d7802d096906c600f8af8835f06bc0d88373803e009a1acc37106ee2f120d8d35906b20cfa0d7c1af06e60ccc72a83190362294451e837523860ae446991c111210dce0d7833306320dcc29f8a4e86e706bc1acd313073e00ba0d7c06906320cfc1ac81b3070a648c0b7918526b20dcc5d18b9507862e243bd83792ba22df43d781ae86e729242ac837316622e945c5873106f248cc403864f16fe1ebc5ce43738b3a15640a9816f303253a4464872f0e6246749078b8d0eb24aa21acc35917422e5458e859d0e1a508c5d14359949253ac5274069875a172c25480690ea20d64171802686b30eb421e8069875a12a460e806906b24d645374359875a0044170835900a21d442ae852905c665643d182bf05723e8c1ba837314d514a61d68359087b01449778751066e12a42e58529004d0d661d68069087a004418c8359150510f61d694fb002201a418c843d14a512a62548331147a0eb425480510aba1d4419883190b0a0b8ccac85cc8b0b0eb425480510ea20cc419b80112a6e0ae41b88fa28a5315742d695510a3613d400885c329f603f43df87c1095e4d44c5d8595210a16148fc845703be09d2254c06914710eb603483ad0952183c1a786b1066214a451e46b1895214a4bc78b228c1f007c0d844a994f60cc455243ad89520d3c1d686b1069e0b8413580c70b6a1ce40de83971ed90eb61d684a9069e5a4c0348a49069e1e84381831914720cdc0288a4d0b6a1c8447a85590e7265d452887752a6225dc330932a895301a40d8801f0c1e0cdc57b8af90e160ae42548af88c1f06c400f8a7a89530dc430743ad80d20eb4254834f0a521ac60138ecb1dc514a6063909089772a0c93f8a528953273cbc78a3906320cdc0288a4d1492292c51e85590e6612ec7b18a3731a629441ba93cf0ef6233450887030b3629048d28d90875b01a410bc1b1003e29ec57c8337066216ac0bc8af71dca2a920d8d78f149e28e45248a3d27f2517a034c069069e0c6425481b1066614a4bdf809902aa085c89e83a3036e173419983ad029a1f9c1bd8e788b9b29443728a3d31a228da10bc069069e06c4bdf85290952085c13580268a5301a40d8834f04021e843b287670ec2127437586950d9e499c004921c842f01a40d88529066612a410b8a508a530d3cbdf8098842f29244e78a3d1496166472b41b18362085c2548c1c89031cc42cf88c31f3e1a621d6c9eb05622c02176c0c7004d085e5268201067e01a40d885cd09520c6410b8631251a1dd45288a3714820dec17641b180d20d3c100833f075a0e140b785c90f4254bc24e848103610eb60de8201067e01a41a783ad05ee1e841008ebb2f92082c4f78d30895301a47658529138244f4358821704d612a2358c34f2d262bccc5a42ff80223b8a034c2ff00d2307417f86b10aca0ccc008820129f64c4c39e80fd33260e8c3de9309242e34d410086cf001249ac78746b180d214a460e82fe8b9b00443584529a6b214a229fca51146e1ea451e41f994a228dc9838a3c80d301a417f853f0aca0ccc00885c3040207e43dd83a30b9a35323ddc5652736085c455939f149e1de45288a3d14862f64522406985fe14fca7d9313074645949cd80990af25e7c9cf80688f531cdc577470da6b20cfa034c069139d1b961bd8375161914fe17f80110a524d6429f86b1870a271229fc3190a7d17361b8837916a116ee8ad8a6285ff16ec2e682ff26b2009a2e6c5bb14920bfe00f833306324d6414f8a0506f20bfa2ddc5bb005e0e7c2e68201004e03f4b92829f315228622e6c29f13f916ee00f85528ae7280c4f687131401154e14f89ce85ff280c50282ff140114a6100833e851f2c645cb8b4b0e262e5210bc2a1042d04d603e812d026a132cb0642138a52) (q (ReplayFast.packedGroup 6 0x1494b7241b1806e090c25a81ff036e4b5428d81b1053e51bc541451b8b6227444f589d32c661cc445788ad2bb221a43ad89da8977009c52444b584860c3e187803700ce0e14c8442b7aaaa547c13a424383fe090c15b84b5036e295a25ac2b708fe0c3a254c9f3018e286223fca3d018e2a92192cafb018e294215bc32508fe00dc0ff81b7056d11fe0ff81bd08fe2bdc0638a4c88ff07fc0de8325006e0d3c03399090f420d6c23f8703018e29449a3942e88ff2bec9408a4888132bd40638a4a87a3278c1d5c0c7139d0c9601b87810c620c921cbc2a714c90c960ff803731a606f2121c18f006e019c12180370f0218c40c7830f837a07fa15bc06704870e5cc8441ffa08200da0fad50d049906c64e8829f14a5064e1bf84b882c72a942dd8af8829f164c08681111ae102e62219644814731e46418c76806f028c0338325017221ac0db814f006e058cced935913d212a458341638146019c43581b7006e29a4051801100ce0ea41ad814f006e05dcbe581930fe247fc89580a30022019c05c83a906b6053c01b8aab249e49dc04c84b5160d02e603380a302c60eac01b8a69029e05dc03383250146058c00880371606560404c85ad07524bbc9ac80b903e9058e051803700ce058c00883b1036e29a20b1caab028e2c0a0a7c037149d02e68fb84cd02c5028e01b81b1149d013600f8a4e806f019c192803703fe01342d6855d09ea00441d4814f28da13c4cf8867f0e8265ec5f58771048602e49a890af0a26182415b80a303ba08841e842b78e82170c86b842f0612119c02083d08487019c0a78037009a15740ff87410ee22fac192997b0cfe67c427892ef00220ea4b0b86592d9e182418780112d9e585c3a085ad0aba13d42e1806721ae34fc22a830904e2090c34b884b07a1053e01b804d25de0c940088067075207fc9ac83ab0b5a157427a85c303ea474c8fb81af099a10247d293512d8a1e2cc5d814e83eb157428d85ad2aa24bbc27a80110b8607d40ef81dd08fe4d44c3591b50976170c8378a1d056d11fe0ee92ef0aba13d43fa90fd0bf217fc3a286f92d5a23fca5e847f0b8641bc50e8309214107d600880a303ea398cb0b43ab802206dc1d544bba07a09c4257c52704990ade9bd96f7056d11fe23f84c72da90ade184823683eb16b42ae80a3056e4dec0fa8238809b07fc01b80110b96019c9ac804d07520d6c0aa84af28da15945f5872b0df603ea257c027097507fe01b801100ce0ec41d481b703fe12bc1cb84b5864a019c00883b133e216b42788565036e170c07e873d27324ec49ff93b50ee2566425a9617017225b225ad2ef0022196413844af80ce07fc01b8565095e00440aa83a906b603ea257c2bf31421bf43b644098022585c85f877c83ff00dc0338011076206dc1d48397006e0c9403380fd096a15742d692ef03fe12bc3fa96170f7a17c42fc85ff081220148e986e72b451026977855d0d962874263830fa17e028a0ffc5ad0aba13d407e8011064a019c1d881b70b864d4461c94d7317616540ff81af2f3e20148e98fa52d8a10da0ffd2ef09ea170c18793eb2d8a07fca5e8231182a08dc37b8408861f16b42ae84f50022170c87e96432a7e04ec2ca90e708aa0c3a25ac03700221c9c3a9809888ff16b42ae84f50022170c3fa90fd0bfe1be4070830f87d609c215bc011234a5b14933428f8cca60da07dc901134d028e008877c806f00dc14780a31eca0dca051c0a3006e007c14782b7003e0e2401340a3806e007c147832500ce06f415b8397295a03f439e83b127624ed44f1830f039e077c13484b5315a21cc3fd810101f611fca0687d508c613e433f85b90146121225ac76b0ee21c0c2a78561142e0262187c1bd1dba3ac416389c8856f4c4c013428f806e0dcc9ac803706e600dc192806701fa007c1478919056e06f41c494f90f8254ec3a18bb30e4a073c05c8e08856f0ebc1c4815a851f00dc00f8aa513c62bdcb248af50e160c7c04c83d5061e2b5432684ff158d00de2bc832500ce0a3c2e68675272e00dc0b78385291e0adcc8b90ad262a002c9d040379492019c19285790b9a4e5c381803714a2600c39a88be892f53ac5d1443d892e2932147ca4900ce0c942bc828f272e1c0c01b81bd075e0d6c8ae8a50851f292401b83ad096a597c2a94037806e0e2498985d0806f03f42bc9359064a019c14786750e7a13c40de96872792616c13182690202273c4398037146e03946eb82771ba90a3e21e828f0aa6597c2cb448196962c649838b98887b15cc4f943258e1a0c949ac8372864b147c192843d0ea206dc51c848100225e7c08089d31752382a28fc3250a3e274a3a8c3250e1a1d4419280c28ea3031c53d470d864a28e2372c76b1a7627bc76446b187424c4a307c80124cd174652785cd949216fea758a4c8aa72c6458f94eb16390c96192829f0aa51616aab83591545154e00889e3003e273a29fc0671f9114a6a3a93e4864b0a7c29485cb0aa6009c192843d0a5206dc1c3947113a10c962948067053e0c944eb428d8ace0a32296d6330fb514a62a98529018e0a7c4f14529837a10f225dc9cf149e294451b8bdd149912a657f852d14d110f621e801f0952009a21ec06710d610f21d5c385075512d64f68a0313fa573c502443d895210f40338a511492293c2ce94232d0a28da254c067087a) (ReplayFast.packedGroup 6 0x664038801b03b242d450d97bb068612ea038d2d500e10766154801b03b229b45a08b0b167e0dec0f8832b268e64349b782cf1d4907661548edd1d6207641638b33321a2c220ccc15d0552006c1359839014e30d476e41638f1a057600d835702b7172c01741038eee238206ecaf101b903c697984dd2f6e1bcc33694208187040470f407b803628ea03bc6250205019e2ab8a40806f29a4be58292803701dc01b801b005a07b457c807b003600dc0d980f100ce38f403b81ed02ba292423f8afb15c21adc411407b80ee07b45248779004e07b403b8a4914c600dc00d802d26b203f41ac8aa502b64ec48ef86c1104e140c3fb819880ef00dc00d802d003e293c03d801b00ee058ccec856102ba030c01b802d003e12ea0b1c0c300ee019c01b801b00f619d42b5802d09e2007c0fc81b301e20ec40a9968704c609a423b86eb0da21a4c9928121031a58ba061c067006e006c016801f1c7a28dc01b801b00ce01dc03d9359272e4c4c1ad8703005a007c2ce94a3147901ee00d8037005a007c2df407783ee01dc9ac802703ee01ea03bc1f703da29ec0fb8037003607b40168af903ee019c01b801b018607b403b81b31c7a03c447486e50ce611cc0b181f7004d058e5a58b99170a2dacce68b7880ef01dc0fb802700f707b4524407783ee019c06181ed1eae1cf41ac95e900ee01ec104820d3142058a104cb2b1e7e2d2a0fbc01b006e00b400f803700ce0824cd783851472083401b801b041206cc03383b1335e0e140fb4209806e006c0168a4f0b3a030c15787410412019c03b8a370a5a2942157ca39041a00dc00d802d00ce082451c81f707e1082601b801b005a007c527801b00ce00dc0618f571c7a00b441e93cd2bd2007c39e80770412083618e8a3c8413006c0338037005a007c0b198a11e7e28f2061c209041a009c061420d841207b401b801b005a019c71e883d02b508260618037003600b400f40c3818607b601b8067037221aa061c0c31491058e7a382030416083478e8d49315a3f82061c03700ce058c5eb8037003600b40618a4f092e0d9c0f6934282c700dc00d802d0186293c21e8470818700dc00d802d00ce38f441e80c302c614fc0fbc20904c63ddc47482771e9107b61bc94ee82c70c741958b4c8037006c1a7802f006e019c4224071b07212ea034c0c717c901362cf949d1602448c567401b809a006c0138069009b013400d8070809b01340aec03700ce611209ac0d30b660f22038c01f0a350136026801b004e0134034c44502c5013602680c7149e01340638a3d003600dc02680c727f229343bc859d03660dc4038806907d25e44996846e80e301340638371057201a48e18a3911a607b418e939080d3058c00d8011064a0136026801b02c600440138480809b006c00f81f88037006c0b1801115f2013400dd35902c603f4008806700361cf498994f906b601a49da8071149201ee2d5817900ee63b455240778e061c442844071803e28f42ce8a37075a05ec04c83cf31d901a60b1801b01fa1cf4a7c93b10d6200dc03393cd2bd21b9489c8793219a218409a98aa8037058c008803700ce006c03481b3071251a403d815100e2007ca3482bd00ee247c9544071871200dc0d99469057a019c038948100ef073cb868e0880d3058c008815b02c60044034401b82c603f4008803700ce05740d9838903ee01dc4b1801b290229ec1d083a9007a34ea03bc389006e06cc0fb816301fa0044033801f05ba0dcc1d083a91a7601dc01e8089002e4aa203bd46900ee01f4157801d25510ea62f294a90c6e1f121d0c03700ce3b24b7d94810012033cb71826e8037073c00d42dd87960b721b9c1cf2de63b2449b415d82c60044061815d0742161400f84bc82bb058c008815d0185082610495df19ed058e01b806732c2149c1b984b5006e019c1d483870a9e0f0c0dc81628a9f007c293c037078606e4524851b149e019c1d4838728d628f225dc4bb0131146e28d859d149d146e51b942314a112ee8288a510f9a220a25ac2df004d12762cf9180833305dc0cc446f94a2292c5278a4308de29121f4ca4b147a25ac52043ad949649e45204373806e019c1d881b9093a0fa41b983ac893b0fa41b98a4f006e019c1d881b929d612ea1f4c03700ce0ec40dc935902c601a600f8068872f199411b430f8e7e2a3a181c5b72d265472121c0e501d22c520ffcebd10ad03ee2da951c8163256413589c2806f02c41878565006e090c5f585b1266e0d3c03380fb2d2666dc266815307d103ee01b80b1069e019c1d4835b061e090cc1c81550aca2fac96a81ff036e16c42e1808d01f60754181921f107e5472187c30f04850c262c5858729764a52121c037069e02c403383a92f7e0d6c0aa87a1314203ea0d8c7a10dde024469e86f3176219d434a849c816307fc01b824325aa12d40db80b10612299c5268b05129203940bb99490ef622b43fc997d0a66236457e89a10f6206c457243098162279a0d8c6af321d02c601b834f03fe090c96a84b5036e019c1d481b1061202c42e0946f072d0c262e18631251a5a4c0d787a10b161e0c394855d33e25d3c8e9830907d231b43308236816300dc12184b503fe06dc2d892d513a227ac0bd87310162277c43489db0a36192432689e50a3f1334379451b806e12d412192d513d607fc0db89d103e2))))) (q (q (q (ReplayFast.packedGroup 6 0xb5400d81c900b102364a284f31b0d01ce16a829300e6006c02c8c09011a26fc4a689a30d4602ec6e1408d802e0ed40088df303ed01ce00f88f4806f67c400bc0170122001430280370be6023439185fb048a254c039867b1e2a40da039c017006e02c4b208198802f024400280b103fa251405c81530162133424486af03fa5e7c0538091000a00dc0078021003a005c4a98941128a25640c58072814f035c048c08d014e262400d8059016200440a9800f01b6133c71081b9012212242d7933b269e663206dc08d014e262400d80b10022054c1dc83b7029a13340fe8dcf01b607b20a6c0a7011a262400d80b1253a25a40a640a7814e00dc2ee87091255029e05880110c0a00dc2f9808d014d062e9aa88652a7102e60a980b1099a024421c83b52e725574ad040b1811a00dc0a983b90162062c0fd80b91312261c4c0897f0e123d0c4bd824703b60642123c08d016202e44c48037130e260438481fb12fe18142f98723237e261205cc005011a255413081fb031602e494f8ad28173098400280b9048a062c12385590912124c2e78885229e5d6205cc99302a61b0404680370d5e0984002818b048e18142f98723076a09144ac902929820db405c40d7800a035a130c0371255091e04685990b3a26da0fdc43903f609140c580b1011a00dc0028d7d13121c244c34245811a00dc0078021003a005c4aa89530e1201ca0fdc0370162023430285f30e460d4c807418b81621e620a6c605006e17cc0468723136a40ea058c0b111e9035e04689548163006c02c808d04d626fc01b89bd11b6026430285f30e46003c010815903d6492c0a688671c86062c46282610f21029e391900e811b00dc04680a7000a02c44de826b130d02c60538005011a02c412380d70f32256c4c6889302ee220c8518e4b2d025d844c282ab01c607ea06bc0a7011a091c00d805904d60914016865b137600dc0a985fb0be6131426589a3181219ec5e386a1017636fa053c08d0162091c01b800f0042007400b895912a601cc49a894d01ae006c02c80a7292224ea06bd5a911be00dc4a9893d00ea45ac357848902461142046c24701ae4bb4058808c8493256c002893481af16c412480b1848e0b5404c82730162205c176801b001e007406b894d00e224ec46f82af250a5102157c3b50772124c2588787128909ce16a801b00b2003c010801d002e06dc139427186b61efc3a49056848f180416a801b055e091c60482708493054c266914b25b60b5201bc0370036007430082dd1812092216ec03705270b740a983b5098a0244231811b05250abe2db875c8323263449e8989018e49f44ad4037932a0b7401b891305a900de16e92a71266247c15782dd254e205ccfd88f911ea2434038838304d649f40168191006d0b7612282d5921a0abe00288f48557237c00288e6848b007400d8245001e035c13842938036016400b8021003a003c139d6072b11092612482718036092e02c800f0be607ac6c6420d80360d5a0fcc0fd0e0107de300801d0492051a0f6c1c904e201620eccb770ba506664c7801b00b20a6414d88ea828f09cc6c58058820b0c6c15c82e7229901b61ae82b9073a20b44198821233a07dc9514069b18e3ac202cc05914760014543826b00da005416f851900e2031c8cd806927aa21dc1cf927f1031005613589c10029016654881991476172c01381d914760014543806d028e4bbc22a83d332ca45942d684f50aca170c39e935926264bcc07e87bd074616543b8830f30d604148158059046107660368a3b000a2a1c0a392ef22ca16b427a856503324bcc0ec80fd0e7a5afc88f9413074622643b886550209076660e8a3a83330b9451d86c7028f004451d8005041901b651d824b004e051c51d819903b2001454b83e10e4e01b477c4199849606640a38a3b000a2a1c0f68c1f0e262a5a0a3c199049628ec0028a870f1a0b9460f81f925aa051c60341f98496009c51d4199849628ec01381991476001454380fd03f25afc5d741f9849628ec0028a8729f607b69ac8c068333092c51d8005150e009c0cc81f9183d066651d824b125206640f6424b9476001454380c704d601c454a824b175e0c7c14982ab25022eea155cbaf000a2a1c17182b9116e0e7c7d0857104ee22d47bb4293947600145438071018e2ebc9fc8a96849728ec0028a8700e22a1451d8e5b152908361f08ee283f353ec5dc41ed83da2ed20fbc56f0ada0d220f8ce0b03463fd20f6ca3b018e2a420ccc19903b307640f68a8732ca27520ecc1d914aa07b4c1f8a8683db001451d41d99476359c172419981322a1c0028b3a82c7310c0028b7882bb628c81a86e32061056e96f824c80f70b54715407182c601c4198807b1502006c14a8a9680f701c4199801b25aa029c03d80c70b3e07b203dc07b014f01c419880a702b6292c1558a3882b700b465440a784d616d400d8ec1014e092a038c15d25aa056c0cc807104d660e40ec802d03e249fc32e41f185362c020ecc19902b6029c0f8407182ba4b5452881990b4e056c0ae80711499066600d8a3b0036057496a8a9902b6057413598390b3e006c96a960b10e207620adc15d02b60e14202415b82ba4b542e5815b064a056c0b78385018e006c3e1837906ca3e120adc19902b507c62e5909083db1fbc52a41d98a62308a0ccc15d25aa) (q (ReplayFast.packedGroup 6 0x15675984dd00aa000415d85b720da117c21785032fc207ac2f686250da2017a099c00501e3031c55b4055800213740e780f10366045c098813300aa137400081cf03ce06a4202893e81e30a44b4780f08197032c0bf981480ab01541bd41e789ba04c406581e6852300041e580cb06ae0bf414843cb89ba0004097846f0de10aee021803d025d079e08b895681e30d54ab7400181e216cc0f385b706ae000408d97b703da101423484511e11000626e80f10b6e079c1ab86ef08a200020f3c0f10b6612c4234911704e503c607881e704e7432425841e781e209cc00584dd03ce1894379427389ba073c079837b01de008c025846281e303bc07984dd039e03c4011804b04e503c60e784dd01e21bb43308625079610bc157822d04563c2475780ef01e6002c0f584b101a6149c23481a30812006c2c7887f0e320aec873888b05da1fac7b8827d1fa10d3633096fc81e3137469e84dd077e03c40ef80f7039e1b44379834d315a068c293440988e20fe600d8352879713742a88eb308bd0efe07780f30d261a44171c5c92402073c011837b05c50e066b882811b250b8e0258460841f18441fc820e8177369c6bd82d11b8d007e00f8a6507022c042ba94fb0811007e2ba83cb13ca0b8c00d8a4b003e0044cb281b9077e24445768ad70cd22b2405d83bd1b664f0c7fd401f94960b8c00f8af487970b8c57f85751eb2006a171c38116020f2c55388a31572006c171835b05723df21e5c38116024b542ba43a189f662fc23e83a087031eac12742b78e7e0b9c3d3424f9496093c1e4826b00e22a9c15b8b0107024acca488f4515fe497c57e42b78d320f22127c8a316ba0f2c1278bd524fe0f22127c8a316ba031c1e44021849e008202cc2b700b115ae307805886070c0c02c40f1849e03c20d8c1b100b104d609a8058835f06bc02c4553a5c601622a8c84300b1153e2c880588037006c02c453f8c460162298c24f1bdd01be127806e886310c402c40dd849e037204ec24f013914be12789748a5b093c9b1408b849e022a293c9af00b1003600680588a37093c4e64509849e3432281c24f16dd13ce127946289e3093c7d744bd849e57fa25dd5f700b112e612797ba896b093c89f44b1a25a016224bc24f143512261279420890345ec02c4473849e5342238d81300b10cce199805888df093cafa446d849e57f2228c24f269d113612794d2888b093c8d7443d849e4372202c24f21690fc612790b087d3093c45241dd83ba01620f5c24f03d509a6134805884cb099402c40d581aa0162131c26300b10336066805883cf093c0f341e3849e078a137c26f00b1077e0ef805886af093c1ab40c981920162067c0cf00b10f8600897be87a705bcbaf43cf9b5e09d613a805881a7034c02c43cb98c600145cf43c9804e292a1e1c49b097214bc96543b985722d2a1dbc7312a810c2603d90ad03110186030825f1cfe3fec2809008801f003c18440fb801e03ea1dac00f2a390c0e0078302826b003c09a43ad801e15420bac00f02e90ea6007891a8743003c226439f801e11b21c2c00f23410d8e007836286f7003c7394373801e2ec21b6c00f23790d9e0079108869b003c1a64365801e545a1acc00f0e0d0d3e00792508693003c9154343801e1f3a07ac00f01e90cce007966e8657003c8da4325801e4eba18ec00f26e50c3e00792a885ff003ca0642e7801e4a52172c00f22910b7e007913085bb003c8d842d5801e34da157c00f0c11008e0078022855706e417f429380365132139c00f17910086b00802084db006c497805884c305440aa804928f1096e0f2919b1691092e4a5831d064e2a6a124cbcf000a2c4a123c00f0a9a11340cf907e848b06fcacb407b80f609141698b36848b3b6c16c8ea48313091467d8188848b38a471582c71c4501ee03d8e36841b08341a941fd802200140fe8bf2840b3ed47ea41fd800a35f4a3b8ba683f7339466682c719b9028e00880a2809f487c42540298052081402741f784aa07dc164884883ef097c6ca41d39b3607dc16481d2833306640fd8f9b05a23f920fdc19905ae0b247dc41f79b4a094c7b441db855208320e9cd791cb1066674c8e65059639c20c9c00f029a657a0c8c73d0d5905360a680a7814e24220a9ceb11daa0b3c77c414d800a23ca06dcd471c3502c6136982500b1029e05880a701af006c12d8058817309dc78040b1841a029e00d87ac81231cdc0c9408d8bda553a039c00f01e64aa401182ef224901362c09510806f003c0e99460805b3ddc12a8fe68043078c02181ec803b42bcb6d86ff0f4d005e00d805906ea470c15c88d1047a629a007c8f5003a031c47c800f05aa007403882610ab23f7c482400f80e6005c1da8021028a0d0c381894f003a0b5403885b50eba003c02682608043005c03982d50b6a1d740168021126500b600e80c711f1008616a801d00e209842ac801b00b201cc0a983b5198e3f7c05780b3017623948d18972803b098400b80730b6a0b543ae803713861cc400d994700b1003e00b807304c2054cba7800f005a057c1db81530772003c906881700e600b4124400f80e64a6c0a980172e9e16d42e283b5001e007406c809100421e6c053824b00361e640e29263018e0232010c01700e60ed4007802133c5024604880a78c0200741264091801e0074039929b01b2) (ReplayFast.packedGroup 6 0x1c2407490031c0e068c07f87bf0d0a0132037c2fd01ce16bc8fb979f09b200440378ab3155e12840228f7a80df5e7ca7d80b314be03a403740b381ca01bebcf80e729f6040405984d90b5e47dc0088d6900de021a17ec0e703fe28fc52789cf00363d6407385af23ee5e7c26c801129f62c444f68b150202090c44a406580ca008a073c5af25b60bf451f81ff0b5e47dc96d91e300221364977823f05fa2af4bcf8ab314b203b40738377244e243a17ec0110b5e47dc26c92ef052e08fe2588469090101162d784d907e2117c11f809f008a264211fc3f1047d044e08982fd085a08fa089c51f02265d3c266925305fa0014ad08a4283ef0cb45264113822607da17ec1f707b20fa40fb84cd014a0bf4216950f31150fa608d80d308a259621ecc1f705fa029461d811b1e1a00141cc844c83ef07dc1f884cd2d1e12320fbd79f05fa145422583e507b2133428d81f70d5e4bbc1f4451ba89210c43674515899a11dc280c005053a28e2275c4cd03ed11364b38a3688971334873848a87d300145288a37149e29345208a471486419c22543d9899a5e7c9b281f70a761afc1ec42fdacae2ff2164c5d513e907de247848d0a7651420e9c0c71649045608a8d6d1ab900260fb82fd063211cc0048503089a0fa4c4181d283ef0b2417e85030c520fa40fb44c996be031c62d42c988e6002497d82fd0a06113412f8da7059235ea25dcd9f04aa370a251cc8d04be338208acd6d02290bf61a8847300120bf42818d9b074a563a23ec229333111e61b18ff288c3001423094eb149111860028825147a0a94525967f146e0e643c6835306be48ec52882a32646273c6fa8a468817125481143f986520c7c1dccc29018e2d0a1b0ca25018e27d21abc00506522932184c47932750bfe00881c484671e7c92085b50a350626092826e82e711f4008801b156e006c52c8173003e0c240c484611de63bd4a3b86d5156a3bdc38b871d05fe08ca184c01b147d0bfe0088ab70e0605342cf801f14b22af4a3b8ab50e3e0bfc55984a301da174c99888830a4a4eac2754233957e49f455e417382e609a4131801b0da6062423082010e9e08cccec8561124e055423e8c331c6638d47138d731c62112413d8a2306a63724690879d0f364274aac95b48467004400d8461029a0fe438a871d15e657041c982bf02aa38bc76987fd0592001414883b90e7645e43cb4173831208cc19a81730026006400586eb0de64c0c11a86cf04de12eca63935e82e7062411986eb0de61d843b3833508c2566c0b982350c825ac411983352b36118403441739e220d5c1b089f102e61534205837b2f0508ce0c48461047208cc78883088467062437586f3046600640058501222e522c26a84c901b256b413745018312006400593a1047211dc37586cf097506263b2846100360624857835327aa1312214c54b1db9062633c801b031205541a3957d06a506263b284610312098c110850108523b72280c9031c49131623e8c331c7111f60028291146d11c665a8cb10592325a230c011003606fa219c4330dba1b8481c4433a05e0a1636c903084f30a1413c8df688130ce433a833c880b278450f83bd14410f4e2e483d287eb0fd43088d9c82072d8c5b08b5516b6040c5ab43ef9e16397416c8f9487974b7437d8efb27e606aa16ec2dd0b290316018801b0c36140442087e1018a00146be8c5286f71714bbf40db81b63c5c1bd8fbe877f407c79782d91d190e5e4ae8eb086f70b6473443678b7a63e21b2d21f06c332ac64b82cd19610d5e6568c99059a32ca1a2c14d0df642b41578433317d0c7640782ae85230e6400280110546273c0af8a4d05220b8e152801e85230e641a9829108a605ec0a6988d06ce0014522851514810a461cc818f07260d84008852a84131e341a941a789c65e9a0bfc011037d04d60ef826e81a320dc8be409586b23dac011407780ee0d44b47956e80ef01dc2e5809506a600ba04ac07704e6025496b80fd018e42244b880cb12290256139838b00ee031c0e78095018e032c2e58a3f00da11fa065c837147d02562ac813500cd01de0bf835304e605fc07e80110002073c2e485b7012a478484480770e7a270496b8351057e59c4069924101a2032c1ab81a1033a0a448928209025e069c26b9695067211a40ee84670046162403283ef260108260e78344834f04bc26b846908ce162498086350c8234ec1cb8a7a81a309cc0bf80fd00ee0d44000809523c2422415f92d70e7a00440e780f301de06340d381a305224494011803d03ba034419c820910c234ec0028bf280ef09cc0bf80fd211202542db800100222bd4445833d00ee0b8c1df86cb0c6a3cea171c35101a61f4479d407784e605fc07e9089067a222c00881d1000202548f085b715ea172426b8077063a0d4406982632482032c314872909ea0d5c095837117ea0674980864105c50d5e0e78117025a0d161b289ee863b063409082e3846e207a0bfd3db005d025621684c5012a09cc2db8781068a05fc17141358fc604d45264273a7b609cc00082a5049d0aee30b90ee84e709cc15d82ed16b50aee0638273147d0a460e78155239a1c742b0996f001e1da2139c00100360a6c12741e7823a2e1a02ac5f7085e0c72000c4dd00020154069812f00be015413941b386da200a02fc22d0de5015602a8eb32f6d))) (q (ReplayFast.packedGroup 6 0x1a5405840b7816e4d140de80b7268a01c4008878901d615942c090950f12162c05b9399268a053403880110b8e1ee41d18159036d06f603880112762434443085ef041d06de107838d0c4a1c120acc5c70342083ca5d8625070903aec718861041d02de03893450cde198c0a6838501d6004405b81ec81d7424c36780a520e102de9a2814d0cf219bc3318385002226b40db80b080e3011400880710036244c075407180e2159400880b702b20554cec81bd000a214a0deca39053a28fa05bc0b700a101c60a6847900e1056639e84e5339e5f7499b40b7854602dc038801102b253ec4534159820e5e7c0ac877f0202004470541b7ae06345c9a24159820e0114008801b01d714c4cc481ec816f1cf48fb9177256e20142c0911f07460a8c00888a680e3011439e85ad28263e940a6836280a301c4075805113c6006c0ac89e9002a27ac3bb8017139e06dc1e480b70d665aac9cd88bf076e279a0dbc01b002e05644f4804513ba1a8c80540eb80a2278c00d815913d200544f58777036e273c4e881772fb60a6c4ee80450791014600a89eb02b227a43bb83ab13a20e0c24e89ce802b005420d89d929f60f4200ac0eb13a205644f4829705360a544ec801f13a601444f1801513ce21b40de83af06620c520dec15913d20e1c18a4015802a014602889e70e7a0cdc9ff415980e205644f581bd13ce50e400ac9e3002a273a0dec15913d603acc6989d125aa275c11e868a82b306f44e7815913a203ac93f89e3227a08620dec9cf02b21eac60e81bc843330144f341598f5603ac1d589e308362764c8589e700a2273c17483c881d7006c038c41b13b1005e03880110f5603ac0ac84a9002e1d5c16440eb80e203ac0bd927f128e27ca0acc75f13d901c603880eb0022106c4fa836124fe2822038c07101d700443d5802713f902b634a86ea8117162c2be86290115001e003804b09ea4eb42c484f909f615f467880111d66432400d8269333a0b0c0ac80ad043a071423840ad99e2001c759826319a609a42c484f5275a15f4cce801b0022071413b8cae80f306eca7a81be800f01e40758007007a02b4239847d09460e6412f8c8705ae323a056c079000e62b4056826319a6588c07583f3043102b600398ad09f213d42a185372c4202b2062d28b0ee102b60758292800f02b400d8006815b0ffc189400781d602b403c821b0022098c66980c501d602b429b85410846189403c83f309f213d460d87290cf207a4003830b04962cb41d3430babb6420210dc5370a82108c31281cf09f213d42be830b01d6086a189c5370a82108c31280eb09f213d425a86790e52086a185d8690e52198c1da421b89ea086c0dc4305837e13840dd40ad815a33c2149c4fb09f20b0c18240ad8a6e15042118625083e03ac03c801107fe006c13180ad03d2001c1d883128433006c27c84fb06a60b0c3c6821905260c2c346880a8763306c2c5857d0f3e0d4a189c0110a6e150421183f30a8615140e28107243e0e9c12595db06250e9e27a8c9d191a338466f8c33000a358a056c01b039e16342c484fb0a82077411081bf038a025409180ac8733128c65282d71a090c2e6438c8f05a2322a149cca51a0a0b4466c421999fe328c1688cd6818b322465e8cbb0892031203cc5410a6e01e4211862509120a4a045c7a530d101e62a08537315a1074093807933125a9c66981cf09ee09a413d8c9080f3073c27a84fb0a6e086426b84d306160e6402185030a5e122431280790046055c04f8cd3074e02640e2808a874f095467e43998b1215f423340c589ea322465d8cc1192e024c062430b8b1215f41498466860b327c67682d119a90a4e1348cf0843316242be845e8373026410c8ab4828f044414d802a81170d4465b4065860a1d32030c5450a8213ec0324051837200441d88061008a1d3c00d82ab33120114008805104d901860dc91e709021d3c00d801100c25af40588293074d0186022801b0022192ccc4830b028d014600d83990022022c2ee93ad00a212e4030408b8116006a240c01b092e022c028430b8b62006c0088508837306e400d80453312004418540b7b31202dc3348db288c31afc35d82de88a31b042688aea889b138c8b3444b8b36645202ac5ef00a9017639f805c841f3f64058402b8056083a0b6c16d1ed510c6297801a872b006c1ca442d823666b2205cd8d04dd07560ea86fb055d0d0e3c0814d068655b437d8bb281af1e0488f8af3069e1cf43b487a124b2035c177840887e316b439d43e98b5223ba1ecc63d0cad0dbe255824e869b0014522418f854600140c789ce865b0ef4205418f831e673c3d5801106be0e642d2418f8022063c20d8a130fa5063e20d86d706de063c00284e525de291c0228a430f560e64008832d251a5b9c52083bd07264042196c005148e4c8c52742fd8b5a0044b0b8eef2daa42fc6d7805883ff0d3436840ff99a609546754045a3a601142ae852281cf041c4858005179502ce0f684f3016101be55f8ab3155e1ddc3988d98808b01140ff806f000a1184527406f808a0014cfe8a4c808b039ccfe81ff008a2aec4f38b03003653ec7ac8a66808b039cbcf801100de27644ef801b29f6040402289d101da37c2037d9fd23a6136497782fd02ce039c29e94890b5e47dcbcf81ff002201bc00d843115662abc55e89990942) (q (ReplayFast.packedGroup 6 0x7ae20081e5941e001406383b906ea31720f1c35502e50056151801483bf1c6439082ae83331b8436f8ffe810705548d28082827704ec0cc4105820a32b20e9d2ff1141039e1af80e68287024c3468142836f046c06480cf073d06ae00880f0834f0a440028b212e922c720cec5591499065e3a0957d0ac21dbc864418983a6179a0b6c0c716b102560b783170a8e02540b680ef05a904ee12a8d74820b330c1678cb28047041413480ef01e605340ee802309f6077c1c59303034a068c3dc838901ee016435781070b9201dc106848513821e747838155224a0afc8f086d30cea4e5c0d38229027630cc74b8d291ca200ac7494151832e397209dc0051482292452288ed148504161c48351056903fe09d801101e20834c3781510022055c1ae80ff06ba04145234151802211fa09dc33d0022628423f8157141903c60788a3e810b13d4c0040418022006c03281b7215e0624032820d036e42bc0fd879b0f3a006c0a6801103a204ec02095cb208e0d64042820102aa055c27e85130a1e06740d594bb07e64172042c14d00ca04ecae5820d036e42bc0fd879d0f36411c02083590022006c0e8862102aa205404287190a26143c78f81e5297633dc10182af221a3d2209dc065036e006c13781e30276055440a84fd0a263c7c7a4966b1fae080c30f413b84de078c032820d036e42bc0fd82310076054401d98a50f361e7409d82ac83c7019410681b7215e004400d81d10c42053431d81e3040207ac27e87190a260abc0f28b9b02ae0fcc0d541eba99607d20f2c065041a06dc85781fb0f361e7400d84fd09ea02a40ab819c83c730e4aed41d1800a0bb406384c9270e07441fc8a0c836f083403281e52db61bfc79b879e82f705e40bd8b0e833b3c7c7f38fd70c3e10e4b358443207a099c7ee8f770dce04740ce41ab9e3e50747eb4189837e10a2032c0651691021688388150d0618e431b8ce521c50196310814d181a430437d879d0f360afc03285c722720c74b3d4065803600441228c0d1df61884860879d0df61ca490f82c3027e002c00c879b0b9212bc745826f010a06242af95670a2e52ec18892f521561bbc032884c83131a0434186351a7a115c0db80d8810b303431090c10f3a1bec15f8efb0b921ca490f82c3027e0064257826f0f363a2c005801303c6145c2af81ab031202120d5c5c90df60b0c09f921f0c421ca415f90c10f361e7477d814d046218ec180834908ea06ac767811b0689078e22c93111f02101c183823083c3185c22486a703a742ec00141cd808618940f5405bae1617d200bc017000a016a054d047015106de2e485950bee18e45448436815302a413741898b9200640a084af04de062428e419d84f609f4700416982d207820abc357147d051ec3b8b5f063e2d0a07fcb9522fa03fa0a1c0310c2e112485e407b802206fc03d40ff9722001462a406b808e583c23d81568013533400484bb01fe3714b388db68013097c129900b1f22002481d8143008e6184035414384be402c7599027001240ec1298f9103d6078c2f88625310a40cc7dd82cb1fce11f410e8d61028e3d6a07fd4cd0976370c36c86891b6e00247598dc71b7618541d98143040203fc0f585f10c4a62146e08da70c5e073416586f51b5a21f42f582290e1e20e41438d1281ff011c07f414383c612e407fd8610175028e3ce879b21ce28ba04cc09901461c44387826b1741039e1bc8abe818b170cb0140a98152427a00bc017140902de85b888c81671e7c1e982e6815723748b740a5800a1ff2050c5b10aca004414783b4813f19ec0228fa4813b039c028408d8e8215943b8407183a62fca035cfbb05a23a6a02dc017145901662b2873d016e027c059809d0b5a16bc9d681590b024ec41ec911f0afa023402c80710022171c05081ed2126016c83b806b000a02ac0528a2a816762b406240ab822a175c43940a5800a27ec51084050d3a3fea035c07100b20234035405b890e029402d40a1813a16bc02c809f0086036404d8011146a34d204fc09d0b0202849d8409d802202740de8011013a02c41e7809f27621e24126409d9eae159439e80b30bb642540468059015602741bd40ab8aca02dc008807100b2056405980ff015607b431485c723c21cac07e83ea815702ac113931281ff02dc31480b3212a05640468059029a01c400885c701fe07b434a91e10d961cac31f81b3013b027498940ff8aca176c84a80590b8e115c98980fd0b2a06740dd40b3816e0044045833b014300440de409d834206ea046c01b029a159429894fb00b202dc39e80110b8e09b40f680ff016618a424084313312027405087710cca16bc16e405980b20aac04640598aca41e400885c70b5a4bbc97b81b7099e03f418682fd03da4ec402c86950a0902360388159016e050c0da9657212a16049d891e1011a1caa0dec0eb041d06de2b290950252176a0a1c56500e2056405b814d0e7a004498981b7099e176c2bf85810b065cc49d886c50d8605541c6820f262a06f40f680430a060324011832b028506f610787e9175a543cb47812f091615ac2a48be2836f03f40db800514b200142b29079043206f4558421980e2007a0dec177000a1cf48228ab2836f01c431641598022204a05bd399268a053400880b7045619943388335070a03ac19291ad057a006436780b081d7) (ReplayFast.packedGroup 6 0x2fc37d93f31b72019c6cf833905e20a2a035c0670815018e033806a8077019c031803b017e0d04035c01b08fa363201dc06300d60cf405b808321e204e40aa803b022e233c08c825705f65a749bd40b7824a0bfa041c06300d60d041118067277605fc162406b80ce006c1d2847d04a1018e033824b00c6006c19b99991b1a020c222406384963dcc01d80b700c643c461c8155009204e42b0873d0ed21534206819080c7000c12580bf06721d0478c966d1b1e62b4031801300d502fe0338229081502de2e3804880e30bc44d4403380ce3f9c7bb81431fad000e00180af00ce363400180af00ce09ba001c0af007a62b4004811f03d25a8c864860b016e01c40908107017e000c01995a0817f041c0499033204e02fc8178033825600ca090c0af0012006c17f80b7315a02bc01e8009023e43240f4860b00e200ca001c68d00061f743f090b70f961a9c0ce81fa80673bd47798eed0d1a1b7c0188449006501c605b803d023e07a403885ed2bc2113a038c071015e00240d94071816e00f408f81e90c164324b5180af001262b4083812100e256840fd812b096501c60028093003600440fd803101821f743f090b70f960f041e284fd033a40cc328807103f9067634686df218e40da090c0af315a002400d811f219200140ce812b02423bb20cec6f308c656846224121820e02dc01e811f03d2182c2f690c9015e00240188121089256840958ef48243024c06087e10f9609dcaf082411eb502de01e811f03d217b486496a3015e002400d98ad00ce3e347c881ad1f2a3e1c36f819d03a202dc00281c1024237dc14096291e790706033801106c2070476641d180ce00f408f810702165b0c6fb40b7800606243ee8711016d06760338f8d1f221b7c7c3801b015e3e2c379846311360fd208fc0af0012019c10f819d1e7a0a046fb8ecd023e06ce00d82fe835b019c7c88439088e11247c585e91f0d067613b8253043e019c13d8d4b1bda3aec00d80110346047c0e0413584ee3d42051c229040d01ee57a80c716b9019e1ff820d0036004403d819d0f02416409a806727620cf40e880fe80cf0ffc106807b033a416409a85c904c61b3c9a880670146036a0cec3ff0036012403d801105da055c0d681a70c9229240ce8a4d246629420d6c07b05da294403d83ff003601241768157035a1fac357916132e106b61ff801b05da1fac024823b002213245b18b5b0ab24d3446888d723fe4674bc3834a834f1bac0d5824e80f70ffc106801b002206fc03d935102aa62ec27a85b5034e0e4c65c84ae834f08342da81ac80f700441ff801b041a06fc1318365036604d40d3804902d2171c9d982ef014601ea0d3c01107fe006c0df82632b2e06cc09a801107fe006c10682ef05ea47c40d395bf0a5504d61ff82630036628409a833d04b506ce1ff801b002206fc1318068835b171c25786cf0675017602e8b48835762f481a86d92065064e018888d217202f20c8c22f011105ce00d90cd039a391a0b4d313009104d600d804901fa4ec41068695138209340aa8019057a036a082cda71b1e0b346bd406799b6332c1668ca680bb0bbc06d4049829a011c2e481730ac208349ea85190e3a16d43cf81690f0601243a0833508f60b941224049808e05cc2b0820d0a321c74130804920be0d6c2da879f0f061e143ba93d5063255f40d5800504ce064c1e6872f08a6019c8b1806d16a101260b9820d0a3201749a881ad207a158438e8261008e04d4a34957d009216d40b484f5029a0e3c0c883a1317e041495d87d4835b05cc2b0820d0a321c74130804700ba04d4a3485b502d230e49ea84f50b9203dc1c78191066a490c1224135841a16d438e83510f3e1e0c3c285612a6a14640b493d50b92068c21681ad31320ce409a826680bb05cc023820d239a16cc2b084f50b92053428c871d02d249043c282e7001e06cc322863f00b905ce023801105da06ac0f1817306320cd45248a4714a21ed423f417383c600440aa81731c72071402382ed1cee032ccbd8a49148e290445d931f166a09cc52141e3835605cc02382ed02aa078c61b8e7683c706ac02382ed03c60a7459441e3808e0bb40088a490632011c176917d053a5be20d5c1ab008d05ce00881e3038a30cc02382ed1492291c5288173147245e45238011149230cc06582d732f629047a182a514863abc12741e39866011c1768155002229245238a5120a2220c8b981731472078c18c83512b2e098c1af8ecd04fa65c20f1c0111dba45f419a836908fd05ce1939178808f00440df804702aa1312023c26b02e6011c28c820c82e700440df81730a32078c1cb4173802206fc75882010ac213f411e8eed2afa0d540b9861f1dea054c22490f31b0d011e00881bf2116011c09e8ed504da11cc0b9426d9df20b2c76e8335043a3aec13f975a84d700440df820d0ac21c742da957d2a6a43240a9408d80220cd404694b10141023619a808c84cf05341b68192831f00140c78a50815b02b40f6425f97c22a9a125cd0b041909160aa84f50ac255f438e8769009212b2082c741029a05549a884f50ac255f438e85b500921da4a9a81050f3e1edc19594bb05cd08f628985112a6a054a118c5bd2e7a10acb8a42278582102a10dcf0105b23d7210ccdc30dbe3702101cf910dbe3e320fdd0270dbe40920fac2771eb5)))) (q (q (ReplayFast.packedGroup 6 0x10401890bf0da6011c07781a300e500b61ff802b04d2009400d8017000605340b4833d0682416410e81dd04560bb4139830f008200c485f86d30de6048c023402b8052051401283ff0036005c001814d00d6033c0168035224a0ccc0158169067a0d040f98094805700a40a2803507fe00ac0a680db005a006c106803905ee0e3c579833c807300a40a28035002e00941ff806b029a449419980f303ae019c13d82811e7900d6016801707fe01ac0678029028a0094033814d006a0fbc01c830f2ad209dc10d4039802e0ffc012802b00d600b401a8029028a006c8f9840920b2017417687eb077d00d60a683cb1fde3bec0db402d804a005c1ff802b00d603240a680cf06b200a40a2801b00ce30345a48efb314241640248065044e47cc0d4402b804a0ffc00d8011026600ac00b83ff00d6032406980cf00520514012801b0006053401a9059049e055c01c8341005a0bc40f99125066500d601583ff0036051c19e8038805700a41ff801b041a0b8c3fe4029804a0ffc00d80670052012439e80fd20b21ef410689c102aa397413d8dd3031a0542014c03b004a00d482c816f07fe006c00b8003029a0d04015806b019e034c0648029049e00b417b81f3061e046c16a402d82de08d40168b9b00b64404219405b829a0044094811d09ce045c07a402d829a0eb4333817d005a079c219402d8d9a1b2434991aa8053005c1ff806b01a6033c10080250006445c02d823503961b4c17083ff002e041c0018067005a3e446a28f0b1f0e3cf430b80290c660fdc7c986e71f1500b609a802d03e9016e0b78067029a0bdc0f98225044e0b52016c6170d1a0ffc00d802d04121a92016c8a10ffe071c05c402b87fe006c01d8341004a00d482c802d002e041c0018269043a0774b078273008242fc01886d30de6011c0918e39041a05543c684fd00b6018c0308d131b8236ec0158d9280c73584813903300563d6a030c09307fe005c08381930269016e1ff8017020e019c7c8805b1b3d011e1ff8017020e019c1c0820d0f1a011c7c8805b9f0e11240c4404784ee09ec6f64031804a416400b827300060ffc00d834104d20774b078067043a010485f85c9020e0534008824f040606ac10c81fb00b61b3404983b3006203dcaa280f5017a04bc030813720be1f743ec87e133aa0c2417d82ef216e1f2c12391250ad2143c0ce8d61012e3872020d117049e06ac36680f7303500ee012803520b200b41ff801b002e041c033814d02ae3f9c7bb8ce31cee055427e803904d209cc6d6809303263f5c106862b0a221dcc28680b3217d00e600b80671eee0ffc001827b1c06006c0358041023a08e41138f3b0fbd00d601683ff0036051c01c802507fe006c00881e5006a19f201cc02d07fe006c07f8024806b006c19e402d87fe006c002801101e200961ff801b005a0014012402d87fe006c51b8291004b0d4c1ff801b002200940df80470ffa38e4125986f02a900961ff801b005a17f41ff801b005a00d4012402d800a0ffc00d8a59005a0ffc00d80358022057c00b402d87fe001400d8aba804b2c741488b5e802f005c0ed82ff002f019c766802d1b0e005c129801a802f08340168d87000634c41a880171bbe04240284017800634c40338ecd005a361c01a8111002e3c9c0018d3102223bd43c6802500ce3b340088039087211242238eed1de24eb4276834330dd00e6346809301821f843e582770d563aec30686db1de500d6035802d805a00d4016801b0552020c28180dd02e6026405140358036019cac4402d80ce00440e2802d006a5624134403580ce3b3400883972b2e01a437d83cb27e614ac0b48071067900b600881c500064d440aa90f30a5a40f427e826908725dd475881530c3e144c77640038076018c001802d006a02dc8798428806b00b4001803b006a0494acb4035806a018c05d4035805a00ec6068b490006019c01a8f7719c63c7c7f3868d215a0834009879b018a08049614035805a00d479a82d31d3500d6031810506a600b47228003017e332c0338f0b00762d2460680390f1a1e743cd8e8b0152036421c84591e6200d430b82bb114242dc13d83c11bc60fcc9bf4105805a00ec5a4806705a6397465382110d1a08343cd80c58c3200b401d8c0d169202fc00180390f1a1e7474580a901b210e422c86ab31b2074a05fc06306a102ee2e480c4805b000c01d806704d200b405d800304d2140c05182d70596018c74d8fbb06aa04f483582328177000c134850301460b5c16584890bde17b40318067029a095472e8f6f06aa04f483583492a09000e031803b0006019c6cf8dad017600f4c5682771b26087cb51876b102902ee001803b1b5a363c16982c71af63c646d3406380c6002400d4063803600ec03380630a0612242f880bb09e613c49a882c3027502ee00d8067024a5622051c0671f2a095481d40638106006a01dc0632f1600ec00d83a50175020e0338da31bba394a01dc063014600ecbc58083024a01a205dc06704a1020e04186fb27e6018c0518125023205a46ef834104465d4a051c08300ce028c37d93f302d20d041118d4a8147018c17f978b007601a2041c08305fe00ec031978b072d020e031978b007604941cb40638076000c05f80630106028c94585f101764fcc0b483408107000c01d81051af6363c16c8dc700c6) (q (ReplayFast.packedGroup 6 0x59c00d804501462ac400d85770c39028e00d979f156501d600d807480e7006c0dd406d8036225a033c49f07c619342ad872d0536216442383fd0776154a02ec01b00e628fc00d806d00e62af400d805d00e6019c02c80a31576006c34d85773241028e033805d23ce06d4049c1c500a1017600d807300ce0164036813d008a5e7c049843f014603146fa805c818b006c559801b0ef205e402281671562006c062849507ae0ef4019886307d21394a9c8a288147006c039806d1579025600d8abc8127051c039c073000a28f41c5835f012d01ce039806d101101ce0338073036a2ff2039c0cb06461ccc03388b123ce06e2033c06700e602a40d1802280cf41640b982890502024c04a8a8b00cd01ce00d905900e6025a03dc01b01e101b606e81590f0204f4844806d138216d405181af00f6001406580b30276064203dc01b077201ec26482b90c9a3eda036c11d00d904ce1538050823b1e0484480dd02b204f408e80050266193412f869b15ea0d7420b41338e9e028c059411d81ba1d3c05181590f0204f403d864d0382006c09e813303b2409419083bd02d9028e3c0811d2e9901b600d878101ba05643c6806d099205349d886af026a028c36186c50285028e00d80a300f604f409981d909ce22241968c52828f006c51f413b8572097a06ec7810c62006c3c680dd00da000426440dd80364af403980dd0036031c3a781470325037600d813d026a04ec09980dd0642045a06ec01b027604d40b1800501ba2e3a051c01b01462d5a0e2c2a7003d032e36b800105c501b6002806d149a0164212406d8dae00140368a4f000a67d451e406d80360b8409e8557000a032c03641938036029404b838b067904f609e801b155d05d626881750ddd04f60028a4081fb006c0e240e1829a04f206fc01b1472001453840dd877a045a06bc01b068101ee00d807a81a3006c00084e525de063c61940358036041c0e285068023045c00883f70065008670882811e9d005605b8111002100060a680150e7a3d5c35e86b900024edc3b6867500920d8c0aa8c0d004206b2000c01b2626005439e814d00021da41a7867505de0ce2000c01b1eae1ae407e81f9029a005406b80590b8e0d8c068803501ba05540e898a1026e00040b985b901c2024a06ec0590077006c01d40d18036016482c81d0802b05340f180dd01a2159c2b0829703920052068c0d100b22be406880dd0ace158402c8005171e064c9f4869f022d034600d853b00b2053406884510e021b042c798e30922096401140d18ac2159c06e81ed01fa42249d886af223e0d6c06f80230362034435c8adf01d227840e486130051037e0f28ad301be2b120f6c05903cf006c0e841e5a2fa0c6418d8b1710be045a06ec5610036055461980dc83c72bcc01241db815a0db20ecc01b16aa031c0b141d780360e4a0eac3290149074e00d838c8007000c10a419980060662056c00301590746001839a8117000c04541cb80060f7a055c003015503ae00180ea8393000c11f40878006021a0e3c0032a5d0706001916e837b000c49c41b780060ada010c003004106ce0018738803b000c00e41b1800607c20d7c003103906b6001856a81f7000c07d41a980060c0a0cec0030361064e00187528323000c45b418d800606ba0c4c00304e905fe001854e82fb000c29f4175800605d20b9c003106105a600181c882a3000c876414380060dca09ec003109d04ee001883a826f000cc62413580061482099c0032dcd0486001857a823f000c107411d800652c208bc0031ff9042600187a6820b000c3d240ff8006381a07bc003200103d60018ce881e7000c7f540ef800639e206ec0031d05036e0018d268193000c73d40c5800633ba060c0031f8902fe0018fc2817b000c76b40bb8006381205cc0031ef102de0018db68167000c80340b18006403a054c0031c1502960018fc88037000c00d956f097a0022051c005018e312a04cca3f000a07da04bc0031fe90256001900c8127000c7bf4083800602c2017c003005d01de00187650f4101ce4b8800506e20ee2038c0031a6901ae0018009050655ba034c0030022082c7a6406780063d32032c0030379018e00183ce80bb5e7c02e8003008a45d46db805100c2398402981111aa9018600181ec80bb000c705805100060114086810b021e35546db900509be657202dc3f3068d012631081d4808f000c80540418532014201dc1c5004500e644b8154806b000c678403380064012018c003164d00b60018ede8057000c6974029800655ba012c0030f41008e0018ee2802f000c66240119aaa000e1ff80250036019c008800302d2005c82c888b0409005e1ff801b000605a4008802505da055c3f58fd4800700441ff802b04d2009400d80170006019c011905900920bb4139820d02ae1e347bb8dad006609ec86490bf1c0601042088cf8804700441ff80250036019c011888b1eee09ec70181a31db9008e00883ff005609a401480250036005c024873d01fa1ef403b820d0f1a4f543fe80a5275a20dc0198dac80230ffc01582690052009400d80170006004418c802d06b600c419c833d00921cf407e87bd00ee083401189c10ffa02940978493073a20cc8ce81d9149100c601683ff005609a40148145004a006c00b8003029a416417b804905da09cc1a081dd0456) (ReplayFast.packedGroup 6 0x70a01bc037015b031c0734037806e035c05680e72542428c441844b007902b601b80d706fa10e405680e10f8e48a4073c00501f1038609a8077244a0384062813500ee16acc13814528b9038600292a12146220c44980f8815b02b406bc005011502b601b946700af0014035403f89a604f201bc00501e1001e01f8009039e012c3158007275a42fc783855f00ae4324b07821d006e038438e89c107c206dc08283e70c8e035ca878265015a0424aa1840300a2058c0d080e7021604340888d6a821734440858d1c81af0874b07871d032e157c06b81130519035e0049609072a333c13b8cd0806f035c01b85c902da332201bc05702a24eb431581cf01f64eb402580572192583c85f855f000e00fc1f383d32ebe045403c82f902e205ac01b800904ca562a082c2e70211035e02b8151275a42fc2af804b0c563c1c00381cf01f64bbc2ef83d303d5015e02b862b217e4eb40e790c90cce03ea02bc62b275a073c07d803f219208dc321864125d2069a020c041049d00de0308037015900fe01f81cb020a3e0408c80df00ae049c09280250e3a035c7554127820a018a02bc11901be04147c092d300ae30e428c80d71d910466004803f020a05fc082803f001202041ed931102fa17c409281532db60e5a08ac2f505e5044e63897fa820b42fc0828081219104162f493ad1f024bbc3798deb01fa3bc2050c00101890256379801e80ef293c00280948077052409e4017898e04f2000c001004a1c7402880fd02aa38e415181d88003005c03b86f300120004012871d030e47cc093813d277e00aa00bc0090002009438e803b030e04f49df80170cea11dc8f981270055005e000970301be33dc03280a08013009400b85030011028609386ee80830dbc0028180806304bc0028b84804301040238009020a008400f80a103320734018402980f6022a010c105001200a40108011002e04f400194dd08d9041608284dd0053002400b8f3900510416023801f0d4200f426d802e81df135409e402ba86200aa06cd2ef275902b6096887300a10286370828480071084001409d89c604f204dc005007a0f5404a40898b1612ba03fc5630279017e02e801f312e01ec00f829d222e037a029c151046d010e76c805c807b1d1c08e4039808a1334bcf8039007a010c02880830226018c08c809d024a1abc7869339018a014c245857f03e1014e06290a52cae0f9409e81ad00ea07a40ed873b032207b40a54043820e00f401c80450086637c9af80628087010c09e8107007a00e4022807f002e05fa021c3f3020e00f401c804532ba018a01ec03d00721aec08f403d807a010c09e8bc1313248fa021c03d00a6017cba784cd266e044c2ee80c52f3e01140358731012a168c3848bf90085017e082839109d5014e2bf9207027a1334ba780450dd2494c0084043a7fa0ef408e403d810600e601c8051007a010c26681151822018201ec0a10afe1334029848b07da00f2029c053007b00f404d84cd00be022204dc043014215fc9c480ad240d010e02280a10b5a4eb42bf804327125574b9c4043808a1334050857f0b625e7c09e80432aba1234357809b2cae049478680c500ea07a40ed81d103160fc204dc4cd008a010c02f88748087010c01cc0a12cae16b4bcf81d7003600e40c7817901dd010e0228043099a014406c809b010d07c6b2b90a52cba01d409e81e903b607440c5873a83db21949aa4003800604f200dc01b2b81026600d80988073006c01c40e78036039a0bdc01b02f5055e00d815680f3006c03c41eb80360c12081c01b020501be00d806e83d3006c12441e5803656fa0f1c01b04e1076e00d879683b3006c3fe415f8036057a0e8c01b0981072600d8bbc8387006c4454181803606020dfc01b05b506ee00d8942835b006c21d41a380361dfa0cfc01b12e1064e00d87ea8323006c4e34179803630ca0bac01b18ad05ce00d926482db006c0df41638036070a0a8c01b0679053e00d8b568277006c559412f8036312a08ec01b156103e600d8ab681e3006c54d40db80362d8a05dc01b131502e600d8bd48143147c2669337008a47dc05080db086a02e402880bb045a129408a40bb8c4a1a0422e8639091d02e600d80a1008a47dc31284cd266e5e7cb2b84150d0208b40978f390726570405c827b0175036e266933509150286266990f0bc2028408d80adaa1e0182050c4cd321e1784022801b037603e4a8784a500c1027608c812507f5022e00d8a5880d7006c55f402180420022018c43d01050086010808308b610f4377402188b601ac377400789ea001c2344001804200ec00d80310042009438e8155227a594494692c1013a000461980da800300040c7403180360084012871d0e36053409086750a6a076c05686f308c2018c0a1863f014200c4945808b0a9a0474078913d0b620144932819f029d0476ac693ad31810286031814d004a14d423086750de61c6c0ed871d014245dc078c4e908d202aa010c02500c600844f784770256008a010c061029a05d400080f10cea14d443780ad2b5a07fc19a801b00c2543c0f5838f004103c603180250e3a055438d81e9001605440128077015a06b206ec4210279031636b80c480fb132c1f2807d0e920ea203ec55f00fa4d6a065c05d23ee160484440c580362aea051c01b00ba225c0a38059027a))) (q (q (ReplayFast.packedGroup 6 0x934041404f804a011400f803f0b8616dc0a6804f0aba0f84390801d215a585c0a0813f08aa3ab4062800f004d013e01f804f0c4e01ec00590ac809f16dc0278f23035e02ac0469702809f170c2db80d3085e1e1402740d38df6056c04140cb8196007a068c4b70061033e0d586eb003d02e605c858f038101b6036801e8133001404c40c9800a0782063c15d0dda007a061c005033d02ee022801e813b027406e40b9801202c44b740738c4e01ea021c04300e6145a05ac107330d01f6083807c8167041c0b1406f820e03f2028c06f00a1027604e80508163034c02840af89ba0142056c4db00a1028e0918050813f04a4028409b8236014204bc4e500a1024e09580508123033c028408b824a0142040c00903390156301805480fb0fcc277407b87e60f7203cc4bf027901d6209813c80e70f1c09e406f89ae04f2036c6770279017e335813c80bb106409e4057881e04f2021c55f027901061f3813c8073159c09e4029830603c200dc34d0275003600481a8800b001400d81e6800b003400d81d7000a079404b400d801a001409d8029005b00e400f4029801a001409d8059018a056403b87790b561b4c00d8005005a1924014869b0e121554232808b1bb622fc1bb882e8053006c0218073005a01640ac80770da600a4020870321fa051495a87ed1196415404f84ff037601f2020c01b008601cc016864900b203140ac8077008200a2021c05902b201dc02181670aba4294bc684cf01360142021c0c50036001402e402d80b203140ac80770da6006c002804300ae00b434d805d8e12022c0e4852900a100b62d690a52cba133c09e864d0059015e06287790b5601cc26780b10e12059c87e8145256a1fb446581990f29010e02c81590e061c9c02c80c5003616b4021864f0c9a037c09e83e500f25972021c059018a056403b801b005200b4020c14d008201f409e40418fca22fc85187790b56006c002855b1bb614cc0c2808a805b01cc01640278c9a02ca00dc0ad0052006c063816f000a009c02c8749257a0174062969d02ce05d4a7e401b800a04ec006c00d01ce003406381e6801b017c006801b00ee0314235800500ae010402880e900dd01060218057027a12541f1805f001a006c0208077018a10ac272806d01c603b403a81b51bea04c40578a6102cd01d6235800503b606fc01b8731271901b6021849500be003400d8077018a00140f7806a80af010c02f800d0036010426f92ef00ee03140b38057006e01b2020c077018a11ac12780410d9a126424182a72062019e09e84e100a1006e014801b019622a4049401b801a01dc02f80c50086001400d813d0146120c00f401b8086006c028849b08d6040400281a31c32137c03382a70171019e75080428037003403b8043085616a4014800500364bdc06b817b0b02078cb3d81950d5e1de41b3401b81da035a006c159008616a4235800500ce00349468631003605ec0eb813d0eea01d41f18051034604046498230801b003403d80de80cf003406f806700f70a841274067801a037c948829f00a10036004805f008610e4235806702b2093c9468631031a0034012814d0f060b9c03a81dd0cc21ca462396d50dd601849a886ce80cf0564002806b02c2010a02fc0430052017c033807b09c204f415080df01021a3c03b808d829a0232040c0290086019c02c82a101be001405d808d12fa01da03dc05900ce1ad423586d30d9a010c24c80f680cf017c01480590aca010c235824f09ca59449778067027a125402c824f09ca4bbc06881550191019e3a08673089a1da475b807a80bf01640148051054e093cced829f01bd010e235800500be010c12781810d9a019c040810701d2030a040c03d00be010c127846b000a0604366805109b641bc818849f0279019e01e806727b60142033c05f00860a9c127404380be007c23585c300be00f42d786b500521d24033816f00ba010c2ec85632572014425380e901ea03dc07f819b3011019e002808b01da0164062803d026a01dc02f846b0ef20ddc054810100ce04f448784ff0fe2289c34d407b87b21b4203ac4e50dde34f400285810d224bdc05186d080bf011401e403b89be04f201bc7750eee18c403b4029806e007c01b8029007601d402f8051000a011401c807b00ba137c09d803d01d2126c05a8dbd22ea386203dc03b00ad017e002805f00d501d60568028807700a4002807b000a00ec01b87ab049e00e409d403b806e1eac1278029000a1adc078807b0e6e0dfc02287b3007a234446a809110b6014401d99cf1bea01dc06281670eee289a036c6a91245014e1bc83c280774a44946803b00a100a601480530aca00dc02c824f02e616c403b806d0072011400280f1011601ac01e813b03720df40bb8777065d00a60298037000a01d403b801f01e200a407c80a706fa4acc950922900d6428c0dc888308f20dac09e40758002007a029c037003e014c039800500ea00e408081a31bbd01d600280f100a6014406b80e5018a00140b2933301f1014e062800500a6057c0144053800a022c062800502ee014c06f833f01e1014e0628075006e007c2e5800500a6028c01340538cee020403c842700a5027e2ae84f50b8634649f6865f013e52ec87e81392a7d00de08481d302122eac4088036821304cc01b98d500ba307401b40e18e9e) (ReplayFast.packedGroup 5 0x1ac10b80f8802b00e405d82a7002900e60098014803f027400f4035812e007a018c081003d00be5d9801e805734f400f40278dce007a012c6bb003d007633a801e8033198400f40178dde007a00ac015002e02c4011808b0041005e231800100c5002604f8062800f421cadb80a8800318ac025802f000e00040478045038a02b2000c007092600bc0008077077600fc01d801700ce4eb400f800900b20314159811d027659dc34e825c8013007c03b82b300d604743c7813a800f00bc315804b001249cc06c40018002001a007c0b30045003601d801e800b0014081400b800a051a004c07f0aba01ea000c00b001a34f400585b7029a000492081050f0a0134315811e8003002c0a680190002118c4b7842f03be01cc02580628003001400c800d008a00042db81b30016002405880c5001e031c01285ef01d61aec042801d004e0154015819301420ca405f80f325160694043402b81663bc2013c0050b9256dc1218c94804b002c00780c70012035400c85b7001a06cc0a681df00e641b4368400f829a1884007401d8942034200cc00d029a006402f800e8033003400586f2801b007c15380b90017002400c80250e06003406f80270016099400e4027808a009c00080988017002c00680df0562007a005c00b004a002402880b100b602aa005c00b026d009e02280ef015e130c000808d018a1d543e488b9136600c2006c00d0012018c06685b70032071c0e08121011100360068015815a00ba006c00900320994055800903ba006413280250c520034013807b0a3203140158045003e193400a80050a3262b49458157018100ae002800904ca00d4945806f02ae02f2013c03f00ea00d2006c00903ba0094314851300b6015c006401da19202aa00cc019001202c40304019838a0114009400f85ce0702006c1c1029a1e0c173872900821cfc4159542801716dc005801d00860094856813f03821e1490f85b7035e002c07780790df60534006800f0e82050c0209542801f07042c38135038e16dc39482eb0c42423c067400d838e16dc0e08587243e04d400580ef003e01e40288025009e00e402e806f05d63bcc84798bc8017002c012804f0b6e00240a681c10b161e1400e98a1215a04fc00680ab0a2e02c400780011e46034a007c01f00fa110416f8049004e0312006c1c1004a42b409f98a100160534313800d001e1d2caa1863f019d002e012804f001614e429b86fb038e01548568019005618a4041402b80121ca428580ab0162004e0378022801700243b1871d0e3642b4009800b00f602ac05880b500de00aa050c005029e302c06d408d8ca2194c050801e8107)) (q (ReplayFast.packedGroup 4 0xc00980008007001400080cb000e003400180c30362043c0194007800a032c0148059018a001406580e102b201dc3998007002a00f4a7b81b8800f001400080cb005a479c061801b01d206c2002c001000a00b40034005801e0002001c07f0bc5000601180010042022ca6680010042022c049846f02d25a3c06340018012000c01a80170002005401e40018002568404d828300e1000e00a803b000600e400e803f0022047405380090086006415780272b42005c04d82830d5e00940178279000a00c400f80c4804f028c0138d0280330054001803b003a004408e8009007e006401580df0126011200ec5ef0c4a047a008c501000600ec01f8039003a03140a68019055e1a1c0368329008e045c05280c9045e02dc04f80108073000c2f885f90c0e00e4020801d00da08ac06281d5002a047407c969729d631fc07d8076808300ec06f804100d101160218277041635145d685a080873d6c7a8844308923d5404f8d928083005406f8003007617c401f80930116568414e811c807f00540008f810312084c04880df011e01b201dc03b01be0a74005403b80060884004c06500c6027c00b40038012000c04580628007002400140398bfe047a00fc015007100260008009037a007a004c0930129000e0048003000201940634039823a) (ReplayFast.packedGroup 1 0x160a9400a8001000a004c016813b000601ac01b80530239001615180008007)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok40932 : (runProg 6 (evenMask 217) (s40932,get4 s40932 0) p40932).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.H2 := by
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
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
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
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
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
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
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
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
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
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
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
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
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z994 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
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
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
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
  have Z1157 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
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
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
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
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1491 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1566 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1568 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1569 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1570 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1571 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1654 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1657 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1663 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1676 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1746 := (m.upC 33 0 [35, 41, 1] (by decide))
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
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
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
  have Z1944 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1947 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1953 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1968 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1987 := (m.upC 37 1 [33, 45, 5] (by decide))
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
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2028 := (m.upC 38 1 [39, 34, 54] (by decide))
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
  have Z2173 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2180 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2195 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2196 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2197 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2199 := (m.upC 41 1 [45, 33, 9] (by decide))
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
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2217 := (m.upC 42 0 [40, 58] (by decide))
  have Z2218 := (m.upC 42 0 [40, 10] (by decide))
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
  have Z2238 := (m.upC 42 1 [34, 58] (by decide))
  have Z2239 := (m.upC 42 1 [34, 10] (by decide))
  have Z2240 := (m.upC 42 1 [58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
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
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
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
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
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
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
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
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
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
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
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
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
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
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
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
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4081 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4083 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4101 := (m.poolC true [11, 47] [16] 0 0 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4109 := (m.poolC true [11, 59] [16] 0 0 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4111 := (m.poolC true [11, 59] [32] 0 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5950 := (m.poolC false [63] [40, 46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [40] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 15] [40] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 24] [40] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [40] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6137 := (m.poolC false [6, 30] [40] 0 0 (by decide))
  have Z6148 := (m.poolC false [6, 39] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 15] [40] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 15] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 24] [40] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 27] [40] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6199 := (m.poolC false [9, 29] [46] 0 0 (by decide))
  have Z6206 := (m.poolC false [9, 33] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 63] [40] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6238 := (m.poolC false [15, 18] [40] 1 0 (by decide))
  have Z6250 := (m.poolC false [15, 24] [40] 1 0 (by decide))
  have Z6252 := (m.poolC false [15, 24] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [15, 27] [40] 1 0 (by decide))
  have Z6258 := (m.poolC false [15, 29] [40] 1 0 (by decide))
  have Z6264 := (m.poolC false [15, 30] [46] 0 1 (by decide))
  have Z6266 := (m.poolC false [15, 33] [40] 1 0 (by decide))
  have Z6278 := (m.poolC false [15, 53] [40] 1 0 (by decide))
  have Z6281 := (m.poolC false [15, 54] [40] 0 0 (by decide))
  have Z6286 := (m.poolC false [15, 57] [40] 1 0 (by decide))
  have Z6288 := (m.poolC false [15, 57] [46] 0 1 (by decide))
  have Z6289 := (m.poolC false [15, 63] [40] 0 0 (by decide))
  have Z6290 := (m.poolC false [15, 63] [40] 1 0 (by decide))
  have Z6292 := (m.poolC false [15, 63] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6372 := (m.poolC false [18, 30] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [20, 30] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6498 := (m.poolC false [24, 29] [40] 1 0 (by decide))
  have Z6506 := (m.poolC false [24, 33] [40] 1 0 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6530 := (m.poolC false [24, 63] [40] 1 0 (by decide))
  have Z6532 := (m.poolC false [24, 63] [46] 0 1 (by decide))
  have Z6542 := (m.poolC false [27, 33] [40] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 63] [40] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 63] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6597 := (m.poolC false [29, 63] [40] 0 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6599 := (m.poolC false [29, 63] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6626 := (m.poolC false [30, 63] [40] 1 0 (by decide))
  have Z6628 := (m.poolC false [30, 63] [46] 0 1 (by decide))
  have Z6629 := (m.poolC false [33, 39] [40] 0 0 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6646 := (m.poolC false [33, 57] [40] 1 0 (by decide))
  have Z6649 := (m.poolC false [33, 63] [40] 0 0 (by decide))
  have Z6669 := (m.poolC false [39, 63] [40] 0 0 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6697 := (m.poolC false [53, 63] [40] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 30] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 30, 57] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 30] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 20, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 20, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 27] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 29] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 63] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 30, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 20, 30] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 30] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 30, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 30, 57] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [15, 24, 27] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [15, 24, 30] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [17, 24, 30] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [17, 30, 57] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [18, 20, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [18, 24, 30] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [20, 24, 30] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [20, 24, 54] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [20, 30, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [20, 54, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 27, 30] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 27, 54] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 29, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 30, 33] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 30, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 30, 57] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 51, 63] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 53, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 54, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 30, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 30, 57] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [29, 30, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [29, 30, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [30, 51, 57] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [30, 53, 57] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [30, 54, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [30, 57, 63] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  intro h12 h16 h23 h24 h26 h29 h30 h64 h76 h78 h87 h88 h90 h93 h118 h128
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u29 := posOk (f:=f) (i:=29) ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mpr h29)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s40932 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3495,(R Z7784 u30 30),(R u1 Z3 1)⟩,⟨Z989,(R Z4765 u78 78),Z989,Z989⟩,⟨Z1862,Z5410,Z1862,Z1862⟩,⟨(R u113 Z2516 113),Z7134,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z186,Z3756,Z186,Z186⟩,⟨(R u24 (R u23 Z1154 23) 24),(R (R Z4950 u12 12) u76 76),(R u24 (R u23 Z1154 23) 24),(R u24 (R u23 Z1154 23) 24)⟩,⟨Z2034,Z5862,Z2034,Z2034⟩,⟨Z2678,(R Z7263 u30 30),Z2678,Z2678⟩⟩,⟨⟨(R Z350 u87 87),(R (R Z4064 u12 12) u76 76),(R Z350 u87 87),(R Z350 u87 87)⟩,⟨Z1397,(R (R Z5053 u12 12) u76 76),Z1397,Z1397⟩,⟨Z2175,(R (R Z6649 u64 64) u128 128),Z2175,Z2175⟩,⟨Z2942,(R (R Z7410 u64 64) u128 128),Z2942,Z2942⟩⟩,⟨⟨(R (R Z665 u78 78) u93 93),Z4568,(R (R Z665 u78 78) u93 93),(R (R Z665 u78 78) u93 93)⟩,⟨Z1591,(R Z5171 u78 78),Z1591,Z1591⟩,⟨(R u109 Z2316 109),(R Z6922 u16 16),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R u109 Z3134 109),(R Z7608 u118 118),(R u109 Z3134 109),(R u109 Z3134 109)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3589,Z7821,(R u65 Z32 65)⟩,⟨Z1019,Z4860,Z1019,Z1019⟩,⟨Z1886,Z5505,Z1886,Z1886⟩,⟨(R u113 Z2550 113),(R (R Z7172 u64 64) u128 128),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3813,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u24 (R u23 Z1208 23) 24),(R (R Z4995 u12 12) u76 76),(R u24 (R u23 Z1208 23) 24),(R u24 (R u23 Z1208 23) 24)⟩,⟨Z2056,(R Z6199 u30 30),Z2056,Z2056⟩,⟨Z2750,(R Z7294 u16 16),Z2750,Z2750⟩⟩,⟨⟨Z386,(R (R Z4106 u12 12) u76 76),Z386,Z386⟩,⟨Z1418,(R Z5072 u78 78),Z1418,Z1418⟩,⟨(R u43 Z2212 43),(R Z6748 u16 16),(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨Z2989,(R Z7453 u30 30),Z2989,Z2989⟩⟩,⟨⟨Z756,Z4624,Z756,Z756⟩,⟨Z1654,(R Z5190 u78 78),Z1654,Z1654⟩,⟨(R u45 Z2334 45),Z6982,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨(R (R Z3206 u118 118) u128 128),(R (R Z7696 u64 64) u128 128),(R (R Z3206 u118 118) u128 128),(R (R Z3206 u118 118) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3641,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u29 (R u23 Z1057 23) 29),(R (R (R Z4912 u12 12) u76 76) u78 78),(R u29 (R u23 Z1057 23) 29),(R u29 (R u23 Z1057 23) 29)⟩,⟨Z1953,Z5756,Z1953,Z1953⟩,⟨(R u113 Z2614 113),Z7194,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z270,Z3874,Z270,Z270⟩,⟨(R Z1304 u90 90),(R (R Z5021 u12 12) u76 76),(R Z1304 u90 90),(R Z1304 u90 90)⟩,⟨Z2077,(R Z6286 u16 16),Z2077,Z2077⟩,⟨Z2821,(R (R Z7323 u16 16) u30 30),Z2821,Z2821⟩⟩,⟨⟨(R u65 Z449 65),(R Z4156 u78 78),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R (R Z1465 u76 76) u90 90),(R Z5101 u78 78),(R (R Z1465 u76 76) u90 90),(R (R Z1465 u76 76) u90 90)⟩,⟨(R u107 Z2232 107),(R (R Z6805 u64 64) u128 128),(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R u107 Z3035 107),Z7514,(R u107 Z3035 107),(R u107 Z3035 107)⟩⟩,⟨⟨(R Z827 u78 78),Z4706,(R Z827 u78 78),(R Z827 u78 78)⟩,⟨Z1754,Z5250,Z1754,Z1754⟩,⟨(R u45 (R u43 Z2395 43) 45),(R (R Z7030 u64 64) u128 128),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,⟨(R Z3261 u128 128),(R Z7734 u30 30),(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3694,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1114,(R (R Z4931 u12 12) u76 76),Z1114,Z1114⟩,⟨Z1991,Z5784,Z1991,Z1991⟩,⟨Z2661,(R Z7239 u30 30),Z2661,Z2661⟩⟩,⟨⟨(R Z299 u78 78),Z3984,(R Z299 u78 78),(R Z299 u78 78)⟩,⟨Z1360,(R (R Z5037 u12 12) u76 76),Z1360,Z1360⟩,⟨Z2093,(R Z6554 u118 118),Z2093,Z2093⟩,⟨(R u24 Z2856 24),(R (R (R Z7366 u16 16) u30 30) u118 118),(R u24 Z2856 24),(R u24 Z2856 24)⟩⟩,⟨⟨(R u43 Z528 43),Z4294,(R u43 Z528 43),(R u43 Z528 43)⟩,⟨(R u29 Z1575 29),(R Z5155 u78 78),(R u29 Z1575 29),(R u29 Z1575 29)⟩,⟨(R u107 Z2271 107),(R (R (R Z6880 u64 64) u118 118) u128 128),(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨Z3082,(R Z7579 u30 30),Z3082,Z3082⟩⟩,⟨⟨Z928,(R (R Z4745 u12 12) u76 76),Z928,Z928⟩,⟨Z1784,Z5292,Z1784,Z1784⟩,⟨(R Z2485 u128 128),(R Z7073 u30 30),(R Z2485 u128 128),(R Z2485 u128 128)⟩,⟨Z3380,Z7761,Z3380,Z3380⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3546,(R (R Z7792 u30 30) u118 118),(R u65 Z20 65)⟩,⟨(R u24 Z994 24),Z4774,(R u24 Z994 24),(R u24 Z994 24)⟩,⟨Z1869,Z5450,Z1869,Z1869⟩,⟨(R u113 Z2521 113),(R Z7142 u30 30),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R Z191 u76 76),Z3761,(R Z191 u76 76),(R Z191 u76 76)⟩,⟨(R u24 (R u23 Z1158 23) 24),(R (R Z4957 u12 12) u76 76),(R u24 (R u23 Z1158 23) 24),(R u24 (R u23 Z1158 23) 24)⟩,⟨Z2043,(R Z6038 u16 16),Z2043,Z2043⟩,⟨(R u49 Z2682 49),(R Z7268 u118 118),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z354,(R (R Z4082 u12 12) u76 76),Z354,Z354⟩,⟨Z1403,(R Z5057 u78 78),Z1403,Z1403⟩,⟨Z2180,Z6713,Z2180,Z2180⟩,⟨Z2958,(R Z7419 u118 118),Z2958,Z2958⟩⟩,⟨⟨(R (R Z695 u16 16) u30 30),Z4584,(R (R Z695 u16 16) u30 30),(R (R Z695 u16 16) u30 30)⟩,⟨Z1608,(R Z5175 u78 78),Z1608,Z1608⟩,⟨(R u109 Z2322 109),Z6933,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R u109 Z3145 109),Z7620,(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3596,(R (R Z7832 u64 64) u128 128),(R u1 Z38 1)⟩,⟨Z1029,Z4865,Z1029,Z1029⟩,⟨Z1890,Z5667,Z1890,Z1890⟩,⟨(R u113 Z2557 113),(R Z7177 u16 16),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R u65 Z237 65),Z3830,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u24 Z1213 24),(R (R Z4999 u12 12) u76 76),(R u24 Z1213 24),(R u24 Z1213 24)⟩,⟨Z2060,(R (R Z6232 u64 64) u128 128),Z2060,Z2060⟩,⟨Z2758,(R Z7299 u16 16),Z2758,Z2758⟩⟩,⟨⟨Z394,(R (R Z4111 u12 12) u76 76),Z394,Z394⟩,⟨(R u26 Z1426 26),(R Z5082 u78 78),(R u26 Z1426 26),(R u26 Z1426 26)⟩,⟨(R u43 Z2217 43),(R (R Z6763 u64 64) u128 128),(R u43 Z2217 43),(R u43 Z2217 43)⟩,⟨(R Z2996 u90 90),(R Z7459 u30 30),(R Z2996 u90 90),(R Z2996 u90 90)⟩⟩,⟨⟨Z772,Z4644,Z772,Z772⟩,⟨(R (R Z1673 u88 88) u128 128),Z5201,(R (R Z1673 u88 88) u128 128),(R (R Z1673 u88 88) u128 128)⟩,⟨(R u45 Z2338 45),(R Z6992 u30 30),(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨(R (R Z3210 u118 118) u128 128),(R Z7703 u30 30),(R (R Z3210 u118 118) u128 128),(R (R Z3210 u118 118) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3656,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z1091 u87 87),(R (R (R Z4916 u12 12) u76 76) u78 78),(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨Z1962,Z5766,Z1962,Z1962⟩,⟨Z2628,(R Z7206 u30 30),Z2628,Z2628⟩⟩,⟨⟨Z276,Z3878,Z276,Z276⟩,⟨(R u26 Z1310 26),(R (R Z5025 u12 12) u76 76),(R u26 Z1310 26),(R u26 Z1310 26)⟩,⟨Z2081,(R (R (R Z6292 u16 16) u64 64) u128 128),Z2081,Z2081⟩,⟨(R Z2835 u87 87),(R Z7329 u16 16),(R Z2835 u87 87),(R Z2835 u87 87)⟩⟩,⟨⟨(R u26 Z476 26),(R Z4168 u78 78),(R u26 Z476 26),(R u26 Z476 26)⟩,⟨(R (R u29 Z1489 29) u30 30),(R Z5132 u78 78),(R (R u29 Z1489 29) u30 30),(R (R u29 Z1489 29) u30 30)⟩,⟨(R u107 Z2239 107),Z6846,(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R u107 Z3044 107),(R (R Z7530 u64 64) u128 128),(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4724,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1769,Z5256,Z1769,Z1769⟩,⟨(R u109 (R u107 Z2421 107) 109),(R Z7037 u16 16),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,⟨Z3325,(R (R (R Z7740 u30 30) u64 64) u128 128),Z3325,Z3325⟩⟩⟩,⟨⟨⟨Z160,Z3712,Z160,Z160⟩,⟨Z1138,(R (R Z4935 u12 12) u76 76),Z1138,Z1138⟩,⟨(R Z1995 u118 118),Z5802,(R Z1995 u118 118),(R Z1995 u118 118)⟩,⟨Z2665,(R (R Z7247 u64 64) u128 128),Z2665,Z2665⟩⟩,⟨⟨(R u23 Z310 23),Z4020,(R u23 Z310 23),(R u23 Z310 23)⟩,⟨Z1382,(R (R Z5041 u12 12) u76 76),Z1382,Z1382⟩,⟨Z2097,(R Z6578 u30 30),Z2097,Z2097⟩,⟨(R (R Z2887 u118 118) u128 128),(R Z7377 u16 16),(R (R Z2887 u118 118) u128 128),(R (R Z2887 u118 118) u128 128)⟩⟩,⟨⟨(R u107 Z551 107),Z4340,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1579,(R Z5159 u78 78),Z1579,Z1579⟩,⟨(R Z2294 u76 76),(R Z6892 u30 30),(R Z2294 u76 76),(R Z2294 u76 76)⟩,⟨(R Z3099 u128 128),(R Z7584 u118 118),(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩,⟨⟨(R Z933 u90 90),(R (R Z4749 u12 12) u76 76),(R Z933 u90 90),(R Z933 u90 90)⟩,⟨(R u107 Z1819 107),Z5301,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u49 Z2495 49),(R Z7091 u118 118),(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3455,(R (R Z7768 u64 64) u128 128),Z3455,Z3455⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3566,(R (R Z7802 u64 64) u128 128),(R u65 Z24 65)⟩,⟨(R u24 Z1000 24),Z4810,(R u24 Z1000 24),(R u24 Z1000 24)⟩,⟨Z1875,Z5480,Z1875,Z1875⟩,⟨(R u49 Z2525 49),(R (R Z7151 u64 64) u128 128),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R u1 Z195 1),Z3765,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u23 Z1164 23),(R (R Z4961 u12 12) u76 76),(R u23 Z1164 23),(R u23 Z1164 23)⟩,⟨Z2048,(R Z6134 u30 30),Z2048,Z2048⟩,⟨(R u113 Z2718 113),Z7276,(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨(R u24 Z365 24),(R (R Z4092 u12 12) u76 76),(R u24 Z365 24),(R u24 Z365 24)⟩,⟨Z1409,(R Z5064 u78 78),Z1409,Z1409⟩,⟨Z2199,Z6723,Z2199,Z2199⟩,⟨(R u26 Z2965 26),Z7436,(R u26 Z2965 26),(R u26 Z2965 26)⟩⟩,⟨⟨(R Z746 u16 16),Z4596,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R Z1621 u93 93),(R Z5180 u78 78),(R Z1621 u93 93),(R Z1621 u93 93)⟩,⟨(R u109 Z2326 109),Z6956,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R (R Z3180 u30 30) u64 64),(R (R (R Z7629 u64 64) u118 118) u128 128),(R (R Z3180 u30 30) u64 64),(R (R Z3180 u30 30) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3616,(R (R Z7841 u64 64) u128 128),(R u1 Z42 1)⟩,⟨(R Z1036 u88 88),Z4894,(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨(R u109 Z1925 109),Z5678,(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨(R u49 Z2579 49),(R Z7181 u16 16),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z256,Z3859,Z256,Z256⟩,⟨(R u24 Z1220 24),(R (R Z5013 u12 12) u76 76),(R u24 Z1220 24),(R u24 Z1220 24)⟩,⟨Z2064,(R Z6250 u16 16),Z2064,Z2064⟩,⟨Z2795,(R (R (R Z7306 u16 16) u64 64) u128 128),Z2795,Z2795⟩⟩,⟨⟨(R Z403 u88 88),(R (R Z4118 u12 12) u76 76),(R Z403 u88 88),(R Z403 u88 88)⟩,⟨Z1444,(R Z5086 u78 78),Z1444,Z1444⟩,⟨(R u43 Z2223 43),(R (R (R Z6778 u16 16) u64 64) u128 128),(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨(R u43 Z3005 43),(R (R Z7473 u64 64) u128 128),(R u43 Z3005 43),(R u43 Z3005 43)⟩⟩,⟨⟨Z776,Z4676,Z776,Z776⟩,⟨(R (R Z1677 u88 88) u128 128),Z5213,(R (R Z1677 u88 88) u128 128),(R (R Z1677 u88 88) u128 128)⟩,⟨(R u109 Z2358 109),(R Z7002 u30 30),(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨(R Z3235 u64 64),(R Z7708 u118 118),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3675,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u24 Z1096 24),(R (R (R Z4920 u12 12) u76 76) u78 78),(R u24 Z1096 24),(R u24 Z1096 24)⟩,⟨Z1968,Z5773,Z1968,Z1968⟩,⟨Z2647,(R (R Z7214 u64 64) u128 128),Z2647,Z2647⟩⟩,⟨⟨Z286,Z3882,Z286,Z286⟩,⟨(R u26 Z1317 26),(R (R Z5029 u12 12) u76 76),(R u26 Z1317 26),(R u26 Z1317 26)⟩,⟨Z2085,Z6420,Z2085,Z2085⟩,⟨(R Z2839 u87 87),(R (R Z7344 u16 16) u30 30),(R Z2839 u87 87),(R Z2839 u87 87)⟩⟩,⟨⟨(R (R (R Z506 u76 76) u78 78) u90 90),(R Z4178 u78 78),(R (R (R Z506 u76 76) u78 78) u90 90),(R (R (R Z506 u76 76) u78 78) u90 90)⟩,⟨(R (R (R Z1566 u78 78) u90 90) u93 93),(R Z5137 u78 78),(R (R (R Z1566 u78 78) u90 90) u93 93),(R (R (R Z1566 u78 78) u90 90) u93 93)⟩,⟨(R u43 Z2243 43),(R Z6850 u30 30),(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨Z3067,(R (R Z7551 u64 64) u128 128),Z3067,Z3067⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z4734 u12 12) u76 76),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1774,Z5270,Z1774,Z1774⟩,⟨(R (R Z2458 u16 16) u64 64),Z7051,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨Z3352,Z7745,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R Z166 u12 12),Z3718,(R Z166 u12 12),(R Z166 u12 12)⟩,⟨(R (R Z1145 u88 88) u118 118),(R (R Z4942 u12 12) u76 76),(R (R Z1145 u88 88) u118 118),(R (R Z1145 u88 88) u118 118)⟩,⟨Z2018,Z5839,Z2018,Z2018⟩,⟨Z2669,(R Z7253 u118 118),Z2669,Z2669⟩⟩,⟨⟨Z330,Z4048,Z330,Z330⟩,⟨Z1388,(R (R Z5045 u12 12) u76 76),Z1388,Z1388⟩,⟨Z2101,(R (R (R Z6598 u30 30) u64 64) u128 128),Z2101,Z2101⟩,⟨(R (R Z2891 u88 88) u128 128),(R (R (R Z7387 u16 16) u64 64) u128 128),(R (R Z2891 u88 88) u128 128),(R (R Z2891 u88 88) u128 128)⟩⟩,⟨⟨(R u107 Z558 107),Z4480,(R u107 Z558 107),(R u107 Z558 107)⟩,⟨(R u29 (R u23 Z1583 23) 29),(R Z5163 u78 78),(R u29 (R u23 Z1583 23) 29),(R u29 (R u23 Z1583 23) 29)⟩,⟨(R u45 Z2307 45),(R (R Z6900 u64 64) u128 128),(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨(R Z3103 u128 128),Z7589,(R Z3103 u128 128),(R Z3103 u128 128)⟩⟩,⟨⟨Z960,(R Z4753 u78 78),Z960,Z960⟩,⟨Z1833,Z5310,Z1833,Z1833⟩,⟨(R u113 Z2508 113),(R Z7098 u30 30),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3462,(R Z7773 u30 30),Z3462,Z3462⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3574,(R (R Z7811 u64 64) u128 128),(R u65 Z28 65)⟩,⟨(R u24 Z1007 24),Z4844,(R u24 Z1007 24),(R u24 Z1007 24)⟩,⟨Z1880,Z5494,Z1880,Z1880⟩,⟨(R u49 Z2529 49),(R (R Z7162 u64 64) u128 128),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R u1 Z207 1),Z3795,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R u24 (R u23 Z1204 23) 24),(R (R Z4965 u12 12) u76 76),(R u24 (R u23 Z1204 23) 24),(R u24 (R u23 Z1204 23) 24)⟩,⟨Z2052,(R Z6172 u16 16),Z2052,Z2052⟩,⟨(R u113 Z2726 113),(R Z7288 u118 118),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z380,(R (R Z4101 u12 12) u76 76),Z380,Z380⟩,⟨Z1413,(R Z5068 u78 78),Z1413,Z1413⟩,⟨Z2204,Z6738,Z2204,Z2204⟩,⟨Z2978,Z7445,Z2978,Z2978⟩⟩,⟨⟨Z750,Z4612,Z750,Z750⟩,⟨Z1625,(R Z5186 u78 78),Z1625,Z1625⟩,⟨(R u45 Z2330 45),(R Z6962 u30 30),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R (R Z3184 u30 30) u64 64),Z7692,(R (R Z3184 u30 30) u64 64),(R (R Z3184 u30 30) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3632,(R (R (R Z7850 u64 64) u118 118) u128 128),(R u65 Z62 65)⟩,⟨(R Z1041 u88 88),(R (R (R Z4905 u12 12) u76 76) u78 78),(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨Z1943,Z5693,Z1943,Z1943⟩,⟨(R u113 Z2604 113),(R (R (R Z7187 u16 16) u64 64) u128 128),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z265,Z3863,Z265,Z265⟩,⟨(R u29 (R u26 Z1255 26) 29),(R (R Z5017 u12 12) u76 76),(R u29 (R u26 Z1255 26) 29),(R u29 (R u26 Z1255 26) 29)⟩,⟨Z2068,(R Z6264 u16 16),Z2068,Z2068⟩,⟨Z2815,(R Z7318 u16 16),Z2815,Z2815⟩⟩,⟨⟨(R u65 Z434 65),(R Z4132 u78 78),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R (R Z1460 u76 76) u90 90),(R Z5094 u78 78),(R (R Z1460 u76 76) u90 90),(R (R Z1460 u76 76) u90 90)⟩,⟨(R u107 Z2227 107),(R (R Z6792 u64 64) u128 128),(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨(R u43 Z3019 43),Z7490,(R u43 Z3019 43),(R u43 Z3019 43)⟩⟩,⟨⟨Z823,Z4692,Z823,Z823⟩,⟨(R u113 (R u65 Z1723 65) 113),Z5219,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R Z2381 u78 78),(R (R Z7015 u64 64) u128 128),(R Z2381 u78 78),(R Z2381 u78 78)⟩,⟨Z3252,(R Z7728 u118 118),Z3252,Z3252⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3683,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1105,(R (R Z4927 u12 12) u76 76),Z1105,Z1105⟩,⟨Z1976,Z5779,Z1976,Z1976⟩,⟨Z2653,(R Z7223 u118 118),Z2653,Z2653⟩⟩,⟨⟨(R Z295 u78 78),Z3886,(R Z295 u78 78),(R Z295 u78 78)⟩,⟨(R u26 Z1327 26),(R (R Z5033 u12 12) u76 76),(R u26 Z1327 26),(R u26 Z1327 26)⟩,⟨Z2089,(R Z6518 u118 118),Z2089,Z2089⟩,⟨(R u24 Z2844 24),(R Z7357 u16 16),(R u24 Z2844 24),(R u24 Z2844 24)⟩⟩,⟨⟨(R (R Z510 u78 78) u90 90),(R Z4188 u78 78),(R (R Z510 u78 78) u90 90),(R (R Z510 u78 78) u90 90)⟩,⟨(R (R Z1571 u78 78) u90 90),(R Z5151 u78 78),(R (R Z1571 u78 78) u90 90),(R (R Z1571 u78 78) u90 90)⟩,⟨(R u43 Z2248 43),(R (R Z6862 u64 64) u128 128),(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨Z3076,(R Z7561 u118 118),Z3076,Z3076⟩⟩,⟨⟨(R u26 Z894 26),(R (R Z4741 u12 12) u76 76),(R u26 Z894 26),(R u26 Z894 26)⟩,⟨Z1779,Z5275,Z1779,Z1779⟩,⟨Z2479,(R Z7060 u16 16),Z2479,Z2479⟩,⟨Z3372,Z7754,Z3372,Z3372⟩⟩⟩,⟨⟨⟨Z177,Z3735,Z177,Z177⟩,⟨(R u24 (R u23 Z1150 23) 24),(R (R Z4946 u12 12) u76 76),(R u24 (R u23 Z1150 23) 24),(R u24 (R u23 Z1150 23) 24)⟩,⟨Z2025,Z5855,Z2025,Z2025⟩,⟨Z2674,(R Z7257 u30 30),Z2674,Z2674⟩⟩,⟨⟨Z341,(R (R Z4056 u12 12) u76 76),Z341,Z341⟩,⟨Z1392,(R (R Z5049 u12 12) u76 76),Z1392,Z1392⟩,⟨(R u109 (R u107 Z2140 107) 109),(R (R Z6628 u64 64) u128 128),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨(R u113 Z2924 113),(R (R (R Z7397 u16 16) u64 64) u128 128),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z4554,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u29 (R u23 Z1587 23) 29),(R Z5167 u78 78),(R u29 (R u23 Z1587 23) 29),(R u29 (R u23 Z1587 23) 29)⟩,⟨(R u45 Z2312 45),(R Z6913 u118 118),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R u45 (R u29 Z3115 29) 45),(R Z7597 u30 30),(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨(R Z984 u87 87),(R Z4760 u78 78),(R Z984 u87 87),(R Z984 u87 87)⟩,⟨Z1853,Z5403,Z1853,Z1853⟩,⟨(R u113 Z2512 113),Z7118,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3467,(R Z7777 u30 30),Z3467,Z3467⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3496,(R Z7785 u30 30),(R u1 Z4 1)⟩,⟨(R u24 Z990 24),(R Z4766 u78 78),(R u24 Z990 24),(R u24 Z990 24)⟩,⟨Z1863,Z5446,Z1863,Z1863⟩,⟨(R u113 Z2517 113),(R (R Z7136 u64 64) u128 128),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R Z188 u76 76),Z3758,(R Z188 u76 76),(R Z188 u76 76)⟩,⟨(R u24 (R u23 Z1155 23) 24),(R (R Z4951 u12 12) u76 76),(R u24 (R u23 Z1155 23) 24),(R u24 (R u23 Z1155 23) 24)⟩,⟨Z2035,Z5866,Z2035,Z2035⟩,⟨Z2679,(R (R (R Z7264 u30 30) u64 64) u128 128),Z2679,Z2679⟩⟩,⟨⟨(R Z351 u87 87),(R (R Z4074 u12 12) u76 76),(R Z351 u87 87),(R Z351 u87 87)⟩,⟨Z1398,(R (R Z5054 u12 12) u76 76),Z1398,Z1398⟩,⟨Z2176,(R (R Z6669 u64 64) u128 128),Z2176,Z2176⟩,⟨Z2946,Z7412,Z2946,Z2946⟩⟩,⟨⟨(R (R Z692 u16 16) u30 30),Z4572,(R (R Z692 u16 16) u30 30),(R (R Z692 u16 16) u30 30)⟩,⟨(R u23 Z1592 23),(R Z5172 u78 78),(R u23 Z1592 23),(R u23 Z1592 23)⟩,⟨(R u109 Z2317 109),(R (R Z6923 u16 16) u30 30),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R u109 Z3137 109),Z7610,(R u109 Z3137 109),(R u109 Z3137 109)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3591,(R (R Z7822 u64 64) u128 128),(R u65 Z34 65)⟩,⟨Z1023,Z4861,Z1023,Z1023⟩,⟨Z1887,Z5507,Z1887,Z1887⟩,⟨(R u113 Z2551 113),(R Z7173 u16 16),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R u65 Z231 65),Z3816,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R u24 (R u23 Z1209 23) 24),(R (R Z4996 u12 12) u76 76),(R u24 (R u23 Z1209 23) 24),(R u24 (R u23 Z1209 23) 24)⟩,⟨Z2057,Z6206,Z2057,Z2057⟩,⟨Z2754,(R Z7296 u16 16),Z2754,Z2754⟩⟩,⟨⟨Z388,(R (R Z4108 u12 12) u76 76),Z388,Z388⟩,⟨Z1420,(R Z5076 u78 78),Z1420,Z1420⟩,⟨(R u43 Z2213 43),Z6750,(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨Z2993,(R Z7456 u30 30),Z2993,Z2993⟩⟩,⟨⟨Z758,Z4632,Z758,Z758⟩,⟨Z1657,(R Z5191 u78 78),Z1657,Z1657⟩,⟨(R u45 Z2335 45),Z6984,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨(R Z3207 u128 128),(R Z7697 u30 30),(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3652,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1078,(R (R (R Z4913 u12 12) u76 76) u78 78),Z1078,Z1078⟩,⟨Z1955,Z5763,Z1955,Z1955⟩,⟨(R u113 Z2616 113),Z7200,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z271,Z3875,Z271,Z271⟩,⟨(R (R Z1305 u90 90) u93 93),(R (R Z5022 u12 12) u76 76),(R (R Z1305 u90 90) u93 93),(R (R Z1305 u90 90) u93 93)⟩,⟨Z2078,(R Z6288 u16 16),Z2078,Z2078⟩,⟨Z2827,(R Z7325 u16 16),Z2827,Z2827⟩⟩,⟨⟨Z455,(R Z4158 u78 78),Z455,Z455⟩,⟨(R u29 Z1477 29),(R Z5128 u78 78),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u107 Z2233 107),Z6807,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R u107 Z3037 107),Z7519,(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨(R Z828 u76 76),Z4708,(R Z828 u76 76),(R Z828 u76 76)⟩,⟨Z1755,Z5251,Z1755,Z1755⟩,⟨(R u109 (R u107 Z2409 107) 109),(R (R (R Z7033 u64 64) u118 118) u128 128),(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,⟨(R Z3262 u128 128),(R Z7735 u30 30),(R Z3262 u128 128),(R Z3262 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3707,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1126,(R (R Z4932 u12 12) u76 76),Z1126,Z1126⟩,⟨(R Z1992 u118 118),Z5785,(R Z1992 u118 118),(R Z1992 u118 118)⟩,⟨Z2662,Z7240,Z2662,Z2662⟩⟩,⟨⟨Z300,Z4002,Z300,Z300⟩,⟨Z1365,(R (R Z5038 u12 12) u76 76),Z1365,Z1365⟩,⟨Z2094,(R (R Z6566 u64 64) u128 128),Z2094,Z2094⟩,⟨(R u24 Z2859 24),(R (R (R (R Z7369 u16 16) u30 30) u64 64) u128 128),(R u24 Z2859 24),(R u24 Z2859 24)⟩⟩,⟨⟨(R u43 Z530 43),Z4296,(R u43 Z530 43),(R u43 Z530 43)⟩,⟨(R u29 Z1576 29),(R Z5156 u78 78),(R u29 Z1576 29),(R u29 Z1576 29)⟩,⟨(R u107 Z2273 107),(R Z6885 u16 16),(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨Z3092,Z7580,Z3092,Z3092⟩⟩,⟨⟨(R Z930 u90 90),(R (R Z4746 u12 12) u76 76),(R Z930 u90 90),(R Z930 u90 90)⟩,⟨(R u43 Z1789 43),Z5295,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R Z2486 u128 128),(R (R Z7081 u64 64) u128 128),(R Z2486 u128 128),(R Z2486 u128 128)⟩,⟨Z3451,(R (R Z7762 u64 64) u128 128),Z3451,Z3451⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3547,(R (R (R (R Z7793 u30 30) u64 64) u118 118) u128 128),(R u65 Z21 65)⟩,⟨(R u24 Z995 24),Z4781,(R u24 Z995 24),(R u24 Z995 24)⟩,⟨Z1870,Z5451,Z1870,Z1870⟩,⟨Z2522,(R (R (R Z7144 u30 30) u64 64) u128 128),Z2522,Z2522⟩⟩,⟨⟨(R Z192 u76 76),Z3762,(R Z192 u76 76),(R Z192 u76 76)⟩,⟨(R u23 Z1159 23),(R (R Z4958 u12 12) u76 76),(R u23 Z1159 23),(R u23 Z1159 23)⟩,⟨Z2044,Z6058,Z2044,Z2044⟩,⟨(R u49 Z2687 49),Z7270,(R u49 Z2687 49),(R u49 Z2687 49)⟩⟩,⟨⟨(R u24 Z356 24),(R (R Z4083 u12 12) u76 76),(R u24 Z356 24),(R u24 Z356 24)⟩,⟨Z1404,(R Z5058 u78 78),Z1404,Z1404⟩,⟨Z2195,(R Z6715 u16 16),Z2195,Z2195⟩,⟨(R u26 Z2959 26),(R (R Z7422 u64 64) u128 128),(R u26 Z2959 26),(R u26 Z2959 26)⟩⟩,⟨⟨(R Z696 u30 30),Z4586,(R Z696 u30 30),(R Z696 u30 30)⟩,⟨Z1617,(R Z5176 u78 78),Z1617,Z1617⟩,⟨(R u109 Z2323 109),(R Z6937 u30 30),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R Z3153 u93 93),(R (R Z7622 u64 64) u128 128),(R Z3153 u93 93),(R Z3153 u93 93)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3613,Z7834,(R u1 Z39 1)⟩,⟨Z1030,Z4866,Z1030,Z1030⟩,⟨(R u45 Z1892 45),Z5669,(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R u113 Z2558 113),(R Z7178 u16 16),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R u65 Z239 65),Z3831,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u24 Z1214 24),(R (R Z5000 u12 12) u76 76),(R u24 Z1214 24),(R u24 Z1214 24)⟩,⟨Z2061,(R Z6234 u16 16),Z2061,Z2061⟩,⟨Z2759,(R Z7302 u16 16),Z2759,Z2759⟩⟩,⟨⟨Z397,(R (R Z4112 u12 12) u76 76),Z397,Z397⟩,⟨(R u26 Z1428 26),(R Z5083 u78 78),(R u26 Z1428 26),(R u26 Z1428 26)⟩,⟨(R u43 Z2218 43),(R Z6766 u16 16),(R u43 Z2218 43),(R u43 Z2218 43)⟩,⟨(R Z2997 u90 90),(R (R (R Z7460 u30 30) u64 64) u128 128),(R Z2997 u90 90),(R Z2997 u90 90)⟩⟩,⟨⟨Z773,Z4648,Z773,Z773⟩,⟨(R Z1674 u128 128),Z5203,(R Z1674 u128 128),(R Z1674 u128 128)⟩,⟨(R u45 Z2339 45),(R Z6997 u118 118),(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨Z3211,(R (R (R Z7704 u30 30) u64 64) u128 128),Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3658,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z1093 u93 93),(R (R (R Z4917 u12 12) u76 76) u78 78),(R Z1093 u93 93),(R Z1093 u93 93)⟩,⟨Z1964,Z5769,Z1964,Z1964⟩,⟨Z2633,Z7208,Z2633,Z2633⟩⟩,⟨⟨Z277,Z3879,Z277,Z277⟩,⟨(R u26 Z1311 26),(R (R Z5026 u12 12) u76 76),(R u26 Z1311 26),(R u26 Z1311 26)⟩,⟨Z2082,(R (R Z6346 u64 64) u128 128),Z2082,Z2082⟩,⟨(R Z2836 u87 87),(R Z7330 u16 16),(R Z2836 u87 87),(R Z2836 u87 87)⟩⟩,⟨⟨Z477,(R Z4170 u78 78),Z477,Z477⟩,⟨(R (R u29 Z1490 29) u30 30),(R Z5133 u78 78),(R (R u29 Z1490 29) u30 30),(R (R u29 Z1490 29) u30 30)⟩,⟨(R u107 Z2240 107),(R (R Z6847 u64 64) u128 128),(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R u107 Z3045 107),(R Z7531 u30 30),(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4726,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1770,Z5257,Z1770,Z1770⟩,⟨Z2435,Z7043,Z2435,Z2435⟩,⟨Z3328,Z7741,Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),Z3713,(R Z162 u12 12),(R Z162 u12 12)⟩,⟨(R Z1142 u88 88),(R (R Z4936 u12 12) u76 76),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z1996,Z5814,Z1996,Z1996⟩,⟨Z2666,Z7249,Z2666,Z2666⟩⟩,⟨⟨(R u23 Z314 23),Z4036,(R u23 Z314 23),(R u23 Z314 23)⟩,⟨Z1383,(R (R Z5042 u12 12) u76 76),Z1383,Z1383⟩,⟨Z2098,(R (R Z6586 u30 30) u118 118),Z2098,Z2098⟩,⟨(R (R (R Z2888 u88 88) u118 118) u128 128),(R Z7378 u16 16),(R (R (R Z2888 u88 88) u118 118) u128 128),(R (R (R Z2888 u88 88) u118 118) u128 128)⟩⟩,⟨⟨(R u107 Z554 107),Z4356,(R u107 Z554 107),(R u107 Z554 107)⟩,⟨(R u23 Z1580 23),(R Z5160 u78 78),(R u23 Z1580 23),(R u23 Z1580 23)⟩,⟨(R u45 Z2299 45),Z6893,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R Z3100 u128 128),Z7585,(R Z3100 u128 128),(R Z3100 u128 128)⟩⟩,⟨⟨(R Z934 u90 90),(R (R Z4750 u12 12) u76 76),(R Z934 u90 90),(R Z934 u90 90)⟩,⟨(R u107 Z1827 107),Z5303,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u49 Z2505 49),Z7092,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3456,(R Z7770 u30 30),Z3456,Z3456⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3569,Z7805,(R u65 Z25 65)⟩,⟨(R u24 Z1001 24),Z4812,(R u24 Z1001 24),(R u24 Z1001 24)⟩,⟨Z1876,Z5484,Z1876,Z1876⟩,⟨(R u49 Z2526 49),(R Z7154 u118 118),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R u1 Z200 1),Z3767,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u23 Z1167 23),(R (R Z4962 u12 12) u76 76),(R u23 Z1167 23),(R u23 Z1167 23)⟩,⟨Z2049,Z6137,Z2049,Z2049⟩,⟨(R u113 Z2719 113),(R (R Z7277 u64 64) u128 128),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z366,(R (R Z4096 u12 12) u76 76),Z366,Z366⟩,⟨Z1410,(R Z5065 u78 78),Z1410,Z1410⟩,⟨Z2201,(R (R Z6730 u64 64) u128 128),Z2201,Z2201⟩,⟨(R u26 Z2966 26),(R Z7440 u118 118),(R u26 Z2966 26),(R u26 Z2966 26)⟩⟩,⟨⟨(R Z747 u16 16),Z4600,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R (R Z1622 u87 87) u93 93),(R Z5182 u78 78),(R (R Z1622 u87 87) u93 93),(R (R Z1622 u87 87) u93 93)⟩,⟨(R u109 Z2327 109),(R (R Z6958 u64 64) u128 128),(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨(R (R Z3181 u30 30) u64 64),(R (R Z7631 u64 64) u128 128),(R (R Z3181 u30 30) u64 64),(R (R Z3181 u30 30) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3618,(R (R (R Z7845 u64 64) u118 118) u128 128),(R u1 Z43 1)⟩,⟨(R Z1037 u88 88),Z4899,(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨(R u109 Z1930 109),Z5688,(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R u49 Z2588 49),(R Z7183 u16 16),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z261,Z3860,Z261,Z261⟩,⟨(R u24 Z1221 24),(R (R Z5014 u12 12) u76 76),(R u24 Z1221 24),(R u24 Z1221 24)⟩,⟨Z2065,(R Z6252 u16 16),Z2065,Z2065⟩,⟨(R u23 Z2796 23),(R Z7307 u16 16),(R u23 Z2796 23),(R u23 Z2796 23)⟩⟩,⟨⟨(R Z404 u88 88),(R (R Z4120 u12 12) u76 76),(R Z404 u88 88),(R Z404 u88 88)⟩,⟨Z1446,(R Z5087 u78 78),Z1446,Z1446⟩,⟨(R u43 Z2224 43),Z6779,(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨(R u43 Z3009 43),(R (R Z7482 u64 64) u128 128),(R u43 Z3009 43),(R u43 Z3009 43)⟩⟩,⟨⟨Z811,Z4680,Z811,Z811⟩,⟨(R u49 (R u1 Z1688 1) 49),Z5214,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u109 Z2360 109),(R (R Z7005 u30 30) u118 118),(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨(R Z3236 u64 64),Z7710,(R Z3236 u64 64),(R Z3236 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3677,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u24 Z1098 24),(R (R Z4921 u12 12) u76 76),(R u24 Z1098 24),(R u24 Z1098 24)⟩,⟨Z1969,Z5774,Z1969,Z1969⟩,⟨Z2648,Z7216,Z2648,Z2648⟩⟩,⟨⟨Z289,Z3883,Z289,Z289⟩,⟨(R u26 Z1321 26),(R (R Z5030 u12 12) u76 76),(R u26 Z1321 26),(R u26 Z1321 26)⟩,⟨Z2086,(R (R Z6446 u64 64) u128 128),Z2086,Z2086⟩,⟨Z2840,(R Z7345 u16 16),Z2840,Z2840⟩⟩,⟨⟨(R (R Z507 u76 76) u78 78),(R Z4180 u78 78),(R (R Z507 u76 76) u78 78),(R (R Z507 u76 76) u78 78)⟩,⟨(R (R (R Z1568 u78 78) u90 90) u93 93),(R Z5148 u78 78),(R (R (R Z1568 u78 78) u90 90) u93 93),(R (R (R Z1568 u78 78) u90 90) u93 93)⟩,⟨(R u43 Z2244 43),(R Z6851 u30 30),(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨(R Z3073 u64 64),Z7554,(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z4735 u12 12) u76 76),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1775,Z5271,Z1775,Z1775⟩,⟨(R (R Z2459 u16 16) u64 64),(R (R Z7052 u64 64) u128 128),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨Z3353,Z7746,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R Z167 u12 12),Z3719,(R Z167 u12 12),(R Z167 u12 12)⟩,⟨(R Z1146 u118 118),(R (R Z4943 u12 12) u76 76),(R Z1146 u118 118),(R Z1146 u118 118)⟩,⟨Z2020,Z5842,Z2020,Z2020⟩,⟨Z2671,Z7254,Z2671,Z2671⟩⟩,⟨⟨Z331,(R (R (R Z4050 u12 12) u76 76) u78 78),Z331,Z331⟩,⟨Z1389,(R (R Z5046 u12 12) u76 76),Z1389,Z1389⟩,⟨(R u45 (R u43 Z2103 43) 45),(R (R (R Z6599 u30 30) u64 64) u128 128),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨(R (R (R Z2892 u88 88) u118 118) u128 128),(R (R (R Z7391 u16 16) u64 64) u128 128),(R (R (R Z2892 u88 88) u118 118) u128 128),(R (R (R Z2892 u88 88) u118 118) u128 128)⟩⟩,⟨⟨(R Z559 u76 76),Z4484,(R Z559 u76 76),(R Z559 u76 76)⟩,⟨(R u29 Z1584 29),(R Z5164 u78 78),(R u29 Z1584 29),(R u29 Z1584 29)⟩,⟨(R u45 Z2309 45),(R Z6901 u16 16),(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨(R Z3104 u128 128),(R Z7593 u118 118),(R Z3104 u128 128),(R Z3104 u128 128)⟩⟩,⟨⟨Z970,(R Z4756 u78 78),Z970,Z970⟩,⟨Z1837,Z5377,Z1837,Z1837⟩,⟨(R u113 Z2509 113),Z7101,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3463,(R Z7774 u30 30),Z3463,Z3463⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3575,(R Z7813 u118 118),(R u65 Z29 65)⟩,⟨(R u24 Z1008 24),Z4845,(R u24 Z1008 24),(R u24 Z1008 24)⟩,⟨Z1882,Z5496,Z1882,Z1882⟩,⟨(R u49 Z2530 49),(R Z7167 u118 118),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R u65 Z221 65),Z3799,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u24 (R u23 Z1205 23) 24),(R (R Z4992 u12 12) u76 76),(R u24 (R u23 Z1205 23) 24),(R u24 (R u23 Z1205 23) 24)⟩,⟨Z2053,Z6190,Z2053,Z2053⟩,⟨(R Z2731 u118 118),(R (R (R Z7289 u64 64) u118 118) u128 128),(R Z2731 u118 118),(R Z2731 u118 118)⟩⟩,⟨⟨Z381,(R (R Z4102 u12 12) u76 76),Z381,Z381⟩,⟨(R u26 Z1414 26),(R Z5069 u78 78),(R u26 Z1414 26),(R u26 Z1414 26)⟩,⟨Z2205,(R Z6739 u30 30),Z2205,Z2205⟩,⟨Z2983,Z7448,Z2983,Z2983⟩⟩,⟨⟨Z752,Z4616,Z752,Z752⟩,⟨(R u24 Z1630 24),(R Z5187 u78 78),(R u24 Z1630 24),(R u24 Z1630 24)⟩,⟨(R u45 Z2331 45),(R Z6967 u118 118),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3191,(R Z7693 u118 118),Z3191,Z3191⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3633,(R (R (R Z7851 u64 64) u118 118) u128 128),(R u65 Z63 65)⟩,⟨Z1042,(R (R (R Z4906 u12 12) u76 76) u78 78),Z1042,Z1042⟩,⟨Z1944,Z5699,Z1944,Z1944⟩,⟨(R u113 Z2605 113),Z7191,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z267,Z3866,Z267,Z267⟩,⟨Z1296,(R (R Z5018 u12 12) u76 76),Z1296,Z1296⟩,⟨Z2069,(R Z6266 u16 16),Z2069,Z2069⟩,⟨Z2816,(R (R (R Z7319 u16 16) u64 64) u128 128),Z2816,Z2816⟩⟩,⟨⟨(R u65 Z437 65),(R Z4144 u78 78),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R Z1461 u90 90),(R Z5096 u78 78),(R Z1461 u90 90),(R Z1461 u90 90)⟩,⟨(R u107 Z2228 107),Z6796,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R u107 Z3028 107),Z7491,(R u107 Z3028 107),(R u107 Z3028 107)⟩⟩,⟨⟨(R (R Z824 u76 76) u78 78),Z4696,(R (R Z824 u76 76) u78 78),(R (R Z824 u76 76) u78 78)⟩,⟨Z1731,Z5221,Z1731,Z1731⟩,⟨(R u45 (R u43 Z2383 43) 45),(R (R Z7021 u64 64) u128 128),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,⟨Z3255,(R (R (R Z7729 u64 64) u118 118) u128 128),Z3255,Z3255⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3684,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u24 Z1107 24),(R (R Z4928 u12 12) u76 76),(R u24 Z1107 24),(R u24 Z1107 24)⟩,⟨Z1982,Z5780,Z1982,Z1982⟩,⟨Z2654,Z7225,Z2654,Z2654⟩⟩,⟨⟨Z296,(R (R Z3976 u12 12) u76 76),Z296,Z296⟩,⟨(R (R u26 Z1328 26) u30 30),(R (R Z5034 u12 12) u76 76),(R (R u26 Z1328 26) u30 30),(R (R u26 Z1328 26) u30 30)⟩,⟨Z2090,(R (R Z6530 u64 64) u128 128),Z2090,Z2090⟩,⟨(R u24 Z2847 24),(R Z7360 u16 16),(R u24 Z2847 24),(R u24 Z2847 24)⟩⟩,⟨⟨(R (R (R Z511 u76 76) u78 78) u90 90),Z4216,(R (R (R Z511 u76 76) u78 78) u90 90),(R (R (R Z511 u76 76) u78 78) u90 90)⟩,⟨Z1572,(R Z5152 u78 78),Z1572,Z1572⟩,⟨(R u43 Z2250 43),(R (R Z6868 u64 64) u128 128),(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨(R Z3077 u64 64),(R (R (R Z7563 u64 64) u118 118) u128 128),(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩,⟨⟨Z906,(R (R Z4742 u12 12) u76 76),Z906,Z906⟩,⟨Z1780,Z5276,Z1780,Z1780⟩,⟨(R Z2482 u128 128),(R Z7065 u16 16),(R Z2482 u128 128),(R Z2482 u128 128)⟩,⟨Z3373,(R Z7755 u118 118),Z3373,Z3373⟩⟩⟩,⟨⟨⟨Z179,Z3738,Z179,Z179⟩,⟨(R u24 (R u23 Z1151 23) 24),(R (R Z4947 u12 12) u76 76),(R u24 (R u23 Z1151 23) 24),(R u24 (R u23 Z1151 23) 24)⟩,⟨Z2028,Z5856,Z2028,Z2028⟩,⟨Z2675,(R Z7259 u30 30),Z2675,Z2675⟩⟩,⟨⟨(R Z347 u87 87),(R (R Z4058 u12 12) u76 76),(R Z347 u87 87),(R Z347 u87 87)⟩,⟨Z1393,(R (R Z5050 u12 12) u76 76),Z1393,Z1393⟩,⟨(R u109 (R u107 Z2141 107) 109),Z6629,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨(R u113 Z2928 113),Z7401,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4556,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u29 Z1588 29),(R Z5168 u78 78),(R u29 Z1588 29),(R u29 Z1588 29)⟩,⟨(R u109 Z2313 109),(R (R Z6916 u64 64) u128 128),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R u45 (R u29 Z3121 29) 45),(R Z7599 u30 30),(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨(R Z985 u87 87),(R Z4761 u78 78),(R Z985 u87 87),(R Z985 u87 87)⟩,⟨Z1856,Z5405,Z1856,Z1856⟩,⟨(R u113 Z2513 113),(R Z7119 u30 30),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3488,(R (R Z7778 u30 30) u118 118),Z3488,Z3488⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3498,(R (R (R Z7786 u30 30) u64 64) u128 128),(R u1 Z18 1)⟩,⟨Z992,(R Z4767 u78 78),Z992,Z992⟩,⟨Z1864,Z5448,Z1864,Z1864⟩,⟨(R u113 Z2518 113),(R Z7137 u30 30),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R Z189 u76 76),Z3759,(R Z189 u76 76),(R Z189 u76 76)⟩,⟨(R u24 (R u23 Z1156 23) 24),(R (R Z4954 u12 12) u76 76),(R u24 (R u23 Z1156 23) 24),(R u24 (R u23 Z1156 23) 24)⟩,⟨Z2038,(R (R Z5950 u64 64) u128 128),Z2038,Z2038⟩,⟨Z2680,Z7265,Z2680,Z2680⟩⟩,⟨⟨(R Z352 u87 87),(R (R Z4076 u12 12) u76 76),(R Z352 u87 87),(R Z352 u87 87)⟩,⟨Z1399,(R (R Z5055 u12 12) u76 76),Z1399,Z1399⟩,⟨Z2177,(R Z6694 u118 118),Z2177,Z2177⟩,⟨Z2949,(R Z7414 u30 30),Z2949,Z2949⟩⟩,⟨⟨(R Z693 u16 16),Z4576,(R Z693 u16 16),(R Z693 u16 16)⟩,⟨Z1604,(R Z5173 u78 78),Z1604,Z1604⟩,⟨(R u109 Z2319 109),(R (R Z6928 u16 16) u118 118),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R u109 Z3139 109),(R (R Z7611 u64 64) u128 128),(R u109 Z3139 109),(R u109 Z3139 109)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3593,(R (R Z7826 u64 64) u128 128),(R u1 Z36 1)⟩,⟨Z1024,Z4863,Z1024,Z1024⟩,⟨Z1888,Z5663,Z1888,Z1888⟩,⟨(R u113 Z2552 113),(R Z7174 u16 16),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3817,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u24 (R u23 Z1210 23) 24),(R (R Z4997 u12 12) u76 76),(R u24 (R u23 Z1210 23) 24),(R u24 (R u23 Z1210 23) 24)⟩,⟨Z2058,(R Z6218 u118 118),Z2058,Z2058⟩,⟨Z2756,(R Z7297 u16 16),Z2756,Z2756⟩⟩,⟨⟨Z390,(R (R Z4109 u12 12) u76 76),Z390,Z390⟩,⟨Z1422,(R Z5078 u78 78),Z1422,Z1422⟩,⟨(R u43 Z2214 43),Z6754,(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨(R Z2994 u90 90),(R (R Z7457 u30 30) u118 118),(R Z2994 u90 90),(R Z2994 u90 90)⟩⟩,⟨⟨Z764,Z4636,Z764,Z764⟩,⟨Z1663,(R Z5192 u78 78),Z1663,Z1663⟩,⟨(R u45 Z2336 45),(R Z6988 u118 118),(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨(R (R Z3208 u118 118) u128 128),(R (R Z7701 u30 30) u118 118),(R (R Z3208 u118 118) u128 128),(R (R Z3208 u118 118) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3653,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R (R Z1089 u87 87) u93 93),(R (R (R Z4914 u12 12) u76 76) u78 78),(R (R Z1089 u87 87) u93 93),(R (R Z1089 u87 87) u93 93)⟩,⟨Z1956,Z5764,Z1956,Z1956⟩,⟨(R u113 Z2617 113),(R (R Z7201 u64 64) u128 128),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z272,Z3876,Z272,Z272⟩,⟨(R Z1306 u93 93),(R (R Z5023 u12 12) u76 76),(R Z1306 u93 93),(R Z1306 u93 93)⟩,⟨Z2079,(R (R (R Z6289 u16 16) u64 64) u128 128),Z2079,Z2079⟩,⟨Z2830,(R Z7327 u16 16),Z2830,Z2830⟩⟩,⟨⟨Z459,(R Z4160 u78 78),Z459,Z459⟩,⟨(R (R u29 Z1487 29) u30 30),(R Z5129 u78 78),(R (R u29 Z1487 29) u30 30),(R (R u29 Z1487 29) u30 30)⟩,⟨(R u107 Z2234 107),(R (R Z6817 u64 64) u128 128),(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R u107 Z3041 107),Z7526,(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨(R (R Z829 u76 76) u78 78),Z4712,(R (R Z829 u76 76) u78 78),(R (R Z829 u76 76) u78 78)⟩,⟨Z1756,Z5253,Z1756,Z1756⟩,⟨(R u109 (R u107 Z2419 107) 109),(R (R Z7035 u64 64) u128 128),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,⟨Z3263,(R Z7736 u30 30),Z3263,Z3263⟩⟩⟩,⟨⟨⟨Z139,Z3708,Z139,Z139⟩,⟨Z1127,(R (R Z4933 u12 12) u76 76),Z1127,Z1127⟩,⟨(R Z1993 u118 118),Z5786,(R Z1993 u118 118),(R Z1993 u118 118)⟩,⟨Z2663,(R Z7244 u118 118),Z2663,Z2663⟩⟩,⟨⟨(R u23 Z308 23),Z4004,(R u23 Z308 23),(R u23 Z308 23)⟩,⟨Z1371,(R (R Z5039 u12 12) u76 76),Z1371,Z1371⟩,⟨Z2095,(R (R Z6568 u64 64) u128 128),Z2095,Z2095⟩,⟨(R Z2861 u64 64),(R Z7372 u16 16),(R Z2861 u64 64),(R Z2861 u64 64)⟩⟩,⟨⟨(R u43 Z531 43),Z4322,(R u43 Z531 43),(R u43 Z531 43)⟩,⟨(R u23 Z1577 23),(R Z5157 u78 78),(R u23 Z1577 23),(R u23 Z1577 23)⟩,⟨(R u107 Z2274 107),Z6887,(R u107 Z2274 107),(R u107 Z2274 107)⟩,⟨Z3093,Z7581,Z3093,Z3093⟩⟩,⟨⟨(R Z931 u90 90),(R (R Z4747 u12 12) u76 76),(R Z931 u90 90),(R Z931 u90 90)⟩,⟨(R u107 Z1815 107),Z5298,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u49 Z2490 49),Z7085,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3452,(R Z7764 u118 118),Z3452,Z3452⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3563,(R (R (R Z7795 u30 30) u64 64) u128 128),(R u65 Z22 65)⟩,⟨(R u24 Z996 24),Z4801,(R u24 Z996 24),(R u24 Z996 24)⟩,⟨Z1873,Z5453,Z1873,Z1873⟩,⟨(R u49 Z2523 49),Z7146,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R Z193 u76 76),Z3763,(R Z193 u76 76),(R Z193 u76 76)⟩,⟨(R u23 Z1160 23),(R (R Z4959 u12 12) u76 76),(R u23 Z1160 23),(R u23 Z1160 23)⟩,⟨Z2046,Z6062,Z2046,Z2046⟩,⟨(R u49 Z2688 49),(R (R Z7271 u64 64) u128 128),(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨(R u24 Z359 24),(R (R Z4084 u12 12) u76 76),(R u24 Z359 24),(R u24 Z359 24)⟩,⟨Z1407,(R Z5061 u78 78),Z1407,Z1407⟩,⟨Z2196,Z6717,Z2196,Z2196⟩,⟨(R u26 Z2961 26),Z7434,(R u26 Z2961 26),(R u26 Z2961 26)⟩⟩,⟨⟨(R (R Z697 u16 16) u30 30),Z4588,(R (R Z697 u16 16) u30 30),(R (R Z697 u16 16) u30 30)⟩,⟨(R (R Z1619 u87 87) u93 93),(R Z5177 u78 78),(R (R Z1619 u87 87) u93 93),(R (R Z1619 u87 87) u93 93)⟩,⟨(R u109 Z2324 109),(R Z6942 u118 118),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3158,(R (R Z7626 u64 64) u128 128),Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3614,(R (R Z7836 u64 64) u128 128),(R u1 Z40 1)⟩,⟨Z1031,Z4867,Z1031,Z1031⟩,⟨(R u109 Z1918 109),Z5671,(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R Z2574 u118 118),(R (R Z7179 u16 16) u30 30),(R Z2574 u118 118),(R Z2574 u118 118)⟩⟩,⟨⟨Z244,Z3854,Z244,Z244⟩,⟨(R u24 Z1217 24),(R (R Z5001 u12 12) u76 76),(R u24 Z1217 24),(R u24 Z1217 24)⟩,⟨Z2062,(R Z6236 u16 16),Z2062,Z2062⟩,⟨Z2760,(R (R Z7303 u16 16) u118 118),Z2760,Z2760⟩⟩,⟨⟨(R Z400 u88 88),(R (R Z4114 u12 12) u76 76),(R Z400 u88 88),(R Z400 u88 88)⟩,⟨Z1431,(R Z5084 u78 78),Z1431,Z1431⟩,⟨(R u43 Z2221 43),(R Z6769 u16 16),(R u43 Z2221 43),(R u43 Z2221 43)⟩,⟨(R Z2998 u90 90),Z7466,(R Z2998 u90 90),(R Z2998 u90 90)⟩⟩,⟨⟨Z774,Z4656,Z774,Z774⟩,⟨(R (R Z1675 u88 88) u128 128),Z5205,(R (R Z1675 u88 88) u128 128),(R (R Z1675 u88 88) u128 128)⟩,⟨(R u109 Z2356 109),(R (R Z7000 u64 64) u128 128),(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨(R Z3232 u64 64),Z7705,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3671,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R (R Z1094 u87 87) u93 93),(R (R (R Z4918 u12 12) u76 76) u78 78),(R (R Z1094 u87 87) u93 93),(R (R Z1094 u87 87) u93 93)⟩,⟨Z1965,Z5770,Z1965,Z1965⟩,⟨Z2645,(R Z7211 u118 118),Z2645,Z2645⟩⟩,⟨⟨Z283,Z3880,Z283,Z283⟩,⟨(R u26 Z1315 26),(R (R Z5027 u12 12) u76 76),(R u26 Z1315 26),(R u26 Z1315 26)⟩,⟨Z2083,(R (R Z6348 u64 64) u128 128),Z2083,Z2083⟩,⟨(R Z2837 u87 87),(R (R (R Z7331 u16 16) u64 64) u128 128),(R Z2837 u87 87),(R Z2837 u87 87)⟩⟩,⟨⟨(R u26 Z478 26),(R Z4172 u78 78),(R u26 Z478 26),(R u26 Z478 26)⟩,⟨(R (R u29 Z1491 29) u30 30),(R Z5135 u78 78),(R (R u29 Z1491 29) u30 30),(R (R u29 Z1491 29) u30 30)⟩,⟨(R u107 Z2241 107),(R Z6848 u30 30),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z3047,(R (R (R Z7538 u30 30) u64 64) u128 128),Z3047,Z3047⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4732,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1771,Z5268,Z1771,Z1771⟩,⟨(R Z2456 u64 64),(R Z7044 u30 30),(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨Z3337,Z7743,Z3337,Z3337⟩⟩⟩,⟨⟨⟨Z164,Z3715,Z164,Z164⟩,⟨(R (R Z1143 u88 88) u118 118),(R (R Z4937 u12 12) u76 76),(R (R Z1143 u88 88) u118 118),(R (R Z1143 u88 88) u118 118)⟩,⟨Z2006,Z5830,Z2006,Z2006⟩,⟨Z2667,Z7250,Z2667,Z2667⟩⟩,⟨⟨(R u23 Z320 23),Z4040,(R u23 Z320 23),(R u23 Z320 23)⟩,⟨Z1385,(R (R Z5043 u12 12) u76 76),Z1385,Z1385⟩,⟨Z2099,(R Z6594 u30 30),Z2099,Z2099⟩,⟨(R (R Z2889 u88 88) u118 118),(R (R (R Z7382 u16 16) u64 64) u128 128),(R (R Z2889 u88 88) u118 118),(R (R Z2889 u88 88) u118 118)⟩⟩,⟨⟨(R u107 Z556 107),Z4360,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨(R u23 Z1581 23),(R Z5161 u78 78),(R u23 Z1581 23),(R u23 Z1581 23)⟩,⟨(R u45 Z2300 45),Z6895,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R Z3101 u128 128),Z7586,(R Z3101 u128 128),(R Z3101 u128 128)⟩⟩,⟨⟨(R u23 Z941 23),(R Z4751 u78 78),(R u23 Z941 23),(R u23 Z941 23)⟩,⟨(R u107 Z1828 107),Z5306,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u113 Z2506 113),(R (R Z7094 u64 64) u128 128),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3458,(R Z7771 u30 30),Z3458,Z3458⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3570,(R (R Z7807 u64 64) u128 128),(R u65 Z26 65)⟩,⟨(R u24 Z1002 24),Z4839,(R u24 Z1002 24),(R u24 Z1002 24)⟩,⟨Z1877,Z5487,Z1877,Z1877⟩,⟨(R u49 Z2527 49),Z7160,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨(R u1 Z201 1),Z3773,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u24 (R u23 Z1202 23) 24),(R (R Z4963 u12 12) u76 76),(R u24 (R u23 Z1202 23) 24),(R u24 (R u23 Z1202 23) 24)⟩,⟨Z2050,Z6148,Z2050,Z2050⟩,⟨(R u113 Z2720 113),Z7281,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u24 Z369 24),(R (R Z4098 u12 12) u76 76),(R u24 Z369 24),(R u24 Z369 24)⟩,⟨Z1411,(R Z5066 u78 78),Z1411,Z1411⟩,⟨Z2202,(R Z6732 u16 16),Z2202,Z2202⟩,⟨Z2973,Z7442,Z2973,Z2973⟩⟩,⟨⟨(R Z748 u16 16),Z4604,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R Z1623 u87 87),(R Z5184 u78 78),(R Z1623 u87 87),(R Z1623 u87 87)⟩,⟨(R u109 Z2328 109),Z6960,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R (R Z3182 u30 30) u64 64),(R (R Z7632 u64 64) u128 128),(R (R Z3182 u30 30) u64 64),(R (R Z3182 u30 30) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3619,(R (R Z7847 u64 64) u128 128),(R u1 Z44 1)⟩,⟨(R Z1038 u88 88),Z4900,(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨(R u109 Z1931 109),Z5690,(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R u113 Z2602 113),(R (R Z7184 u16 16) u118 118),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z262,Z3861,Z262,Z262⟩,⟨(R u24 Z1227 24),(R (R Z5015 u12 12) u76 76),(R u24 Z1227 24),(R u24 Z1227 24)⟩,⟨Z2066,(R Z6254 u16 16),Z2066,Z2066⟩,⟨(R u23 Z2797 23),(R (R Z7311 u16 16) u30 30),(R u23 Z2797 23),(R u23 Z2797 23)⟩⟩,⟨⟨(R Z405 u88 88),(R Z4124 u78 78),(R Z405 u88 88),(R Z405 u88 88)⟩,⟨Z1448,(R Z5090 u78 78),Z1448,Z1448⟩,⟨(R u43 Z2225 43),Z6783,(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨(R u43 Z3015 43),(R (R (R Z7485 u64 64) u118 118) u128 128),(R u43 Z3015 43),(R u43 Z3015 43)⟩⟩,⟨⟨Z812,Z4684,Z812,Z812⟩,⟨(R u113 (R u65 Z1714 65) 113),Z5217,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u109 Z2361 109),(R Z7007 u30 30),(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3237,(R (R Z7711 u64 64) u128 128),Z3237,Z3237⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3680,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u24 Z1099 24),(R (R Z4922 u12 12) u76 76),(R u24 Z1099 24),(R u24 Z1099 24)⟩,⟨Z1970,Z5776,Z1970,Z1970⟩,⟨Z2650,Z7217,Z2650,Z2650⟩⟩,⟨⟨Z292,Z3884,Z292,Z292⟩,⟨(R u26 Z1322 26),(R (R Z5031 u12 12) u76 76),(R u26 Z1322 26),(R u26 Z1322 26)⟩,⟨Z2087,(R Z6498 u30 30),Z2087,Z2087⟩,⟨Z2841,(R (R (R Z7352 u16 16) u64 64) u128 128),Z2841,Z2841⟩⟩,⟨⟨(R (R (R Z508 u76 76) u78 78) u90 90),(R Z4184 u78 78),(R (R (R Z508 u76 76) u78 78) u90 90),(R (R (R Z508 u76 76) u78 78) u90 90)⟩,⟨(R (R Z1569 u78 78) u93 93),(R Z5149 u78 78),(R (R Z1569 u78 78) u93 93),(R (R Z1569 u78 78) u93 93)⟩,⟨(R u43 Z2245 43),(R (R (R Z6855 u30 30) u64 64) u128 128),(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨(R Z3074 u64 64),(R (R Z7556 u64 64) u128 128),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z4736 u12 12) u76 76),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1776,Z5273,Z1776,Z1776⟩,⟨(R (R Z2460 u16 16) u64 64),(R Z7054 u16 16),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,⟨Z3357,(R (R Z7747 u64 64) u128 128),Z3357,Z3357⟩⟩⟩,⟨⟨⟨Z173,Z3721,Z173,Z173⟩,⟨(R (R Z1147 u88 88) u118 118),(R (R Z4944 u12 12) u76 76),(R (R Z1147 u88 88) u118 118),(R (R Z1147 u88 88) u118 118)⟩,⟨Z2021,Z5853,Z2021,Z2021⟩,⟨Z2672,Z7255,Z2672,Z2672⟩⟩,⟨⟨Z333,(R (R (R Z4052 u12 12) u76 76) u78 78),Z333,Z333⟩,⟨Z1390,(R (R Z5047 u12 12) u76 76),Z1390,Z1390⟩,⟨(R u109 (R u107 Z2129 107) 109),(R (R (R Z6600 u30 30) u64 64) u128 128),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨(R u49 Z2902 49),(R (R (R (R Z7394 u16 16) u64 64) u118 118) u128 128),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨Z618,Z4494,Z618,Z618⟩,⟨(R u29 Z1585 29),(R Z5165 u78 78),(R u29 Z1585 29),(R u29 Z1585 29)⟩,⟨(R u45 Z2310 45),Z6904,(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨Z3105,Z7595,Z3105,Z3105⟩⟩,⟨⟨Z971,(R Z4758 u78 78),Z971,Z971⟩,⟨Z1849,Z5378,Z1849,Z1849⟩,⟨(R u113 Z2510 113),Z7104,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3464,(R (R (R Z7775 u30 30) u64 64) u128 128),Z3464,Z3464⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3578,(R (R Z7816 u64 64) u128 128),(R u65 Z30 65)⟩,⟨Z1017,Z4846,Z1017,Z1017⟩,⟨Z1884,Z5499,Z1884,Z1884⟩,⟨(R u49 Z2531 49),(R (R (R Z7169 u64 64) u118 118) u128 128),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R u65 Z225 65),Z3800,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u24 (R u23 Z1206 23) 24),(R (R Z4993 u12 12) u76 76),(R u24 (R u23 Z1206 23) 24),(R u24 (R u23 Z1206 23) 24)⟩,⟨Z2054,Z6194,Z2054,Z2054⟩,⟨Z2748,(R (R Z7291 u64 64) u128 128),Z2748,Z2748⟩⟩,⟨⟨Z383,(R (R Z4103 u12 12) u76 76),Z383,Z383⟩,⟨(R u26 Z1415 26),(R Z5070 u78 78),(R u26 Z1415 26),(R u26 Z1415 26)⟩,⟨Z2206,Z6740,Z2206,Z2206⟩,⟨Z2984,Z7451,Z2984,Z2984⟩⟩,⟨⟨Z753,Z4618,Z753,Z753⟩,⟨(R (R (R Z1648 u16 16) u30 30) u64 64),(R Z5188 u78 78),(R (R (R Z1648 u16 16) u30 30) u64 64),(R (R (R Z1648 u16 16) u30 30) u64 64)⟩,⟨(R u45 Z2332 45),Z6969,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3203,Z7694,Z3203,Z3203⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3635,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u29 (R u23 Z1044 23) 29),(R (R (R Z4909 u12 12) u76 76) u78 78),(R u29 (R u23 Z1044 23) 29),(R u29 (R u23 Z1044 23) 29)⟩,⟨Z1947,Z5701,Z1947,Z1947⟩,⟨(R u113 Z2612 113),Z7192,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z268,Z3868,Z268,Z268⟩,⟨(R (R Z1301 u90 90) u93 93),(R (R Z5019 u12 12) u76 76),(R (R Z1301 u90 90) u93 93),(R (R Z1301 u90 90) u93 93)⟩,⟨Z2072,(R (R Z6278 u16 16) u118 118),Z2072,Z2072⟩,⟨Z2818,(R Z7321 u16 16),Z2818,Z2818⟩⟩,⟨⟨(R u65 Z440 65),(R Z4152 u78 78),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R (R Z1462 u76 76) u90 90),(R Z5098 u78 78),(R (R Z1462 u76 76) u90 90),(R (R Z1462 u76 76) u90 90)⟩,⟨(R u107 Z2229 107),(R Z6797 u30 30),(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨(R u107 Z3031 107),(R (R Z7500 u64 64) u128 128),(R u107 Z3031 107),(R u107 Z3031 107)⟩⟩,⟨⟨(R (R Z825 u76 76) u78 78),Z4700,(R (R Z825 u76 76) u78 78),(R (R Z825 u76 76) u78 78)⟩,⟨Z1742,Z5248,Z1742,Z1742⟩,⟨(R u45 (R u43 Z2393 43) 45),(R (R Z7026 u64 64) u128 128),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨(R Z3258 u128 128),(R (R Z7731 u64 64) u128 128),(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3686,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u24 Z1108 24),(R (R Z4929 u12 12) u76 76),(R u24 Z1108 24),(R u24 Z1108 24)⟩,⟨Z1987,Z5782,Z1987,Z1987⟩,⟨Z2659,(R (R Z7226 u64 64) u128 128),Z2659,Z2659⟩⟩,⟨⟨(R Z297 u78 78),(R Z3978 u78 78),(R Z297 u78 78),(R Z297 u78 78)⟩,⟨(R (R u26 Z1329 26) u30 30),(R (R Z5035 u12 12) u76 76),(R (R u26 Z1329 26) u30 30),(R (R u26 Z1329 26) u30 30)⟩,⟨Z2091,(R (R Z6532 u64 64) u128 128),Z2091,Z2091⟩,⟨(R u24 Z2850 24),(R (R (R Z7361 u16 16) u64 64) u128 128),(R u24 Z2850 24),(R u24 Z2850 24)⟩⟩,⟨⟨Z512,Z4220,Z512,Z512⟩,⟨(R u29 Z1573 29),(R Z5153 u78 78),(R u29 Z1573 29),(R u29 Z1573 29)⟩,⟨(R u107 Z2269 107),(R (R Z6873 u64 64) u128 128),(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨(R Z3078 u64 64),(R (R Z7566 u64 64) u128 128),(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩,⟨⟨Z921,(R (R Z4743 u12 12) u76 76),Z921,Z921⟩,⟨Z1781,Z5279,Z1781,Z1781⟩,⟨Z2483,(R Z7066 u16 16),Z2483,Z2483⟩,⟨Z3375,(R (R Z7758 u64 64) u128 128),Z3375,Z3375⟩⟩⟩,⟨⟨⟨Z180,Z3739,Z180,Z180⟩,⟨(R u24 (R u23 Z1152 23) 24),(R (R Z4948 u12 12) u76 76),(R u24 (R u23 Z1152 23) 24),(R u24 (R u23 Z1152 23) 24)⟩,⟨Z2029,Z5858,Z2029,Z2029⟩,⟨Z2676,(R Z7260 u30 30),Z2676,Z2676⟩⟩,⟨⟨Z348,(R (R Z4060 u12 12) u76 76),Z348,Z348⟩,⟨Z1394,(R (R Z5051 u12 12) u76 76),Z1394,Z1394⟩,⟨Z2155,(R Z6638 u118 118),Z2155,Z2155⟩,⟨(R u113 Z2934 113),(R Z7402 u30 30),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u109 Z657 109),Z4558,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨(R u23 Z1589 23),(R Z5169 u78 78),(R u23 Z1589 23),(R u23 Z1589 23)⟩,⟨(R u109 Z2314 109),(R Z6917 u16 16),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R u45 (R u29 Z3124 29) 45),(R (R Z7601 u30 30) u118 118),(R u45 (R u29 Z3124 29) 45),(R u45 (R u29 Z3124 29) 45)⟩⟩,⟨⟨Z986,(R Z4763 u78 78),Z986,Z986⟩,⟨Z1858,Z5408,Z1858,Z1858⟩,⟨(R u113 Z2514 113),Z7121,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3489,(R (R (R Z7781 u30 30) u64 64) u128 128),Z3489,Z3489⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3545,(R (R (R Z7790 u30 30) u64 64) u128 128),(R u65 Z19 65)⟩,⟨Z993,Z4772,Z993,Z993⟩,⟨Z1866,Z5449,Z1866,Z1866⟩,⟨(R u113 Z2519 113),(R Z7139 u30 30),(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z190,Z3760,Z190,Z190⟩,⟨(R u24 (R u23 Z1157 23) 24),(R (R Z4956 u12 12) u76 76),(R u24 (R u23 Z1157 23) 24),(R u24 (R u23 Z1157 23) 24)⟩,⟨Z2041,Z6034,Z2041,Z2041⟩,⟨Z2681,Z7267,Z2681,Z2681⟩⟩,⟨⟨Z353,(R (R Z4081 u12 12) u76 76),Z353,Z353⟩,⟨Z1401,(R (R Z5056 u12 12) u76 76),Z1401,Z1401⟩,⟨Z2178,(R (R (R Z6697 u64 64) u118 118) u128 128),Z2178,Z2178⟩,⟨(R u26 Z2956 26),Z7415,(R u26 Z2956 26),(R u26 Z2956 26)⟩⟩,⟨⟨(R (R Z694 u16 16) u30 30),Z4580,(R (R Z694 u16 16) u30 30),(R (R Z694 u16 16) u30 30)⟩,⟨Z1605,(R Z5174 u78 78),Z1605,Z1605⟩,⟨(R u109 Z2320 109),(R (R (R Z6931 u16 16) u64 64) u128 128),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R u109 Z3143 109),(R (R Z7617 u64 64) u128 128),(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3595,(R (R (R Z7829 u64 64) u118 118) u128 128),(R u1 Z37 1)⟩,⟨Z1025,Z4864,Z1025,Z1025⟩,⟨Z1889,Z5665,Z1889,Z1889⟩,⟨(R u113 Z2556 113),(R Z7175 u16 16),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3829,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u24 (R u23 Z1211 23) 24),(R (R Z4998 u12 12) u76 76),(R u24 (R u23 Z1211 23) 24),(R u24 (R u23 Z1211 23) 24)⟩,⟨Z2059,(R (R Z6230 u64 64) u128 128),Z2059,Z2059⟩,⟨Z2757,(R (R Z7298 u16 16) u30 30),Z2757,Z2757⟩⟩,⟨⟨Z392,(R (R Z4110 u12 12) u76 76),Z392,Z392⟩,⟨(R u26 Z1424 26),(R Z5080 u78 78),(R u26 Z1424 26),(R u26 Z1424 26)⟩,⟨(R u43 Z2216 43),(R Z6755 u30 30),(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨(R Z2995 u90 90),(R Z7458 u30 30),(R Z2995 u90 90),(R Z2995 u90 90)⟩⟩,⟨⟨Z767,Z4640,Z767,Z767⟩,⟨(R Z1672 u88 88),Z5198,(R Z1672 u88 88),(R Z1672 u88 88)⟩,⟨(R u45 Z2337 45),(R (R Z6991 u64 64) u128 128),(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨(R Z3209 u118 118),(R Z7702 u30 30),(R Z3209 u118 118),(R Z3209 u118 118)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3654,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R (R Z1090 u87 87) u93 93),(R (R (R Z4915 u12 12) u76 76) u78 78),(R (R Z1090 u87 87) u93 93),(R (R Z1090 u87 87) u93 93)⟩,⟨Z1959,Z5765,Z1959,Z1959⟩,⟨Z2626,Z7205,Z2626,Z2626⟩⟩,⟨⟨Z273,Z3877,Z273,Z273⟩,⟨(R u26 Z1309 26),(R (R Z5024 u12 12) u76 76),(R u26 Z1309 26),(R u26 Z1309 26)⟩,⟨Z2080,(R (R (R Z6290 u16 16) u64 64) u128 128),Z2080,Z2080⟩,⟨Z2834,(R (R Z7328 u16 16) u118 118),Z2834,Z2834⟩⟩,⟨⟨(R u26 Z469 26),(R Z4166 u78 78),(R u26 Z469 26),(R u26 Z469 26)⟩,⟨(R (R u29 Z1488 29) u30 30),(R Z5130 u78 78),(R (R u29 Z1488 29) u30 30),(R (R u29 Z1488 29) u30 30)⟩,⟨(R u107 Z2238 107),Z6843,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R u107 Z3042 107),Z7529,(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4716,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1768,Z5255,Z1768,Z1768⟩,⟨(R u109 (R u107 Z2420 107) 109),(R (R Z7036 u64 64) u128 128),(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,⟨Z3317,(R (R Z7737 u30 30) u118 118),Z3317,Z3317⟩⟩⟩,⟨⟨⟨Z141,Z3710,Z141,Z141⟩,⟨Z1129,(R (R Z4934 u12 12) u76 76),Z1129,Z1129⟩,⟨(R Z1994 u118 118),Z5795,(R Z1994 u118 118),(R Z1994 u118 118)⟩,⟨Z2664,Z7246,Z2664,Z2664⟩⟩,⟨⟨Z309,Z4012,Z309,Z309⟩,⟨Z1381,(R (R Z5040 u12 12) u76 76),Z1381,Z1381⟩,⟨Z2096,(R Z6574 u30 30),Z2096,Z2096⟩,⟨Z2872,(R (R (R Z7376 u16 16) u64 64) u128 128),Z2872,Z2872⟩⟩,⟨⟨(R u43 Z532 43),Z4324,(R u43 Z532 43),(R u43 Z532 43)⟩,⟨Z1578,(R Z5158 u78 78),Z1578,Z1578⟩,⟨(R u107 Z2276 107),Z6891,(R u107 Z2276 107),(R u107 Z2276 107)⟩,⟨Z3094,Z7583,Z3094,Z3094⟩⟩,⟨⟨Z932,(R (R Z4748 u12 12) u76 76),Z932,Z932⟩,⟨(R u107 Z1818 107),Z5300,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u49 Z2491 49),Z7089,(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3454,(R (R (R Z7765 u64 64) u118 118) u128 128),Z3454,Z3454⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3564,(R (R (R Z7796 u30 30) u64 64) u128 128),(R u65 Z23 65)⟩,⟨Z999,Z4809,Z999,Z999⟩,⟨Z1874,Z5476,Z1874,Z1874⟩,⟨(R u49 Z2524 49),Z7149,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z194,Z3764,Z194,Z194⟩,⟨(R u23 Z1161 23),(R (R Z4960 u12 12) u76 76),(R u23 Z1161 23),(R u23 Z1161 23)⟩,⟨Z2047,Z6094,Z2047,Z2047⟩,⟨(R u49 Z2693 49),Z7272,(R u49 Z2693 49),(R u49 Z2693 49)⟩⟩,⟨⟨(R u24 Z363 24),(R (R Z4088 u12 12) u76 76),(R u24 Z363 24),(R u24 Z363 24)⟩,⟨Z1408,(R Z5063 u78 78),Z1408,Z1408⟩,⟨Z2197,Z6721,Z2197,Z2197⟩,⟨(R u26 Z2962 26),(R Z7435 u30 30),(R u26 Z2962 26),(R u26 Z2962 26)⟩⟩,⟨⟨Z724,Z4592,Z724,Z724⟩,⟨(R (R Z1620 u87 87) u93 93),(R Z5178 u78 78),(R (R Z1620 u87 87) u93 93),(R (R Z1620 u87 87) u93 93)⟩,⟨(R u109 Z2325 109),(R (R Z6945 u64 64) u128 128),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R Z3179 u64 64),(R Z7628 u118 118),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3615,(R (R (R Z7839 u64 64) u118 118) u128 128),(R u1 Z41 1)⟩,⟨Z1035,Z4872,Z1035,Z1035⟩,⟨(R u109 Z1924 109),Z5677,(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨(R u49 Z2576 49),(R Z7180 u16 16),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z247,Z3858,Z247,Z247⟩,⟨(R u24 Z1218 24),(R (R Z5012 u12 12) u76 76),(R u24 Z1218 24),(R u24 Z1218 24)⟩,⟨Z2063,(R Z6238 u16 16),Z2063,Z2063⟩,⟨Z2787,(R Z7305 u16 16),Z2787,Z2787⟩⟩,⟨⟨(R Z402 u88 88),(R (R Z4116 u12 12) u76 76),(R Z402 u88 88),(R Z402 u88 88)⟩,⟨(R Z1438 u12 12),(R Z5085 u78 78),(R Z1438 u12 12),(R Z1438 u12 12)⟩,⟨(R u43 Z2222 43),(R (R Z6770 u16 16) u30 30),(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨Z2999,(R (R Z7467 u64 64) u128 128),Z2999,Z2999⟩⟩,⟨⟨Z775,Z4674,Z775,Z775⟩,⟨(R (R Z1676 u88 88) u128 128),Z5210,(R (R Z1676 u88 88) u128 128),(R (R Z1676 u88 88) u128 128)⟩,⟨(R u109 Z2357 109),(R Z7001 u30 30),(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨(R Z3234 u64 64),Z7707,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3672,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1095,(R (R (R Z4919 u12 12) u76 76) u78 78),Z1095,Z1095⟩,⟨Z1967,Z5771,Z1967,Z1967⟩,⟨Z2646,Z7212,Z2646,Z2646⟩⟩,⟨⟨Z285,Z3881,Z285,Z285⟩,⟨(R u26 Z1316 26),(R (R Z5028 u12 12) u76 76),(R u26 Z1316 26),(R u26 Z1316 26)⟩,⟨Z2084,Z6372,Z2084,Z2084⟩,⟨(R Z2838 u87 87),(R Z7343 u16 16),(R Z2838 u87 87),(R Z2838 u87 87)⟩⟩,⟨⟨(R u26 Z479 26),(R Z4176 u78 78),(R u26 Z479 26),(R u26 Z479 26)⟩,⟨Z1560,(R Z5136 u78 78),Z1560,Z1560⟩,⟨Z2242,(R Z6849 u30 30),Z2242,Z2242⟩,⟨Z3052,(R (R Z7545 u64 64) u128 128),Z3052,Z3052⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R (R Z4733 u12 12) u76 76) u78 78),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1772,Z5269,Z1772,Z1772⟩,⟨(R Z2457 u16 16),Z7050,(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨Z3351,(R Z7744 u118 118),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R Z165 u12 12),Z3716,(R Z165 u12 12),(R Z165 u12 12)⟩,⟨(R (R Z1144 u88 88) u118 118),(R (R Z4940 u12 12) u76 76),(R (R Z1144 u88 88) u118 118),(R (R Z1144 u88 88) u118 118)⟩,⟨Z2017,Z5838,Z2017,Z2017⟩,⟨Z2668,Z7252,Z2668,Z2668⟩⟩,⟨⟨Z328,Z4044,Z328,Z328⟩,⟨Z1387,(R (R Z5044 u12 12) u76 76),Z1387,Z1387⟩,⟨Z2100,(R (R (R Z6597 u30 30) u64 64) u128 128),Z2100,Z2100⟩,⟨(R (R (R Z2890 u88 88) u118 118) u128 128),(R Z7383 u16 16),(R (R (R Z2890 u88 88) u118 118) u128 128),(R (R (R Z2890 u88 88) u118 118) u128 128)⟩⟩,⟨⟨(R u107 Z557 107),Z4364,(R u107 Z557 107),(R u107 Z557 107)⟩,⟨Z1582,(R Z5162 u78 78),Z1582,Z1582⟩,⟨(R u45 Z2301 45),Z6898,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z3102,(R (R Z7587 u64 64) u128 128),Z3102,Z3102⟩⟩,⟨⟨(R u23 Z954 23),(R Z4752 u78 78),(R u23 Z954 23),(R u23 Z954 23)⟩,⟨(R u107 Z1830 107),Z5307,(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨(R u113 Z2507 113),Z7097,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3460,(R (R Z7772 u30 30) u118 118),Z3460,Z3460⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3572,Z7810,(R u65 Z27 65)⟩,⟨(R u24 Z1006 24),Z4843,(R u24 Z1006 24),(R u24 Z1006 24)⟩,⟨Z1879,Z5490,Z1879,Z1879⟩,⟨(R u49 Z2528 49),Z7161,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R u1 Z206 1),Z3794,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R u24 (R u23 Z1203 23) 24),(R (R Z4964 u12 12) u76 76),(R u24 (R u23 Z1203 23) 24),(R u24 (R u23 Z1203 23) 24)⟩,⟨Z2051,(R Z6170 u16 16),Z2051,Z2051⟩,⟨(R u113 Z2725 113),(R (R Z7286 u64 64) u128 128),(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨(R u24 Z372 24),(R (R Z4100 u12 12) u76 76),(R u24 Z372 24),(R u24 Z372 24)⟩,⟨Z1412,(R Z5067 u78 78),Z1412,Z1412⟩,⟨Z2203,Z6734,Z2203,Z2203⟩,⟨Z2975,(R (R Z7443 u64 64) u128 128),Z2975,Z2975⟩⟩,⟨⟨(R Z749 u16 16),Z4608,(R Z749 u16 16),(R Z749 u16 16)⟩,⟨(R (R Z1624 u87 87) u93 93),(R Z5185 u78 78),(R (R Z1624 u87 87) u93 93),(R (R Z1624 u87 87) u93 93)⟩,⟨Z2329,Z6961,Z2329,Z2329⟩,⟨(R Z3183 u30 30),Z7689,(R Z3183 u30 30),(R Z3183 u30 30)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3620,(R (R Z7848 u64 64) u128 128),(R u1 Z45 1)⟩,⟨(R Z1040 u88 88),(R (R (R Z4904 u12 12) u76 76) u78 78),(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨Z1939,Z5692,Z1939,Z1939⟩,⟨(R u113 Z2603 113),(R Z7186 u16 16),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z263,Z3862,Z263,Z263⟩,⟨Z1254,(R (R Z5016 u12 12) u76 76),Z1254,Z1254⟩,⟨Z2067,(R (R Z6258 u16 16) u30 30),Z2067,Z2067⟩,⟨(R u23 Z2807 23),(R Z7317 u16 16),(R u23 Z2807 23),(R u23 Z2807 23)⟩⟩,⟨⟨Z406,(R Z4126 u78 78),Z406,Z406⟩,⟨Z1457,(R Z5093 u78 78),Z1457,Z1457⟩,⟨(R u107 Z2226 107),Z6788,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R u43 Z3018 43),(R (R Z7488 u64 64) u128 128),(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩,⟨⟨Z813,Z4688,Z813,Z813⟩,⟨(R u113 (R u65 Z1720 65) 113),Z5218,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u109 Z2363 109),(R (R (R Z7008 u30 30) u64 64) u128 128),(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3248,(R (R Z7726 u64 64) u128 128),Z3248,Z3248⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3682,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1102,(R (R Z4925 u12 12) u76 76),Z1102,Z1102⟩,⟨Z1973,Z5777,Z1973,Z1973⟩,⟨Z2651,Z7219,Z2651,Z2651⟩⟩,⟨⟨(R Z294 u78 78),Z3885,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R u26 Z1323 26),(R (R Z5032 u12 12) u76 76),(R u26 Z1323 26),(R u26 Z1323 26)⟩,⟨Z2088,Z6506,Z2088,Z2088⟩,⟨Z2843,(R (R Z7353 u16 16) u30 30),Z2843,Z2843⟩⟩,⟨⟨(R (R Z509 u76 76) u90 90),(R Z4186 u78 78),(R (R Z509 u76 76) u90 90),(R (R Z509 u76 76) u90 90)⟩,⟨(R (R (R Z1570 u78 78) u90 90) u93 93),(R Z5150 u78 78),(R (R (R Z1570 u78 78) u90 90) u93 93),(R (R (R Z1570 u78 78) u90 90) u93 93)⟩,⟨(R u43 Z2247 43),Z6861,(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨(R Z3075 u64 64),(R (R Z7560 u64 64) u128 128),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨Z883,(R (R Z4739 u12 12) u76 76),Z883,Z883⟩,⟨Z1778,Z5274,Z1778,Z1778⟩,⟨Z2476,(R Z7055 u16 16),Z2476,Z2476⟩,⟨Z3359,(R (R Z7753 u64 64) u128 128),Z3359,Z3359⟩⟩⟩,⟨⟨⟨Z174,Z3733,Z174,Z174⟩,⟨(R u24 (R u23 Z1149 23) 24),(R (R Z4945 u12 12) u76 76),(R u24 (R u23 Z1149 23) 24),(R u24 (R u23 Z1149 23) 24)⟩,⟨Z2022,Z5854,Z2022,Z2022⟩,⟨Z2673,(R (R Z7256 u64 64) u128 128),Z2673,Z2673⟩⟩,⟨⟨Z335,(R (R Z4054 u12 12) u76 76),Z335,Z335⟩,⟨Z1391,(R (R Z5048 u12 12) u76 76),Z1391,Z1391⟩,⟨(R u109 (R u107 Z2139 107) 109),(R (R Z6626 u64 64) u128 128),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨(R u113 Z2921 113),(R (R (R Z7396 u16 16) u64 64) u128 128),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u45 Z622 45),Z4496,(R u45 Z622 45),(R u45 Z622 45)⟩,⟨(R u29 (R u23 Z1586 23) 29),(R Z5166 u78 78),(R u29 (R u23 Z1586 23) 29),(R u29 (R u23 Z1586 23) 29)⟩,⟨(R u45 Z2311 45),(R Z6908 u30 30),(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨(R u45 Z3108 45),(R (R Z7596 u64 64) u128 128),(R u45 Z3108 45),(R u45 Z3108 45)⟩⟩,⟨⟨(R Z983 u87 87),(R Z4759 u78 78),(R Z983 u87 87),(R Z983 u87 87)⟩,⟨Z1850,Z5384,Z1850,Z1850⟩,⟨(R u113 Z2511 113),(R (R Z7106 u64 64) u128 128),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3465,(R Z7776 u30 30),Z3465,Z3465⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3583,(R (R Z7817 u64 64) u128 128),(R u65 Z31 65)⟩,⟨Z1018,Z4859,Z1018,Z1018⟩,⟨Z1885,Z5500,Z1885,Z1885⟩,⟨(R u49 Z2532 49),(R (R Z7171 u64 64) u128 128),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R u65 Z226 65),Z3811,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u24 (R u23 Z1207 23) 24),(R (R Z4994 u12 12) u76 76),(R u24 (R u23 Z1207 23) 24),(R u24 (R u23 Z1207 23) 24)⟩,⟨Z2055,(R Z6198 u30 30),Z2055,Z2055⟩,⟨Z2749,(R (R Z7292 u64 64) u128 128),Z2749,Z2749⟩⟩,⟨⟨Z384,(R (R Z4104 u12 12) u76 76),Z384,Z384⟩,⟨(R u26 Z1417 26),(R Z5071 u78 78),(R u26 Z1417 26),(R u26 Z1417 26)⟩,⟨(R u43 Z2210 43),(R (R Z6747 u64 64) u128 128),(R u43 Z2210 43),(R u43 Z2210 43)⟩,⟨Z2986,(R (R Z7452 u64 64) u128 128),Z2986,Z2986⟩⟩,⟨⟨Z755,Z4620,Z755,Z755⟩,⟨Z1652,(R Z5189 u78 78),Z1652,Z1652⟩,⟨(R u45 Z2333 45),(R (R Z6970 u64 64) u128 128),(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨(R (R Z3205 u118 118) u128 128),Z7695,(R (R Z3205 u118 118) u128 128),(R (R Z3205 u118 118) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3639,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u29 (R u23 Z1056 23) 29),(R (R (R Z4911 u12 12) u76 76) u78 78),(R u29 (R u23 Z1056 23) 29),(R u29 (R u23 Z1056 23) 29)⟩,⟨Z1950,Z5702,Z1950,Z1950⟩,⟨(R u113 Z2613 113),(R Z7193 u30 30),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z269,Z3873,Z269,Z269⟩,⟨(R (R Z1302 u90 90) u93 93),(R (R Z5020 u12 12) u76 76),(R (R Z1302 u90 90) u93 93),(R (R Z1302 u90 90) u93 93)⟩,⟨Z2076,(R Z6281 u16 16),Z2076,Z2076⟩,⟨Z2819,(R Z7322 u16 16),Z2819,Z2819⟩⟩,⟨⟨(R u65 Z446 65),(R Z4154 u78 78),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R (R Z1463 u76 76) u90 90),(R Z5099 u78 78),(R (R Z1463 u76 76) u90 90),(R (R Z1463 u76 76) u90 90)⟩,⟨(R u107 Z2230 107),Z6801,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R u107 Z3033 107),Z7512,(R u107 Z3033 107),(R u107 Z3033 107)⟩⟩,⟨⟨(R (R Z826 u76 76) u78 78),Z4704,(R (R Z826 u76 76) u78 78),(R (R Z826 u76 76) u78 78)⟩,⟨Z1746,Z5249,Z1746,Z1746⟩,⟨(R u45 (R u43 Z2394 43) 45),(R Z7027 u118 118),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,⟨(R Z3260 u128 128),(R (R Z7732 u64 64) u128 128),(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3688,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u24 Z1111 24),(R (R Z4930 u12 12) u76 76),(R u24 Z1111 24),(R u24 Z1111 24)⟩,⟨(R Z1990 u118 118),Z5783,(R Z1990 u118 118),(R Z1990 u118 118)⟩,⟨Z2660,Z7238,Z2660,Z2660⟩⟩,⟨⟨(R Z298 u78 78),(R Z3980 u78 78),(R Z298 u78 78),(R Z298 u78 78)⟩,⟨(R (R u26 Z1330 26) u30 30),(R (R Z5036 u12 12) u76 76),(R (R u26 Z1330 26) u30 30),(R (R u26 Z1330 26) u30 30)⟩,⟨Z2092,Z6542,Z2092,Z2092⟩,⟨(R u24 Z2853 24),(R (R Z7365 u16 16) u30 30),(R u24 Z2853 24),(R u24 Z2853 24)⟩⟩,⟨⟨(R u43 Z525 43),Z4224,(R u43 Z525 43),(R u43 Z525 43)⟩,⟨(R u29 (R u23 Z1574 23) 29),(R Z5154 u78 78),(R u29 (R u23 Z1574 23) 29),(R u29 (R u23 Z1574 23) 29)⟩,⟨(R u107 Z2270 107),(R (R Z6877 u64 64) u128 128),(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨Z3080,Z7578,Z3080,Z3080⟩⟩,⟨⟨Z922,(R (R Z4744 u12 12) u76 76),Z922,Z922⟩,⟨Z1782,Z5282,Z1782,Z1782⟩,⟨(R Z2484 u128 128),(R (R (R Z7067 u16 16) u64 64) u128 128),(R Z2484 u128 128),(R Z2484 u128 128)⟩,⟨Z3378,(R Z7759 u118 118),Z3378,Z3378⟩⟩⟩,⟨⟨⟨Z183,Z3741,Z183,Z183⟩,⟨(R u24 (R u23 Z1153 23) 24),(R (R Z4949 u12 12) u76 76),(R u24 (R u23 Z1153 23) 24),(R u24 (R u23 Z1153 23) 24)⟩,⟨Z2032,Z5859,Z2032,Z2032⟩,⟨Z2677,(R (R Z7261 u30 30) u118 118),Z2677,Z2677⟩⟩,⟨⟨(R Z349 u87 87),(R (R Z4062 u12 12) u76 76),(R Z349 u87 87),(R Z349 u87 87)⟩,⟨Z1395,(R (R Z5052 u12 12) u76 76),Z1395,Z1395⟩,⟨Z2173,Z6646,Z2173,Z2173⟩,⟨(R u113 Z2937 113),Z7406,(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R u109 Z659 109),Z4560,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨(R u23 Z1590 23),(R Z5170 u78 78),(R u23 Z1590 23),(R u23 Z1590 23)⟩,⟨(R u109 Z2315 109),(R Z6919 u16 16),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R u45 (R u29 Z3125 29) 45),(R (R (R Z7604 u30 30) u64 64) u128 128),(R u45 (R u29 Z3125 29) 45),(R u45 (R u29 Z3125 29) 45)⟩⟩,⟨⟨(R Z988 u87 87),(R Z4764 u78 78),(R Z988 u87 87),(R Z988 u87 87)⟩,⟨Z1859,Z5409,Z1859,Z1859⟩,⟨(R u113 Z2515 113),(R (R Z7127 u64 64) u128 128),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3491,(R Z7782 u30 30),Z3491,Z3491⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p40932 ok40932)
