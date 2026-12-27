import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H2_R1_H4_R1_H2_R1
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
private def s19728 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1143997876692451352) (lf 57349) (lf 57349)) (node (lf 1482805) (lf 122608298491966) (lf 1482805) (lf 1482805)) (node (lf 1728715) (lf 8781713122063677227050) (lf 1728715) (lf 1728715)) (lf 3227913)) (node (node (lf 11476770955) (lf 98966650126366) (lf 11476770955) (lf 11476770955)) (node (lf 21475369022) (lf 7674476113383164837896) (lf 21475369022) (lf 21475369022)) (lf 7047258181) (lf 3391821)) (node (node (lf 1677910023) (lf 15033172012) (lf 1677910023) (lf 1677910023)) (node (lf 42336231399437) (lf 9002812825677532119052) (lf 42336231399437) (lf 42336231399437)) (lf 68726792233005) (lf 107212584484888)) (node (node (lf 29140078370853) (lf 1144016568389730362) (lf 29140078370853) (lf 29140078370853)) (node (lf 1744981) (lf 1062963872007028816) (lf 1744981) (lf 1744981)) (lf 16443580601) (lf 1144016570873266234))) (node (node (node (lf 1204363) (lf 7516553244) (lf 1204363) (lf 1204363)) (node (lf 16443187381) (lf 1062972118612672548) (lf 16443187381) (lf 16443187381)) (node (lf 6241755165) (lf 9003074058645175894072) (lf 6241755165) (lf 6241755165)) (lf 3490077)) (node (node (lf 1215988393071165446) (lf 7600896314765679738910) (lf 1215988393071165446) (lf 1215988393071165446)) (node (lf 97926681115943859833552900) (lf 8707601867903835865096) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (lf 15369543845) (lf 3391835)) (node (node (lf 10805780617) (lf 9297996781644673400884) (lf 10805780617) (lf 10805780617)) (node (lf 130305886822541) (lf 6789140487533087719438) (lf 130305886822541) (lf 130305886822541)) (lf 16040911055) (lf 10939269148)) (node (node (lf 1324114368157466630) (lf 1135020364117164096) (lf 1324114368157466630) (lf 1324114368157466630)) (node (lf 103367511432038938879508502) (lf 9002776810074652622884) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (lf 17114816755) (lf 1144037463741677664))) (node (node (node (lf 11074117765) (lf 17046683676) (lf 11074117765) (lf 11074117765)) (node (lf 94905178124557991190806554) (lf 1044951123436044330) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (lf 1826975) (lf 3309863)) (node (node (lf 1171593) (lf 927828392173748254) (lf 1171593) (lf 1171593)) (node (lf 13893165191) (lf 7674728314962298044424) (lf 13893165191) (lf 13893165191)) (lf 62129453998121) (lf 3178857)) (node (node (lf 156132597514252) (lf 917568) (lf 156132597514252) (lf 156132597514252)) (node (lf 8191291231262545068174) (lf 1062939682751217700) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 2007157) (lf 102265520603176)) (node (node (lf 15772115115) (lf 1004379691844468744) (lf 15772115115) (lf 15772115115)) (node (lf 6510288981) (lf 1062952877159186468) (lf 6510288981) (lf 6510288981)) (lf 139105067180221) (lf 102264782405656))) (node (node (node (lf 9740061028098481635332) (lf 1008919572671741980) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 138551150198964) (lf 1098994319904112696) (lf 138551150198964) (lf 138551150198964)) (lf 106994141370981130044981282) (lf 3440961)) (node (node (lf 12147957907) (lf 1144016568389681192) (lf 12147957907) (lf 12147957907)) (node (lf 128107668971721) (lf 7231862344203410636812) (lf 128107668971721) (lf 128107668971721)) (lf 16846266603) (lf 3252619)) (node (node (lf 8191210140627843072142) (lf 138552290541646) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 114912858317001) (lf 828760198708920370) (lf 114912858317001) (lf 114912858317001)) (lf 16443547829) (lf 14228414548)) (node (node (lf 1958079) (lf 1004407179904008204) (lf 1958079) (lf 1958079)) (node (lf 761931) (lf 882808892198256678) (lf 761931) (lf 761931)) (lf 140204310388927) (lf 9371783742546483036184)))) (node (node (node (node (lf 90119) (lf 918821190502694940) (lf 90119) (lf 90119)) (node (lf 64325255864357) (lf 950352990869733412) (lf 64325255864357) (lf 64325255864357)) (node (lf 1663131) (lf 855787295239290930) (lf 1663131) (lf 1663131)) (lf 3244301)) (node (node (lf 13624500363) (lf 7600869293167915466782) (lf 13624500363) (lf 13624500363)) (node (lf 565315) (lf 738678308946083848) (lf 565315) (lf 565315)) (lf 7852564549) (lf 3408207)) (node (node (lf 10268893319) (lf 1144016568389681196) (lf 10268893319) (lf 10268893319)) (node (lf 59928551661581) (lf 9002839847275296391180) (lf 59928551661581) (lf 59928551661581)) (lf 138554371817700) (lf 13087473688)) (node (node (lf 88255274378863047984037892) (lf 927851479636181056) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 16443416773) (lf 6567788577942053109796) (lf 16443416773) (lf 16443416773)) (lf 15638143161) (lf 113260637044800))) (node (node (node (lf 7158066364012550996100) (lf 927840484519739420) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 9002857885867424759972) (lf 950352991003951142) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 16980386013) (lf 936856487249707076) (lf 16980386013) (lf 16980386013)) (lf 3490079)) (node (node (lf 13892706443) (lf 900806791725056030) (lf 13892706443) (lf 13892706443)) (node (lf 125908377247941) (lf 846770197561163784) (lf 125908377247941) (lf 125908377247941)) (lf 7047274567) (lf 3375457)) (node (node (lf 1269787) (lf 112162668904506) (lf 1269787) (lf 1269787)) (node (lf 8707800064226900869260) (lf 846770197963816974) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 62129856946257) (lf 116561319460892)) (node (node (lf 57727112241189) (lf 1144037459110920256) (lf 57727112241189) (lf 57727112241189)) (node (lf 2023641) (lf 8707664933691781955620) (lf 2023641) (lf 2023641)) (lf 16846250171) (lf 1134990677302804504))) (node (node (node (lf 13221798021) (lf 7516717084) (lf 13221798021) (lf 13221798021)) (node (lf 138001528627387) (lf 1098994318964588586) (lf 138001528627387) (lf 138001528627387)) (lf 1585320401457348696) (lf 3260715)) (node (node (lf 1319053) (lf 12482723880) (lf 1319053) (lf 1319053)) (node (lf 44535120437257) (lf 9002947931467330224136) (lf 44535120437257) (lf 44535120437257)) (lf 13282128667113555558440) (lf 3342701)) (node (node (lf 1279072873654468620) (lf 123158724870216) (lf 1279072873654468620) (lf 1279072873654468620)) (node (lf 1712209) (lf 828753601639153702) (lf 1712209) (lf 1712209)) (lf 68727329300533) (lf 123156241842220)) (node (node (lf 59926403964941) (lf 122608164077576) (lf 59926403964941) (lf 59926403964941)) (node (lf 6510288921) (lf 8707800041680603316260) (lf 6510288921) (lf 6510288921)) (lf 16980484285) (lf 113259898847256))) (node (node (node (lf 9740205152083657170948) (lf 123152819290140) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 1564735) (lf 122609506680912) (lf 1564735) (lf 1564735)) (lf 1876131) (lf 3547567)) (node (node (lf 14295441541) (lf 139646432968744) (lf 14295441541) (lf 14295441541)) (node (lf 8560262138234951729288) (lf 8781388846397831544844) (lf 8560262138234951729288) (lf 8560262138234951729288)) (lf 16040943819) (lf 3375485)) (node (node (lf 15100813471) (lf 138552693194836) (lf 15100813471) (lf 15100813471)) (node (lf 14027448521) (lf 1044936279357980728) (lf 14027448521) (lf 14027448521)) (lf 8523800691) (lf 15033172035)) (node (node (lf 11289920815357093109794) (lf 1004393985898496014) (lf 11289920815357093109794) (lf 11289920815357093109794)) (node (lf 614427) (lf 8707664936990316838954) (lf 614427) (lf 614427)) (lf 2072801) (lf 954846689523925016)))) (node (node (node (node (lf 1138821) (lf 4295295004) (lf 1138821) (lf 1138821)) (node (lf 12685058227) (lf 950360687451242532) (lf 12685058227) (lf 12685058227)) (node (lf 6510321749) (lf 9003074055346641010738) (lf 6510321749) (lf 6510321749)) (lf 3326223)) (node (node (lf 42334217805837) (lf 112160789856286) (lf 42334217805837) (lf 42334217805837)) (node (lf 1663171) (lf 1044923083607834632) (lf 1663171) (lf 1663171)) (lf 16443580645) (lf 3244369)) (node (node (lf 1253401) (lf 12080119860) (lf 1253401) (lf 1253401)) (node (lf 114912724082829) (lf 1044938477039058956) (lf 114912724082829) (lf 114912724082829)) (lf 1957999) (lf 954870333587488792)) (node (node (lf 125356406513826) (lf 1144024264971190336) (lf 125356406513826) (lf 125356406513826)) (node (lf 974937) (lf 9002758795676143108132) (lf 974937) (lf 974937)) (lf 8389615675) (lf 1144024267454660680))) (node (node (node (lf 4630585349) (lf 524316) (lf 4630585349) (lf 4630585349)) (node (lf 31339638497305) (lf 950357389318963242) (lf 31339638497305) (lf 31339638497305)) (node (lf 1135030266232471756) (lf 1062963873886077008) (lf 1135030266232471756) (lf 1135030266232471756)) (lf 3227941)) (node (node (lf 1302671) (lf 86868935311390) (lf 1302671) (lf 1302671)) (node (lf 8412634141899923931268) (lf 846777894142672904) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 16040927463) (lf 3490145)) (node (node (lf 3959660571) (lf 12483166266) (lf 3959660571) (lf 3959660571)) (node (lf 1695823) (lf 765702107344224292) (lf 1695823) (lf 1695823)) (lf 1657386792662171752) (lf 810737553727979550)) (node (node (lf 31338833158153) (lf 9372081006510169096264) (lf 31338833158153) (lf 31338833158153)) (node (lf 1728663) (lf 7674674287159932289060) (lf 1728663) (lf 1728663)) (lf 1711436586065756268) (lf 711652311524687896))) (node (node (node (lf 2617368583) (lf 1135017065582231580) (lf 2617368583) (lf 2617368583)) (node (lf 7010609527555859234970) (lf 122608164421682) (lf 7010609527555859234970) (lf 7010609527555859234970)) (lf 15101304993) (lf 3162419)) (node (node (lf 1712289) (lf 13825065000) (lf 1712289) (lf 1712289)) (node (lf 99135164195684672269221896) (lf 103364831576076) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (lf 15638241481) (lf 3375473)) (node (node (lf 10551960982613777399830) (lf 116561923440716) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 53331750412361) (lf 828755800662409258) (lf 53331750412361) (lf 53331750412361)) (lf 112434676543674628493180980) (lf 12482723875)) (node (node (lf 1400999) (lf 1004380791624548364) (lf 1400999) (lf 1400999)) (node (lf 1777877) (lf 9003056033251550101540) (lf 1777877) (lf 1777877)) (lf 9335178535360133824700) (lf 138548666662936))) (node (node (node (lf 13490004101) (lf 837756396002148382) (lf 13490004101) (lf 13490004101)) (node (lf 69823216705567) (lf 1062972120357503038) (lf 69823216705567) (lf 69823216705567)) (lf 1892515) (lf 3260741)) (node (node (lf 116558434287748) (lf 1144052852273938472) (lf 116558434287748) (lf 116558434287748)) (node (lf 5302231115) (lf 6789167508031340363788) (lf 5302231115) (lf 5302231115)) (lf 9224444023324234301610) (lf 3506557)) (node (node (lf 319523) (lf 139653010145376) (lf 319523) (lf 319523)) (node (lf 15101206733) (lf 107764757299268) (lf 15101206733) (lf 15101206733)) (lf 2023655) (lf 917571)) (node (node (lf 133603213615283) (lf 122608164126734) (lf 133603213615283) (lf 133603213615283)) (node (lf 1810643) (lf 9002839863767970807850) (lf 1810643) (lf 1810643)) (lf 3252619) (lf 9371846792941266337816)))) (node (node (node (node (lf 1138823) (lf 138546786926620) (lf 1138823) (lf 1138823)) (node (lf 103916265447589) (lf 1004407181514620964) (lf 103916265447589) (lf 103916265447589)) (node (lf 6241820749) (lf 1044938479991849016) (lf 6241820749) (lf 6241820749)) (lf 3375389)) (node (node (lf 13758472325) (lf 10604118046) (lf 13758472325) (lf 13758472325)) (node (lf 46734412128261) (lf 6789140484234552836104) (lf 46734412128261) (lf 46734412128261)) (lf 15906676933) (lf 3490133)) (node (node (lf 1261056277933662216) (lf 12080513076) (lf 1261056277933662216) (lf 1261056277933662216)) (node (lf 130306155323589) (lf 8781713105571002810380) (lf 130306155323589) (lf 130306155323589)) (lf 13503521126143666995278) (lf 10939072540)) (node (node (lf 1324080283297005574) (lf 1135019264605519936) (lf 1324080283297005574) (lf 1324080283297005574)) (node (lf 778263) (lf 7674611236765148987428) (lf 778263) (lf 778263)) (lf 17114833147) (lf 116561319690324))) (node (node (node (lf 1122437) (lf 14227767324) (lf 1122437) (lf 1122437)) (node (lf 1531963) (lf 122608164356138) (lf 1531963) (lf 1531963)) (node (lf 778271) (lf 1071986466303623276) (lf 778271) (lf 778271)) (lf 3162407)) (node (node (lf 113810124955787) (lf 7600959365160463040542) (lf 113810124955787) (lf 113810124955787)) (node (lf 5302181895) (lf 1044938476770623496) (lf 5302181895) (lf 5302181895)) (lf 16040911047) (lf 3195235)) (node (node (lf 12550660251) (lf 13690830912) (lf 12550660251) (lf 12550660251)) (node (lf 100949364644900102929465358) (lf 855774099891798052) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 8255348851) (lf 918823944785068062)) (node (node (lf 1400875) (lf 9372081009808703979598) (lf 1400875) (lf 1400875)) (node (lf 2023623) (lf 855787294299766820) (lf 2023623) (lf 2023623)) (lf 16980599029) (lf 10200907800))) (node (node (node (lf 7305658333200028598407) (lf 1008918473160097820) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 9224218816401005428890) (lf 122608164470840) (lf 9224218816401005428890) (lf 9224218816401005428890)) (lf 843877) (lf 3359035)) (node (node (lf 1269907) (lf 16912449576) (lf 1269907) (lf 1269907)) (node (lf 128107132035271) (lf 6125057699778824273932) (lf 128107132035271) (lf 128107132035271)) (lf 8255299691) (lf 3506545)) (node (node (lf 88521357582479) (lf 139651667968076) (lf 88521357582479) (lf 88521357582479)) (node (lf 62128917192781) (lf 1044928582776586282) (lf 62128917192781) (lf 62128917192781)) (lf 16980549861) (lf 1335360)) (node (node (lf 1564839) (lf 1004396184787566604) (lf 1564839) (lf 1564839)) (node (lf 15101272217) (lf 846770199574429734) (lf 15101272217) (lf 15101272217)) (lf 14093884496544365527102) (lf 7527109335172172431384))) (node (node (node (lf 2885787659) (lf 1144001175226744862) (lf 2885787659) (lf 2885787659)) (node (lf 17114325151) (lf 6051162634893771505672) (lf 17114325151) (lf 17114325151)) (lf 1990851) (lf 3408201)) (node (node (lf 116560313385092) (lf 13422362668) (lf 116560313385092) (lf 116560313385092)) (node (lf 13758980235) (lf 8781415867995595816972) (lf 13758980235) (lf 13758980235)) (lf 62129722662957) (lf 3408255)) (node (node (lf 1368227) (lf 927843783054721082) (lf 1368227) (lf 1368227)) (node (lf 1745107) (lf 130854501482606) (lf 1745107) (lf 1745107)) (lf 2023609) (lf 1008908582051905594)) (node (node (lf 1089973376486105250) (lf 116009886548010) (lf 1089973376486105250) (lf 1089973376486105250)) (node (lf 1827027) (lf 1044938479052324906) (lf 1827027) (lf 1827027)) (lf 3350935) (lf 9298086838244058185752))))) (node (node (node (node (node (lf 90117) (lf 86864103194652) (lf 90117) (lf 90117)) (node (lf 31339638579237) (lf 129756533358700) (lf 31339638579237) (lf 31339638579237)) (node (lf 2056403) (lf 9003074050948594499626) (lf 2056403) (lf 2056403)) (lf 3293449)) (node (node (lf 13624254603) (lf 6862999530218191224862) (lf 13624254603) (lf 13624254603)) (node (lf 175926223028280) (lf 8707493781512778776584) (lf 175926223028280) (lf 175926223028280)) (lf 7047258149) (lf 3457357)) (node (node (lf 2080563219) (lf 917548) (lf 2080563219) (lf 2080563219)) (node (lf 59928820162629) (lf 846777894411108364) (lf 59928820162629) (lf 59928820162629)) (lf 110016824881924623630630988) (lf 734173610880778264)) (node (node (lf 55528357437477) (lf 9371873833230728282170) (lf 55528357437477) (lf 55528357437477)) (node (lf 12544200349672429731908) (lf 1062977066146562152) (lf 12544200349672429731908) (lf 12544200349672429731908)) (lf 1908953) (lf 1144021520219095098))) (node (node (node (lf 1597579) (lf 139646432804892) (lf 1597579) (lf 1597579)) (node (lf 12685058213) (lf 1071979317867429924) (lf 12685058213) (lf 12685058213)) (node (lf 8389369885) (lf 936853188714823742) (lf 8389369885) (lf 8389369885)) (lf 3522845)) (node (node (lf 1216014781350232070) (lf 837756399626174494) (lf 1216014781350232070) (lf 1216014781350232070)) (node (lf 117111747322053) (lf 9002749773083725561864) (lf 117111747322053) (lf 117111747322053)) (lf 1892455) (lf 3490139)) (node (node (lf 12416458905) (lf 9371783757939645825076) (lf 12416458905) (lf 12416458905)) (node (lf 130306960629901) (lf 846766899428884494) (lf 130306960629901) (lf 130306960629901)) (lf 17114718415) (lf 109962102112284)) (node (node (lf 126455045701766) (lf 1144027563506122816) (lf 126455045701766) (lf 126455045701766)) (node (lf 1777875) (lf 6789203550022498926628) (lf 1777875) (lf 1777875)) (lf 17114816747) (lf 138551552344176))) (node (node (node (lf 13221601413) (lf 1135009369000722460) (lf 13221601413) (lf 13221601413)) (node (lf 105016045559987) (lf 1062965521945559082) (lf 105016045559987) (lf 105016045559987)) (lf 1843297) (lf 3326247)) (node (node (lf 1319055) (lf 9298086841542593069086) (lf 1319055) (lf 1319055)) (node (lf 8486430125394151096454) (lf 8560226073697495678984) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 13282160193960349040712) (lf 3211625)) (node (node (lf 1279072873654468620) (lf 16912449600) (lf 1279072873654468620) (lf 1279072873654468620)) (node (lf 8781650092566125297806) (lf 1071946882005975076) (lf 8781650092566125297806) (lf 8781650092566125297806)) (lf 68727329415253) (lf 10939269160)) (node (node (lf 1053944578863022218) (lf 1004380791356112904) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 5973385289) (lf 1071960076413943844) (lf 5973385289) (lf 5973385289)) (lf 16980549869) (lf 10201071640))) (node (node (node (lf 9740205143286557491204) (lf 1135020364117164060) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 138551150198964) (lf 1099000916973879352) (lf 138551150198964) (lf 138551150198964)) (lf 1892581) (lf 3473729)) (node (node (lf 14295441555) (lf 112155286831144) (lf 14295441555) (lf 14295441555)) (node (lf 8560262142083443769540) (lf 7674584201973245181964) (lf 8560262142083443769540) (lf 8560262142083443769540)) (lf 15906726091) (lf 3449251)) (node (node (lf 8191210140077751713934) (lf 139651802185806) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 123709085573325) (lf 103366039699506) (lf 123709085573325) (lf 123709085573325)) (lf 16443416757) (lf 14228676692)) (node (node (lf 1958031) (lf 1062972117002059788) (lf 1958031) (lf 1958031)) (node (lf 1007709) (lf 1044938478783889446) (lf 1007709) (lf 1007709)) (lf 9408965512754617893054) (lf 900803493190172696)))) (node (node (node (node (lf 155655) (lf 927828389891653660) (lf 155655) (lf 155655)) (node (lf 103916265447603) (lf 1004396186398179364) (lf 103916265447603) (lf 103916265447603)) (node (lf 2056347) (lf 1098981675117740082) (lf 2056347) (lf 2056347)) (lf 3162383)) (node (node (lf 7453250302387237781643) (lf 102265185058846) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 614467) (lf 765699906710355976) (lf 614467) (lf 614467)) (lf 7852564517) (lf 3440975)) (node (node (lf 10671546515) (lf 1008919572671741996) (lf 10671546515) (lf 10671546515)) (node (lf 100344827939109294114947140) (lf 855787292689154060) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 130307833233612) (lf 837753097467224088)) (node (node (lf 88255274414891845003001860) (lf 954873077803057216) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 9003002018649834406084) (lf 6789149506826970382372) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 1108019664322756792) (lf 116559171977280))) (node (node (node (lf 1089541) (lf 1135006070465789980) (lf 1089541) (lf 1089541)) (node (lf 1515577) (lf 116011094556710) (lf 1515577) (lf 1515577)) (node (lf 14832804045) (lf 1044942878306795588) (lf 14832804045) (lf 14832804045)) (lf 3522847)) (node (node (lf 10671480967) (lf 918821190502973470) (lf 10671480967) (lf 10671480967)) (node (lf 117111747289221) (lf 7674611221371986198536) (lf 117111747289221) (lf 117111747289221)) (lf 7047274535) (lf 3408225)) (node (node (lf 2080612379) (lf 113262180548666) (lf 2080612379) (lf 2080612379)) (node (lf 8707854109071898132620) (lf 9002812826777043746830) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 62129856913489) (lf 123158389325852)) (node (node (lf 31338833174537) (lf 138546787516480) (lf 31338833174537) (lf 31338833174537)) (node (lf 1777815) (lf 8781451909986754379812) (lf 1777815) (lf 1777815)) (lf 9372081034555501134010) (lf 86871619387416))) (node (node (node (lf 1006706695) (lf 918844280247222300) (lf 1006706695) (lf 1006706695)) (node (lf 103916399648939) (lf 1099000916034355242) (lf 103916399648939) (lf 103916399648939)) (lf 1585320401457348688) (lf 3309867)) (node (node (lf 1712269) (lf 524328) (lf 1712269) (lf 1712269)) (node (lf 57729259970569) (lf 846754804666581004) (lf 57729259970569) (lf 57729259970569)) (lf 13282160193960348811304) (lf 3162479)) (node (node (lf 156136825397260) (lf 13422690376) (lf 156136825397260) (lf 156136825397260)) (node (lf 44535523156041) (lf 103365234393126) (lf 44535523156041) (lf 44535523156041)) (lf 68727329169461) (lf 13087146028)) (node (node (lf 59926403915789) (lf 1004407179635572744) (lf 59926403915789) (lf 59926403915789)) (node (lf 5973286937) (lf 8781587017975575740452) (lf 5973286937) (lf 5973286937)) (lf 16980353213) (lf 116558433779736))) (node (node (node (lf 10268778631) (lf 138546787516444) (lf 10268778631) (lf 10268778631)) (node (lf 35738356244511) (lf 129757338894444) (lf 35738356244511) (lf 35738356244511)) (lf 1925351) (lf 3178821)) (node (node (lf 14295670937) (lf 1144024264971190312) (lf 14295670937) (lf 14295670937)) (node (lf 8560262142083443769480) (lf 9002749775282748817420) (lf 8560262142083443769480) (lf 8560262142083443769480)) (lf 16040943787) (lf 3391869)) (node (node (lf 15100813465) (lf 139652204838996) (lf 15100813465) (lf 15100813465)) (node (lf 15101206735) (lf 1062950677867495480) (lf 15101206735) (lf 15101206735)) (lf 8523800679) (lf 15033983072)) (node (node (lf 11289920812058490978322) (lf 950352989393338382) (lf 11289920812058490978322) (lf 11289920812058490978322)) (node (lf 1007643) (lf 9002812842170206535722) (lf 1007643) (lf 1007643)) (lf 17047716064) (lf 83570400428056)))) (node (node (node (node (lf 1204357) (lf 112155286634524) (lf 1204357) (lf 1204357)) (node (lf 12148170917) (lf 1004403882979688484) (lf 12148170917) (lf 12148170917)) (node (lf 6510321741) (lf 9003083062545895768114) (lf 6510321741) (lf 6510321741)) (lf 3408153)) (node (node (lf 9887797112474035109892) (lf 113260301500446) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 1613893) (lf 1062937482117349384) (lf 1613893) (lf 1613893)) (lf 15638241477) (lf 3342673)) (node (node (lf 1261038683667218440) (lf 109963242962996) (lf 1261038683667218440) (lf 1261038683667218440)) (node (lf 130305886871749) (lf 1062952875548573708) (lf 130305886871749) (lf 130305886871749)) (lf 62129856897103) (lf 1008913529116033048)) (node (node (lf 125355399856260) (lf 927853678659469376) (lf 125355399856260) (lf 125355399856260)) (node (lf 729111) (lf 6567806592340562624548) (lf 729111) (lf 729111)) (lf 8523833459) (lf 112163273179212))) (node (node (node (lf 2483134469) (lf 13422362652) (lf 2483134469) (lf 2483134469)) (node (lf 35737953443865) (lf 950360687853895722) (lf 35737953443865) (lf 35737953443865)) (node (lf 794719) (lf 1071971073140834384) (lf 794719) (lf 794719)) (lf 3260709)) (node (node (lf 13892837519) (lf 1134993975837982750) (lf 13892837519) (lf 13892837519)) (node (lf 8412670170696942895236) (lf 7674674271766769500168) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 16577798375) (lf 3514795)) (node (node (lf 3959676955) (lf 138550948364346) (lf 3959676955) (lf 3959676955)) (node (lf 61028331806735) (lf 801730904363253796) (lf 61028331806735) (lf 61028331806735)) (lf 1657386792662171728) (lf 10940039198)) (node (node (lf 57728185999397) (lf 9298167931624653324364) (lf 57728185999397) (lf 57728185999397)) (node (lf 1827015) (lf 8707691955289546227748) (lf 1827015) (lf 1827015)) (lf 1711436586065756252) (lf 9297870665461944008728))) (node (node (node (lf 10134560903) (lf 1144024264971190300) (lf 10134560903) (lf 10134560903)) (node (lf 9224227824150620029098) (lf 1062972119552196658) (lf 9224227824150620029098) (lf 9224227824150620029098)) (lf 15101272225) (lf 3195187)) (node (node (lf 936836692953890952) (lf 14227767336) (lf 936836692953890952) (lf 936836692953890952)) (node (lf 99135754527527676485877768) (lf 882793497290637324) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (lf 128108541542600) (lf 3408241)) (node (node (lf 10551960982613777399822) (lf 123158993305676) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 62127843434569) (lf 103365502828586) (lf 62127843434569) (lf 62127843434569)) (lf 16980549875) (lf 12483584058)) (node (node (lf 1564843) (lf 122606285062156) (lf 1564843) (lf 1564843)) (node (lf 14564368537) (lf 8781713118765142343716) (lf 14564368537) (lf 14564368537)) (lf 2089087) (lf 139648178307096))) (node (node (node (lf 13490135177) (lf 86865713889310) (lf 13490135177) (lf 13490135177)) (node (lf 12819325087) (lf 1071979320820219984) (lf 12819325087) (lf 12819325087)) (lf 1990891) (lf 3293509)) (node (node (lf 116560313385106) (lf 12080021548) (lf 116560313385106) (lf 116560313385106)) (node (lf 7181295691) (lf 846770197829599244) (lf 7181295691) (lf 7181295691)) (lf 1941613) (lf 3539325)) (node (node (lf 352291) (lf 16912449648) (lf 352291) (lf 352291)) (node (lf 15101206729) (lf 114361827065936) (lf 15101206729) (lf 15101206729)) (lf 17114783987) (lf 1597552)) (node (node (lf 133602810945683) (lf 1004407180038225934) (lf 133602810945683) (lf 133602810945683)) (node (lf 1810635) (lf 855787294702420010) (lf 1810635) (lf 1810635)) (lf 3285391) (lf 7600977376260437671960)))) (node (node (node (node (lf 1204359) (lf 139646432772124) (lf 1204359) (lf 1204359)) (node (lf 12685090997) (lf 950373881590972452) (lf 12685090997) (lf 12685090997)) (node (lf 8389369941) (lf 1062952878501363768) (lf 8389369941) (lf 8389369941)) (lf 3391773)) (node (node (lf 112159649513604) (lf 138549069316126) (lf 112159649513604) (lf 112159649513604)) (node (lf 97926090784102505085681668) (lf 846766899026231304) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (lf 15906676901) (lf 3359063)) (node (node (lf 10805780631) (lf 138550545711156) (lf 10805780631) (lf 10805780631)) (node (lf 130306155323533) (lf 9003074034455920082956) (lf 130306155323533) (lf 130306155323533)) (lf 17114718443) (lf 13086588956)) (node (node (lf 1324114368224616482) (lf 1144026463994478656) (lf 1324114368224616482) (lf 1324114368224616482)) (node (lf 974919) (lf 8560054952304818077732) (lf 974919) (lf 974919)) (lf 16980599027) (lf 1144030866671910996))) (node (node (node (lf 11074084997) (lf 15033171996) (lf 11074084997) (lf 11074084997)) (node (lf 34638576115755) (lf 950363986388828202) (lf 34638576115755) (lf 34638576115755)) (lf 1843423) (lf 3211559)) (node (node (lf 10671480967) (lf 8265042151815214858270) (lf 10671480967) (lf 10671480967)) (node (lf 13893181639) (lf 1062952875280138248) (lf 13893181639) (lf 13893181639)) (lf 15503777959) (lf 3228003)) (node (node (lf 12550627475) (lf 13825065024) (lf 12550627475) (lf 12550627475)) (node (lf 100949364644900102929432590) (lf 882795697656070180) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 7852679219) (lf 927831144039825438)) (node (node (lf 10994736873683535806474) (lf 9371954912317672259668) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 1630359) (lf 882808892064038948) (lf 1630359) (lf 1630359)) (lf 16980599021) (lf 918817891967926296))) (node (node (node (lf 1122313) (lf 112157702848540) (lf 1122313) (lf 1122313)) (node (lf 9224227823600260169882) (lf 1004407182856798264) (lf 9224227823600260169882) (lf 9224227823600260169882)) (lf 827459) (lf 3350935)) (node (node (lf 1466515) (lf 17046683688) (lf 1466515) (lf 1466515)) (node (lf 128107132035269) (lf 6567779557548658819084) (lf 128107132035269) (lf 128107132035269)) (lf 7449960491) (lf 3178869)) (node (node (lf 8191075032088930599054) (lf 116562057658446) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 62128917192777) (lf 1062942981286101034) (lf 62128917192777) (lf 62128917192777)) (lf 16980549845) (lf 1597504)) (node (node (lf 1368207) (lf 1004403881369075724) (lf 1368207) (lf 1368207)) (node (lf 1777865) (lf 6789203551122010554406) (lf 1777865) (lf 1777865)) (lf 14093884494345342271550) (lf 7600896311467144855576))) (node (node (node (lf 1812062219) (lf 10603560990) (lf 1812062219) (lf 1812062219)) (node (lf 139650796044446) (lf 6272523563778688778248) (lf 139650796044446) (lf 139650796044446)) (lf 8929278100447367282850) (lf 3424585)) (node (node (lf 1237015) (lf 13690830892) (lf 1237015) (lf 1237015)) (node (lf 13893197963) (lf 9002776796880513089548) (lf 13893197963) (lf 13893197963)) (lf 68727060930637) (lf 3473791)) (node (node (lf 1400995) (lf 954865381221597242) (lf 1400995) (lf 1400995)) (node (lf 1728707) (lf 134153036365940) (lf 1728707) (lf 1728707)) (lf 16577798329) (lf 1008913531397734458)) (node (node (lf 1089970077883973778) (lf 122606956314666) (lf 1089970077883973778) (lf 1089970077883973778)) (node (lf 1827019) (lf 1062952877561839658) (lf 1827019) (lf 1827019)) (lf 3514795) (lf 8265096191712208519192))))) (node (node (node (node (node (lf 155653) (lf 10603446300) (lf 155653) (lf 155653)) (node (lf 64325255864371) (lf 129757338665068) (lf 64325255864371) (lf 64325255864371)) (node (lf 1728667) (lf 846777896961245234) (lf 1728667) (lf 1728667)) (lf 3326217)) (node (node (lf 11476787339) (lf 7379508364282998194206) (lf 11476787339) (lf 11476787339)) (node (lf 21475369016) (lf 846754804398145544) (lf 21475369016) (lf 21475369016)) (lf 7315693637) (lf 3490125)) (node (node (lf 10268893331) (lf 16912449580) (lf 10268893331) (lf 10268893331)) (node (lf 44535388872717) (lf 7674674273965792755724) (lf 44535388872717) (lf 44535388872717)) (lf 139104127639757) (lf 89620398571544)) (node (node (lf 55528088969221) (lf 9371954898024021098554) (lf 55528088969221) (lf 55528088969221)) (node (lf 12544308438262711230546) (lf 1099008062188847212) (lf 12544308438262711230546) (lf 12544308438262711230546)) (lf 1908921) (lf 109962102112320))) (node (node (node (lf 1335443) (lf 12080021532) (lf 1335443) (lf 1335443)) (node (lf 16443220149) (lf 1098994318561935396) (lf 16443220149) (lf 16443220149)) (node (lf 15101305045) (lf 1071961177536184382) (lf 15101305045) (lf 15101305045)) (lf 3359007)) (node (node (lf 10671480971) (lf 9297996769550045495326) (lf 10671480971) (lf 10671480971)) (node (lf 125907840344261) (lf 846767998537875464) (lf 125907840344261) (lf 125907840344261)) (lf 7449944167) (lf 3539291)) (node (node (lf 12416393353) (lf 12482773050) (lf 12416393353) (lf 12416393353)) (node (lf 8707854109071898132676) (lf 8707601871202370748430) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 1144045712696983758) (lf 112161125400604)) (node (node (lf 31338833174565) (lf 1144030862041055296) (lf 31338833174565) (lf 31338833174565)) (node (lf 1827033) (lf 846774597486788644) (lf 1827033) (lf 1827033)) (lf 17114816699) (lf 1144052856904466556))) (node (node (node (lf 1351813) (lf 112155286831132) (lf 1351813) (lf 1351813)) (node (lf 105016045559979) (lf 1062972119015325738) (lf 105016045559979) (lf 105016045559979)) (lf 12986944728738600517712) (lf 3162411)) (node (node (lf 1712271) (lf 360488) (lf 1712271) (lf 1712271)) (node (lf 1646665) (lf 8707800026287440527368) (lf 1646665) (lf 1646665)) (lf 13282160193960349040680) (lf 3309929)) (node (node (lf 156136825397274) (lf 17046683712) (lf 156136825397274) (lf 156136825397274)) (node (lf 8781650092566125265038) (lf 1098968479770247204) (lf 8781650092566125265038) (lf 8781650092566125265038)) (lf 68727329415221) (lf 1597484)) (node (node (lf 24741897609229) (lf 950352988990685192) (lf 24741897609229) (lf 24741897609229)) (node (lf 5973385241) (lf 1098981674178215972) (lf 5973385241) (lf 5973385241)) (lf 16980549821) (lf 109961363914776))) (node (node (node (lf 9740205152082650513412) (lf 1135023662652096540) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 16912982202) (lf 122608298721342) (lf 16912982202) (lf 16912982202)) (lf 1925349) (lf 3506497)) (node (node (lf 14295670931) (lf 123151745286184) (lf 14295670931) (lf 14295670931)) (node (lf 7969930299079227113608) (lf 8560027917512914272268) (lf 7969930299079227113608) (lf 7969930299079227113608)) (lf 15906726059) (lf 3187075)) (node (node (lf 10805829785) (lf 123159530176596) (lf 10805829785) (lf 10805829785)) (node (lf 14027448525) (lf 1062947379332612146) (lf 14027448525) (lf 14027448525)) (lf 139104664330421) (lf 15033172003)) (node (node (lf 12819193999) (lf 122606285078542) (lf 12819193999) (lf 12819193999)) (node (lf 761883) (lf 1062952877293404198) (lf 761883) (lf 761883)) (lf 2089213) (lf 918817891968090136)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1134993975837704220) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 101716973740197) (lf 950357388916310052) (lf 101716973740197) (lf 101716973740197)) (node (lf 9224371956932425629850) (lf 9002893911361545863218) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 3244303)) (node (node (lf 1155085) (lf 10603724830) (lf 1155085) (lf 1155085)) (node (lf 1614019) (lf 103364831543304) (lf 1614019) (lf 1614019)) (lf 6778560549) (lf 3457359)) (node (node (lf 10671546503) (lf 123152819290156) (lf 10671546503) (lf 10671546503)) (node (lf 100344827939109294114947084) (lf 882808890453426188) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 138554371817676) (lf 837753098071392280)) (node (node (lf 88255274414894044026257412) (lf 1008916274136809536) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 729171) (lf 846768000416923684) (lf 729171) (lf 729171)) (lf 2056315) (lf 138549404860480))) (node (node (node (lf 872488965) (lf 1144013269854748700) (lf 872488965) (lf 872488965)) (node (lf 35737953542185) (lf 122608164323366) (lf 35737953542185) (lf 35737953542185)) (node (lf 16980353237) (lf 1062957276816310340) (lf 16980353237) (lf 16980353237)) (lf 3178789)) (node (node (lf 1171591) (lf 927828389891932190) (lf 1171591) (lf 1171591)) (node (lf 8412670172896167502018) (lf 7674647250169005228040) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 7986864231) (lf 3440993)) (node (node (lf 1946378259) (lf 116560715481146) (lf 1946378259) (lf 1946378259)) (node (lf 8707854107422429315212) (lf 1062952875682791438) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 62129722695761) (lf 13087146012)) (node (node (lf 57728185999399) (lf 139646433361984) (lf 57728185999399) (lf 57728185999399)) (node (lf 1728711) (lf 846777896021721124) (lf 1728711) (lf 1728711)) (lf 2072701) (lf 7526983234382605828120))) (node (node (node (lf 2617319431) (lf 927851479636181020) (lf 2617319431) (lf 2617319431)) (node (lf 103916399648923) (lf 950360688390766642) (lf 103916399648923) (lf 103916399648923)) (lf 1585320401457315920) (lf 3391789)) (node (node (lf 1319049) (lf 13422362664) (lf 1319049) (lf 1319049)) (node (lf 57729796874249) (lf 738678309214519308) (lf 57729796874249) (lf 57729796874249)) (lf 13282160193960214593576) (lf 3285391)) (node (node (lf 1302559) (lf 138551887888456) (lf 1302559) (lf 1302559)) (node (lf 53331750412365) (lf 1044926383753330726) (lf 53331750412365) (lf 53331750412365)) (lf 13724936101522781798452) (lf 138551552344108)) (node (node (lf 1351139264859291684) (lf 950373879711924232) (lf 1351139264859291684) (lf 1351139264859291684)) (node (lf 15101272277) (lf 9002947946860493013028) (lf 15101272277) (lf 15101272277)) (lf 139104664527037) (lf 123155503644696))) (node (node (node (lf 13490004103) (lf 1144052852273938460) (lf 13490004103) (lf 13490004103)) (node (lf 69823350956091) (lf 130856850522222) (lf 69823350956091) (lf 69823350956091)) (lf 1990887) (lf 3195205)) (node (node (lf 14295670917) (lf 123152819290152) (lf 14295670917) (lf 14295670917)) (node (lf 8560262142083443753096) (lf 846767998806310924) (lf 8560262142083443753096) (lf 8560262142083443753096)) (lf 16846250155) (lf 3416479)) (node (node (lf 123156108132504) (lf 15033303136) (lf 123156108132504) (lf 123156108132504)) (node (lf 123709085556937) (lf 1098979474886524984) (lf 123709085556937) (lf 123709085556937)) (lf 2023667) (lf 917539)) (node (node (lf 92487031319405306755432466) (lf 1004396184921784334) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 104576584825608356753915930) (lf 846777896424374314) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 3162371) (lf 1134990677303099416)))) (node (node (node (node (lf 1335429) (lf 113254932480028) (lf 1335429) (lf 1335429)) (node (lf 134702322573477) (lf 116011094540324) (lf 134702322573477) (lf 134702322573477)) (node (lf 8389402717) (lf 855787295641944120) (lf 8389402717) (lf 8389402717)) (lf 3424537)) (node (node (lf 9887797121270128132100) (lf 116558836432926) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 46734412161093) (lf 6272631650169745866760) (lf 46734412161093) (lf 46734412161093)) (lf 15638241445) (lf 3391829)) (node (node (lf 1261056275853262856) (lf 112162266251316) (lf 1261056275853262856) (lf 1261056275853262856)) (node (lf 112713566560397) (lf 1071960074803331084) (lf 112713566560397) (lf 112713566560397)) (lf 69826572574799) (lf 107212585173016)) (node (node (lf 1026919682161262724) (lf 1008918473160097856) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 974931) (lf 6789167521225479897124) (lf 974931) (lf 974931)) (lf 8523833451) (lf 1135019269370642508))) (node (node (node (lf 4630618117) (lf 13690830876) (lf 4630618117) (lf 4630618117)) (node (lf 12416622745) (lf 1004403883382341674) (lf 12416622745) (lf 12416622745)) (node (lf 778319) (lf 1062977068025610344) (lf 778319) (lf 778319)) (lf 3309861)) (node (node (lf 1695887) (lf 1144001175226941470) (lf 1695887) (lf 1695887)) (node (lf 8412670172895966150788) (lf 882808890184990728) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 15638257863) (lf 3539297)) (node (node (lf 10671579283) (lf 139650460008506) (lf 10671579283) (lf 10671579283)) (node (lf 100949364644900102929465414) (lf 828752502127525924) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (lf 1657386792662138960) (lf 13087522846)) (node (node (lf 57727112224777) (lf 9372081008709192351820) (lf 57727112224777) (lf 57727112224777)) (node (lf 2023647) (lf 8781478931584518651940) (lf 2023647) (lf 2023647)) (lf 1711436586065690716) (lf 10200875032))) (node (node (node (lf 11208417415) (lf 927853678659469340) (lf 11208417415) (lf 11208417415)) (node (lf 9224227824150620029082) (lf 1098994319501459506) (lf 9224227824150620029082) (lf 9224227824150620029082)) (lf 15101206689) (lf 3227955)) (node (node (lf 1204243) (lf 15033172008) (lf 1204243) (lf 1204243)) (node (lf 99135754527527676485861384) (lf 1044923083876270092) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (lf 7449976939) (lf 3457393)) (node (node (lf 10551960982613777367054) (lf 13691125836) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 62128917192783) (lf 882798996190953514) (lf 62128917192783) (lf 62128917192783)) (lf 16443662549) (lf 12482797626)) (node (node (lf 1400975) (lf 1004392886252634124) (lf 1400975) (lf 1400975)) (node (lf 15101272265) (lf 9003074047650059616292) (lf 15101272265) (lf 15101272265)) (lf 14093884496544902529118) (lf 837753097870065688))) (node (node (node (lf 900803497552822404) (lf 900806791724859422) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 17114325179) (lf 1099008066416705644) (lf 17114325179) (lf 17114325179)) (lf 1925315) (lf 3342661)) (node (node (lf 954862087250788484) (lf 12482723884) (lf 954862087250788484) (lf 954862087250788484)) (node (lf 13893214411) (lf 7674611223571009454092) (lf 13893214411) (lf 13893214411)) (lf 68727060930667) (lf 3359103)) (node (node (lf 417827) (lf 17046683760) (lf 417827) (lf 417827)) (node (lf 1008921229322191048) (lf 127555966599272) (lf 1008921229322191048) (lf 1008921229322191048)) (lf 17114783975) (lf 16913031292)) (node (node (lf 133603213598867) (lf 116009483894820) (lf 133603213598867) (lf 133603213598867)) (node (lf 2056413) (lf 882808892466692138) (lf 2056413) (lf 2056413)) (lf 3293443) (lf 918817894384107544)))) (node (node (node (node (lf 1335431) (lf 360476) (lf 1335431) (lf 1335431)) (node (lf 134702859493557) (lf 1004417077119418404) (lf 134702859493557) (lf 134702859493557)) (node (lf 6241820701) (lf 1098981675520393272) (lf 6241820701) (lf 6241820701)) (lf 3440925)) (node (node (lf 1171471) (lf 139648580960286) (lf 1171471) (lf 1171471)) (node (lf 97926681079912863791333380) (lf 7231862342004387381256) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 16443547845) (lf 3424599)) (node (node (lf 10268893321) (lf 139650057355316) (lf 10268893321) (lf 10268893321)) (node (lf 130306960629957) (lf 738678309348737038) (lf 130306960629957) (lf 130306960629957)) (lf 16040943823) (lf 1335324)) (node (node (lf 10847144904496058220550) (lf 1008919572671742016) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 581655) (lf 8707628904894762926116) (lf 581655) (lf 581655)) (lf 16980599019) (lf 1135030262339436640))) (node (node (node (lf 13221568645) (lf 917532) (lf 13221568645) (lf 13221568645)) (node (lf 11585104751532957909018) (lf 950367284923760682) (lf 11585104751532957909018) (lf 11585104751532957909018)) (lf 1827023) (lf 3227943)) (node (node (lf 13892837519) (lf 7600977379558972555294) (lf 13892837519) (lf 13892837519)) (node (lf 15503794375) (lf 1071960074534895624) (lf 15503794375) (lf 15503794375)) (lf 9076870068535266164902) (lf 3309923)) (node (node (lf 12550627467) (lf 14227767360) (lf 12550627467) (lf 12550627467)) (node (lf 131405532717255) (lf 936838893184614436) (lf 131405532717255) (lf 131405532717255)) (lf 16443662515) (lf 1335336)) (node (node (lf 10994736881380117200906) (lf 1135030259722092640) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 2023575) (lf 936852087592583204) (lf 2023575) (lf 2023575)) (lf 16980598973) (lf 927825091356885016))) (node (node (node (lf 40133852209159) (lf 1135019264605519900) (lf 40133852209159) (lf 40133852209159)) (node (lf 139100906021045) (lf 1062965522885083192) (lf 139100906021045) (lf 139100906021045)) (lf 876647) (lf 3375425)) (node (node (lf 12013723795) (lf 102258876825640) (lf 12013723795) (lf 12013723795)) (node (lf 128107668906181) (lf 6789140486433576091660) (lf 128107668906181) (lf 128107668906181)) (lf 7181262891) (lf 3195253)) (node (node (lf 8191210140627843104918) (lf 123159127523406) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 12396644407632502292552) (lf 1071950180540858410) (lf 12396644407632502292552) (lf 12396644407632502292552)) (lf 16980549813) (lf 13691805772)) (node (node (lf 1958055) (lf 116011094343692) (lf 1958055) (lf 1958055)) (node (lf 14564270233) (lf 846777896155938854) (lf 14564270233) (lf 14564270233)) (lf 17114816751) (lf 837753101091291160))) (node (node (node (lf 2885804043) (lf 837756396002181150) (lf 2885804043) (lf 2885804043)) (node (lf 175926223028280) (lf 846753704886501384) (lf 175926223028280) (lf 175926223028280)) (lf 1876069) (lf 3490121)) (node (node (lf 1677910035) (lf 13825065004) (lf 1677910035) (lf 1677910035)) (node (lf 8634004080183119200394) (lf 6789203536828359393292) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 68727060930605) (lf 3506559)) (node (node (lf 1466531) (lf 1008908577555349562) (lf 1466531) (lf 1466531)) (node (lf 1990867) (lf 936856485370658884) (lf 1990867) (lf 1990867)) (lf 2007273) (lf 107214866874426)) (node (node (lf 8929061900174174208146) (lf 12617777235) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 2056415) (lf 1071960076816597034) (lf 2056415) (lf 2056415)) (lf 3178761) (lf 9371954879332323426328))))) (node (node (node (node (node (lf 548869) (lf 900806791724777500) (lf 548869) (lf 548869)) (node (lf 64324987412517) (lf 130856850292846) (lf 64324987412517) (lf 64324987412517)) (node (lf 2056395) (lf 8707691962986127622194) (lf 2056395) (lf 2056395)) (lf 3195149)) (node (node (lf 11476885643) (lf 7527082316872943042590) (lf 11476885643) (lf 11476885643)) (node (lf 1597507) (lf 7674485120582419595272) (lf 1597507) (lf 1597507)) (lf 7315693605) (lf 3359055)) (node (node (lf 10671562903) (lf 17046683692) (lf 10671562903) (lf 10671562903)) (node (lf 59928820162573) (lf 8707691942095406694412) (lf 59928820162573) (lf 59928820162573)) (lf 139104127590605) (lf 10939990040)) (node (node (lf 88253503491431971867082756) (lf 918844280247222336) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 14564368581) (lf 6272640672762163413028) (lf 14564368581) (lf 14564368581)) (lf 1777849) (lf 112161125400640))) (node (node (node (lf 1597587) (lf 918833285130780700) (lf 1597587) (lf 1597587)) (node (lf 16443154597) (lf 1099000915631702052) (lf 16443154597) (lf 16443154597)) (node (lf 15101305037) (lf 1098982775300456510) (lf 15101305037) (lf 15101305037)) (lf 3408159)) (node (node (lf 1171595) (lf 9371783745845017919518) (lf 1171595) (lf 1171595)) (node (lf 112713432342661) (lf 7674593206973476683784) (lf 112713432342661) (lf 112713432342661)) (lf 7986815079) (lf 3318163)) (node (node (lf 7969822190145161576584) (lf 109963645616186) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 8117504253868195217548) (lf 9002749776382260445198) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 62129856946281) (lf 116559171977244)) (node (node (lf 22542605918217) (lf 123152819290176) (lf 22542605918217) (lf 22542605918217)) (node (lf 1777863) (lf 7674647265562168016932) (lf 1777863) (lf 1777863)) (lf 16846315707) (lf 10200776728))) (node (node (node (lf 1613957) (lf 116553870213148) (lf 1613957) (lf 1613957)) (node (lf 105016045559963) (lf 1071972721200316458) (lf 105016045559963) (lf 105016045559963)) (lf 12986944728738600517712) (lf 3244331)) (node (node (lf 1155209) (lf 12080021544) (lf 1155209) (lf 1155209)) (node (lf 57729796874309) (lf 8781587002582412951560) (lf 57729796874309) (lf 57729796874309)) (lf 108807456308923179341512744) (lf 3342697)) (node (node (lf 1279072873654468620) (lf 113263120072776) (lf 1279072873654468620) (lf 1279072873654468620)) (node (lf 8781650092016033906830) (lf 765703206855852070) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 68727329300565) (lf 112163272884268)) (node (node (lf 59926403964965) (lf 116011094310920) (lf 59926403964965) (lf 59926403964965)) (node (lf 6510288969) (lf 8707745998485074772004) (lf 6510288969) (lf 6510288969)) (lf 16980484317) (lf 112160387203096))) (node (node (node (lf 9740205152083657170950) (lf 1144030862041055260) (lf 9740205152083657170950) (lf 9740205152083657170950)) (node (lf 16912982196) (lf 122608701374532) (lf 16912982196) (lf 16912982196)) (lf 1990885) (lf 3522881)) (node (node (lf 12147957893) (lf 7516717096) (lf 12147957893) (lf 12147957893)) (node (lf 8560226109437932765320) (lf 8707601870102859120652) (lf 8560226109437932765320) (lf 8560226109437932765320)) (lf 16846282987) (lf 3219847)) (node (node (lf 123705863954585) (lf 14227996756) (lf 123705863954585) (lf 123705863954585)) (node (lf 123709085573321) (lf 103366442352696) (lf 123709085573321) (lf 123709085573321)) (lf 2023543) (lf 15033720928)) (node (node (lf 1071961176328683662) (lf 1004392886386851854) (lf 1071961176328683662) (lf 1071961176328683662)) (node (lf 1007691) (lf 6789203553321033809962) (lf 1007691) (lf 1007691)) (lf 2089185) (lf 927825091357048856)))) (node (node (node (node (lf 1106053) (lf 327708) (lf 1106053) (lf 1106053)) (node (lf 12416622771) (lf 1004400584444756004) (lf 12416622771) (lf 12416622771)) (node (lf 1810525) (lf 9002947954557074407474) (lf 1810525) (lf 1810525)) (lf 3293455)) (node (node (lf 24740957888523) (lf 109961766567966) (lf 24740957888523) (lf 24740957888523)) (node (lf 1630403) (lf 936836692550746120) (lf 1630403) (lf 1630403)) (lf 15906709733) (lf 3490127)) (node (node (lf 711652314142883974) (lf 102266661453876) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 100344827939107644646129676) (lf 936852085981970444) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (lf 138554371768524) (lf 918841536568459288)) (node (node (lf 98967120789636) (lf 109958679560256) (lf 98967120789636) (lf 98967120789636)) (node (lf 729159) (lf 8707610890496253411364) (lf 729159) (lf 729159)) (lf 8523849851) (lf 1135017070347386952))) (node (node (node (lf 2483101701) (lf 12482723868) (lf 2483101701) (lf 2483101701)) (node (lf 35737953542169) (lf 1004407181648838694) (lf 35737953542169) (lf 35737953542169)) (node (lf 16980353229) (lf 1044949475376562256) (lf 16980353229) (lf 16980353229)) (lf 3195173)) (node (node (lf 13892706439) (lf 954849988058808350) (lf 13892706439) (lf 13892706439)) (node (lf 7822338331541218279556) (lf 9002812823478508863496) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 7449927719) (lf 3473761)) (node (node (lf 1946378251) (lf 123157785346106) (lf 1946378251) (lf 1946378251)) (node (lf 8707854109071898083468) (lf 747687708834709540) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 13577312605488510992464) (lf 138551552344092)) (node (node (lf 57727112241161) (lf 7600977402648716738632) (lf 57727112241161) (lf 57727112241161)) (node (lf 2023635) (lf 7231952429390097743908) (lf 2023635) (lf 2023635)) (lf 14020088513050675347548) (lf 7600770210677578252312))) (node (node (node (lf 1543626759) (lf 1008916274136809500) (lf 1543626759) (lf 1543626759)) (node (lf 103916399583387) (lf 1004403883919212594) (lf 103916399583387) (lf 103916399583387)) (lf 15101305041) (lf 3457325)) (node (node (lf 1712265) (lf 13690830888) (lf 1712265) (lf 1712265)) (node (lf 99135754527527676485877828) (lf 765699906978791436) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (lf 15638257865) (lf 3342703)) (node (node (lf 10551960965571011592206) (lf 139651399532616) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 62127843434573) (lf 801734202898137130) (lf 62127843434573) (lf 62127843434573)) (lf 13724904574675183108148) (lf 12080930868)) (node (node (lf 1351139264859242508) (lf 1004417075240370184) (lf 1351139264859242508) (lf 1351139264859242508)) (node (lf 14564368585) (lf 8707908128071660404772) (lf 14564368585) (lf 14564368585)) (lf 139104127525053) (lf 10201464856))) (node (node (node (lf 10268778629) (lf 10603528222) (lf 10268778629) (lf 10268778629)) (node (lf 69823350956063) (lf 134155385405556) (lf 69823350956063) (lf 69823350956063)) (lf 1892547) (lf 3227973)) (node (node (lf 98966248243332) (lf 1135030259721961512) (lf 98966248243332) (lf 98966248243332)) (node (lf 1663051) (lf 6567806579146423091212) (lf 1663051) (lf 1663051)) (lf 15772246187) (lf 3441021)) (node (node (lf 303139) (lf 138553498501216) (lf 303139) (lf 303139)) (node (lf 14027432137) (lf 104466222415934) (lf 14027432137) (lf 14027432137)) (lf 2089207) (lf 1335408)) (node (node (lf 102816485367955) (lf 1004403881503293454) (lf 102816485367955) (lf 102816485367955)) (node (lf 1827037) (lf 8707691958588081111082) (lf 1827037) (lf 1827037)) (lf 3227907) (lf 1143997876692058136)))) (node (node (node (node (lf 1597573) (lf 7516520476) (lf 1597573) (lf 1597573)) (node (lf 16443154611) (lf 122608164306980) (lf 16443154611) (lf 16443154611)) (node (lf 6510321693) (lf 882808893406216248) (lf 6510321693) (lf 6510321693)) (lf 3490073)) (node (node (lf 13758472331) (lf 123155906297886) (lf 13758472331) (lf 13758472331)) (node (lf 46734143692805) (lf 6567779555349635563528) (lf 46734143692805) (lf 46734143692805)) (lf 16443613413) (lf 3424597)) (node (node (lf 1261056277933662230) (lf 123157382692916) (lf 1261056277933662230) (lf 1261056277933662230)) (node (lf 130305886871693) (lf 8707800028486463782924) (lf 130305886871693) (lf 130305886871693)) (lf 69826438291535) (lf 1135014318682636312)) (node (node (lf 1026919682161262724) (lf 112157702848576) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 679959) (lf 846770199440212004) (lf 679959) (lf 679959)) (lf 8523833403) (lf 1008922877850550356))) (node (node (node (lf 4630814725) (lf 13825064988) (lf 4630814725) (lf 4630814725)) (node (lf 12416614552) (lf 116011094589482) (lf 12416614552) (lf 12416614552)) (node (lf 1040479) (lf 1071984267280367720) (lf 1040479) (lf 1040479)) (lf 3326245)) (node (node (lf 10671480971) (lf 7527172388865490616350) (lf 10671480971) (lf 10671480971)) (node (lf 5302198343) (lf 936852085713534984) (lf 5302198343) (lf 5302198343)) (lf 15638257831) (lf 3162467)) (node (node (lf 10671579275) (lf 13422362688) (lf 10671579275) (lf 10671579275)) (node (lf 100948774286038799349235726) (lf 103365100175396) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (lf 1657386792527921232) (lf 89620801388574)) (node (node (lf 57728185999369) (lf 9298167932724164952142) (lf 57728185999369) (lf 57728185999369)) (node (lf 1826967) (lf 9002839860469435924516) (lf 1826967) (lf 1826967)) (lf 1711436585663037532) (lf 83567179005976))) (node (node (node (lf 13356032135) (lf 954875276826345500) (lf 13356032135) (lf 13356032135)) (node (lf 9224227824150619963546) (lf 1099000916571226162) (lf 9224227824150619963546) (lf 9224227824150619963546)) (lf 8302034753247350751392) (lf 3277107)) (node (node (lf 1237139) (lf 917544) (lf 1237139) (lf 1237139)) (node (lf 128106595147973) (lf 1062937482385784844) (lf 128106595147973) (lf 128106595147973)) (lf 7315742763) (lf 3482023)) (node (node (lf 86441664369572064459407374) (lf 138552156323916) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 62127843418185) (lf 936842191719497770) (lf 62127843418185) (lf 62127843418185)) (lf 16443662517) (lf 13087752250)) (node (node (lf 1958059) (lf 950352989259120652) (lf 1958059) (lf 1958059)) (node (lf 1843417) (lf 9003083054849314373668) (lf 1843417) (lf 1843417)) (lf 14093884496544902398014) (lf 7379535382582227583000))) (node (node (node (lf 1006739467) (lf 918821190502776862) (lf 1006739467) (lf 1006739467)) (node (lf 140200551866527) (lf 720652915320127496) (lf 140200551866527) (lf 140200551866527)) (lf 1925283) (lf 3375433)) (node (node (lf 116560313335940) (lf 524332) (lf 116560313335940) (lf 116560313335940)) (node (lf 15772262603) (lf 8560054939110678544396) (lf 15772262603) (lf 15772262603)) (lf 62129722712109) (lf 3383707)) (node (node (lf 1351843) (lf 139654889193596) (lf 1351843) (lf 1351843)) (node (lf 696403) (lf 129754989854828) (lf 696403) (lf 696403)) (lf 2023657) (lf 17047249022)) (node (node (lf 837768498751226002) (lf 122606553661476) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 1810587) (lf 936852087995236394) (lf 1810587) (lf 1810587)) (lf 3326211) (lf 9298077831044803428376)))) (node (node (node (node (lf 1597575) (lf 112155286667292) (lf 1597575) (lf 1597575)) (node (lf 12416622757) (lf 1062965521542905892) (lf 12416622757) (lf 12416622757)) (node (lf 8389369933) (lf 8707800052675719594040) (lf 8389369933) (lf 8389369933)) (lf 3473693)) (node (node (lf 43432789794827) (lf 837756396404949022) (lf 43432789794827) (lf 43432789794827)) (node (lf 97926681115941660810297348) (lf 7674584199774221926408) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 16443547813) (lf 3359067)) (node (node (lf 12416393367) (lf 837768494254080052) (lf 12416393367) (lf 12416393367)) (node (lf 121509793800333) (lf 765699907113009166) (lf 121509793800333) (lf 121509793800333)) (lf 17114718439) (lf 1597468)) (node (node (lf 10847144904496058220550) (lf 113257214492736) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 974871) (lf 8781415881189735350308) (lf 974871) (lf 974871)) (lf 16980598971) (lf 1135030264486920288))) (node (node (node (lf 1155205) (lf 16912449564) (lf 1155205) (lf 1155205)) (node (lf 11585104751532957843482) (lf 950373881993625642) (lf 11585104751532957843482) (lf 11585104751532957843482)) (lf 2089183) (lf 3260711)) (node (node (lf 1171597) (lf 8265069173412979130398) (lf 1171597) (lf 1171597)) (node (lf 13490512007) (lf 7674701293364533772296) (lf 13490512007) (lf 13490512007)) (lf 1908841) (lf 3342691)) (node (node (lf 837756402512576650) (lf 15033172032) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 8781650092566125297862) (lf 1044925284241702948) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 9224480056519836713138) (lf 1597480)) (node (node (lf 12550758539) (lf 1144052852273938544) (lf 12550758539) (lf 12550758539)) (node (lf 9076798002143725928598) (lf 1044938478649671716) (lf 9076798002143725928598) (lf 9076798002143725928598)) (lf 139105067245757) (lf 98966247473176))) (node (node (node (lf 40134926082057) (lf 1144026463994478620) (lf 40134926082057) (lf 40134926082057)) (node (lf 12685099188) (lf 1062972119954849848) (lf 12685099188) (lf 12685099188)) (lf 942183) (lf 3408193)) (node (node (lf 12013756563) (lf 1008908577555300392) (lf 12013756563) (lf 12013756563)) (node (lf 128106595131529) (lf 846766899294666764) (lf 128106595131529) (lf 128106595131529)) (lf 16040960235) (lf 3277173)) (node (node (lf 8191210140627843104910) (lf 13825343566) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 12396716465226540220488) (lf 1098971778305130538) (lf 12396716465226540220488) (lf 12396716465226540220488)) (lf 16443547861) (lf 13826023502)) (node (node (lf 1564815) (lf 122608164110348) (lf 1564815) (lf 1564815)) (node (lf 1777817) (lf 9002839861568947552294) (lf 1777817) (lf 1777817)) (lf 17114816703) (lf 9297996766251510611992))) (node (node (node (lf 10403029131) (lf 1144001175226777630) (lf 10403029131) (lf 10403029131)) (node (lf 175926223028280) (lf 7231754255613330292744) (lf 175926223028280) (lf 175926223028280)) (lf 7315726437) (lf 3375437)) (node (node (lf 2080579607) (lf 14227767340) (lf 2080579607) (lf 2080579607)) (node (lf 1679437) (lf 8707664920497642422284) (lf 1679437) (lf 1679437)) (lf 62129722466349) (lf 3539327)) (node (node (lf 1351717) (lf 102262098100282) (lf 1351717) (lf 1351717)) (node (lf 1728659) (lf 1062957274937262148) (lf 1728659) (lf 1728659)) (lf 2007225) (lf 1135014320964337722)) (node (node (lf 1089973376418857106) (lf 14966816928) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 1826971) (lf 8707800044979138199594) (lf 1826971) (lf 1826971)) (lf 3211529) (lf 1134990677303492632))))))
set_option maxRecDepth 524288 in
private def p19728 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xf2435f8448958304c40a2461388ba184a110c12b01fe08840a84abf84560a12559c10d057e0efa556c6250dee2aae32e8280954f0e4c2244a9f8aaa157c543c51b0a3e11ea540c5570ac211ea2acc3770ab1273e2c885b2939b10dc4e64581886e16024e6c4490d521bdc2c0c6250dea16022e0c4230b811bbe09b80a502b51b3604186bf84fe1aee35886b30cc9185e20886168d731aa434bc6f70de9170613785c08d2b0f24224468f8bae1bd437b865d04fd19e637686ea8caf10e4135813302a1195637786390709194e34c86b30de216ca31fc6950dda19e231ec5b30a1e020a31cc6e30d2d18c620e861786ee0f041c28c530105173634a86ed0c25170621b858f04c21bac37686270df216060a8839f0bad15661c2853d8d2e1b8c30e81448a1f1a3c37544bb8aa6156423d449d989a051222ec6ed0c35116e312832f8dee1972130c58f0b6508860a286250dee18620ddc1071879063621d8c5e8313019431c86e50bf9015e0bc84bb00ad037e239847701be07f20c2c03f0135060e3598616800f123c285400380062afc29e8aad065e2a7c0b781831592081c245853b000e08e411d8aab156e07540e881d7150e2a9c5638051095e068431c863b0dca1b9c316865303d600140c581a51566086c64940078a7a2ab40c18ac90a760cbc54f820702de06245558007154e076c0c28a8700fa06f432386e10caa07a2003c189155614f45568183159214ec1978a9f040e05bc0f486570d9a18fc324818d150e078c56384db095e001a0c6c07d00a211740de41898a7a2ab40c18ac90a760cbc54f820702de07540e881d7150e2a9c5638051095e07a463881a0830b07440ee8c831555060e55b85c5044a099a004c0bf03cd001e0d080090379000e1978a9f02de000c0e98aab000e071c0e28183158a2adc54081d903be07845538a87158e06940d4807d09b612bc5598ac3031206f432386e10d76160429e8aad065e2a7c0b78ac9030a14ec2304189865e2a7c0e98aab000e071c562800303b22a9c0d48ac303c22b1c25784db03be2a1c02881c515022adc0c1853d155a05bc11c8189159214ec0c284610d7e196c32181a0830b123c4e689cf05122b0419080430a1e170404d4007800e1b843238c64800f000c29e8aad065e2a7c31886bb030a07640f08aa7158e06940d484db095e2acc5618c8d02de081c29d8007031906162f7818483131734001832f153e07645538261034a08745594185865e2a7c2458ac9090e2b142468ac10006061422d816f008e0e2424e8321150201e40ec81df154e2a1c0d280511566003411080d501ed000e631832f153e05bc0e98aab0d722b1424384d7038e18f437086470376000c0048189193e066231ec16f0c6218f40c4800103311ae655b81d315560cbc54f816f0d7208e40ef81e1150e2b1c03e84db095e32140de46b983a62aac29e8aad065e2a7c0b781df03c22a1c56384db095e067431c863b0dca1b9c31686b918ee328c564848b0a76062c003c00708c1328e2e6826498ef14f4556832f153e080410382610b9a2b22043c087081931960f08c83065e2a7c0b781df1945318e0ec8aa68a7b329429e8c6518c62a0229ec53d04222ada29ecc77156605f41978a9f11e6082429e8ac8994f17141334ca5956e084412f4ca399462a1a635c17d01b6085c6354ca380fa06ea22ec45d034131de55b820b18ee08da650c40d00fe0c5404d46738d4e19ca632c32f153e07146324c9f98fa18b264ec3170646103264dc0db03ed326606d8c97807e03ba64ac3150819324e12f8ab699230afc0144c8f84d62202570c17d15c132362c08ac880af015c0d14c8b808e127229ec53d15c1322626f8508990f04f409d80288c0f1b9c3034c858c8e17c40ce4c8389b62b1a2f6c5ed0019173e0b881e88b83173c2e0807e8dbb1b7437386c2856b0a3419082b4832f05dc0228223032d320618e831308191946372865098ff0a3415a46df8962134a364c6cd0dbd063e0bb8041031d17e62fc86c898fb1b9431c4c7b82ee012425081948be317c431e4c7988c217e435f4c7782462a3a632cc651555138627084e3081931d627285088be717cc32b4c73851a012425082b2833705c40cd46458dca1912638c63b0dce194a637c04518db05dc0c74c6381922a3a197c17718c6088c55b4329865e0fcc194466f8dc219ba635c53d03f931a60bb80490942064a633c4ef0112070a632c24b156d318e022818e98c317c435d846098bf10941e684568a1b1434232850e833b05cc028819c98bb1bdc31242ed809a0bb262dc43b07aa0dcc22b4c4b887a312a62cc2dd05ae0efa62bc4e70a49169e2d485a708f513a609b802885db12ac0cf42e785da0e9c173449d851a0e2424e82b489cf13a4273840c98ab0f740934c538d56133637686948997133422c84ca98a304dc0454c4f883a0e0c0a186970dc61872626c61b0d1f1bb435545fb8bf61a3a1ccc39f0732175a1b0c43d05760bd41b0834098970aec1a24c49857610ec1b38340988f167c2e846298bae18a435986fc988b04c411e425389de1032128c25308160942621c4a509b61462620c10b026a058a61fc5050a0e11ea61ec13902b930ee29585291869020e21983c10822112203fc07f01061032570c0db03f52a760b7818894ff2a74019802f14fd2a76570802d1539) (ReplayFast.packedGroup 6 0x163c2eb4cff84ee17aa64fcce10b651a8617a833e8beb17d43504c9389260ac2642c23904c9313e17883349567105c67e4aa7958e03b415846f786160f9c2da46ed85ea0d02373c3e902891b9628a83348dc7324c34a46e185522b1a36bc4f30b691b3e1e98cfe8d9708bc672463d882a18f2363c433193d1af62198c84844310e41104559883a156235bc433154d1ace1bb8c4e8d4f108c0a245d988822aca176c1af05d9054e21c8152833305c40cc444d886611320f5c17503d507a60ba81e883db05d40f641a182e206820dec17303790a76144829c853f0a2414f429b85120a6a150c28905410cde21a8336889710cc22545d7886e175a0abc43902ad053e21c814e82ab10e40aa45d5886e176219dc4370ba90ce621a833a866b10d419a418b886a0ce20b7c16f0315061e0b781868d3f1acc34f46218d66188233ec6b30cf917be37085ee8c031b84300466d8dce19b2317c6e70c5d1a0e36b86828c9f1b5c32743a18dc60e822fbc6ed0bed1a0637686808c9b1bb4326469d8dee1a7232cc6f70cb1196e32d86ce8d4b196c36346938cb61a4a33ac65b0ce9183e353860e8c071a9c30144618dca11822f6c6e50bd91a8e37286ca8c171b9430544618d6e1182350c6bd08c10fb635283ec8d3f1a8c1f6469d8d3e0fb22fbc6a107d90e8634e83a0801b17dc00645ef8bde0032685c4ab033f05c40cf4445886611120a8c43902a133f61e484478866111a1c5c3cf08560e2a2edc4370bb5328e21d8ca2993705f464d419582ee0652156c28d05590ace14682b28a7f0df429f419382ee064a0d1c1790345115e21d845685fb0a4417e42af851a0aba158c28d05610d0621e834085870a3c16141c382f6070a1a1c43d06850cfe21e833e868b10f41a24347887a0d1a2f1c43f0bc507f60be81fc83ff05f40ff41fb82fa07ea0fbc17d03ed07e60be81f882c311040b0415b8882056a0aec44102b9057e220815e98cb0f5467e45738ae63192633c17b18cd31062208c4082c711040b14d0985760da41754d0785ea0caa682c5c30651340e1b782e49a0310f415d83be99ff049c0718cb68ddf110437746558a96195267ec43b084e0db422b4cfb88462b0267cc6f10d0b1acc342465586ee108c32a4cf78256051267ac5110a5d33ce2c784230b65195632a85b28c7f18fc167469588661a52052c0a5015600a261ec107187911262198448810b179404246ff843608da334c41d158106460bb8190810b02142f48900810b23dc04288f5120e199e219859704da33bc14083910cce175c33486fe8b3b16742cd847a99e30d94192467b8dc619ea311c6690c451bd637b84370dea175a677c4170866112430dc6ab0dda186c5604ced882e165c0988271139b2734675c393072218a262fc44105760da462f4ce9852a0b5233bc1190ced339e04c802887070ddc1c140858bd20212672ccdf0509333e22e865e8d6310740a24625856e0b4a1dcc16b18b50216480808511ee0ee4673826f0c561ee21dcc90107720f04462808511ee339447980eb11fd0ee604288f7118a0f7c6728ce90b3e23cc12e823501d623fc67384170872240c22486ad0dc619ec35886b30db21aa437b86f50c4a04ac137815102a603ec1ce839f013a176c288851511fa10f46678ceb07720d141a383f30ba213cc29b84c106d223e2675c9030b1612fc6754ccf86920d6c6674ceb887a14dc27985d107e210bc1df88fb057623e414a82ce99d315744794ce599ca339e2f2890699cb105c095843904de2a9c67245f5801a1a9c2fa462b882e04ac21c862a99cb08b413f4ce381fe045a66ac13d05f210321c2c3770709312635586ed0c36051a34cc0b5189102162f480848d0f1acc34c41198dee1a1a089c1190726044a63bc43b02ce31da042c87b010a09744798cd5120133861f583e30289335647b8433118a08b40dd827319a9337e08b8cdb8c2a19820ddc44104e606ea1c5c37907151b5636b86d4810b179448388f7010a21ea0f7c1290289021613989010b3e04e412b825502fa11044628cdb046608b43a287b911e6041c0f78163010a337605d8cbe99b710dc6698cd599b233543dc4cd98272335e22080b102c5335607d8c9e99a711040ddc165037533461e28116999b041c220816502b6049c0528ccc999f312c47c4ccd81c232da665ccb50505116e13580ff04fe116c32b4cc98cf2197a663c423028a331630981168c5310dc314468f886e1a3a661c0ed01ca00a2660c2f5081932fe0738028997b188435986f08c5318a40a84cbb865e0a0265cc07318a932de037806b00511a6e37b869b074132d633486668d1b1b5c3464c3d888209dc61e4445878e0d6c2224cb381660d82658c4b709a532be03f8028995b0e7408a4191892a0642655c135005132a605a83608d2b105c34a4aa78cba199437b86b30c4a1ac455381508c571a5407f86b502a219a43154ca596ce2dec1048b369947109c1b88456993f105c1e48695022e324e35686158dc61852646c5710ada11ea2c0c6f70b011bae37686eb0b69321632e86650dee1acc31286b102a20f94224432f865e1bd2561c437082e2b0a641c44118ef09cc0dd4c71807e03bc010809a98cb0df42d0853e98c710fc2d282770bc5317e059834087170a8c1c54c5386ca0bd41934ac9891e1422563c37907152b1635986b09587)) (q (ReplayFast.packedGroup 6 0x61c06180cd13e627bc4e183ef14de279a105c18710fa08346fc820a90fb082c6fc89fe841b030c4f841e5830e10ec22081e51baa2792105c43f0882082c43f826b1211082e137826d10f907966f2820d041607941ff83fd140237ac0ea825a841b030c4ff41e5830e238410c89f111c2083410c83ff07fa10fc220827b03ca0962470c18711c2077c4f348e1830e09a40ef89d113ca03344e189af118a069c47049af838a074c4f641ed8a7607b20c3c1871bca274a1f7c3ff07fa088c10983ee830f061c4e94871892a11be01d8192830f061c04e83ff07fa37d4438821707df377c0e98258874b285c0e58a6a842f21c406880cd087611040b6817d07fa0ecc1da83b707de0e9410b80db01ce17442c581d900b2123c1ff83fb07660e940e9808b005211bc14682e509a521c612e8dde830f061c4f089db13be37d412e80cd1382272c0d88870830f10fc21d8a67135e061c2f589cb84ba088c6f58a18830f0334100843f0876110401985eb04ba05b40888deb14b6272c0d8804b00c2376c0c349af94ce033452c89ae9bb7180c31a4a5994b22724537c1b1118926be06880cd135d29b6235850a94cf03440668a7114de26be4d78a67044e285a533c3fd07de17446fa49af876a0e9443c858b1bb610f41fd83b307de0e944e48a69142e29b41998c6914ce0b941938305059226ba537c07704020ed41d28033039629644e48a6914d606c4025887914de162c2458ddb02de29b431683330c16028a538c2231bea09742e48deb14e2072c50c49d393fe37d412e8ddf1be523a64e989ff1bee23a46fcc25d1be923a64748a009bef37d42e48a050392074c4fd4df5887e10ec2f54df39bd628026f2c2351bc937c6091816c9bb7376c4f44def896e068a6f6c8af052a22a26f5c8e9087e11046f4c88d128a09c44924de78666310a6f2c43b088205b26f1c04b00c1262e1e3898a91d311044748de184de09b444548e9887e110449a826b113921e621f843b0b8617aa438c43f088221c421f844110f221cc13888e890f310fc220826b04da21e26efc43f088209ea6eec26b1191374e35b8280945f01346ec49e987fa10fc21d83ef1ba617aa470c8e103be07644f448e193e6076c51748dd80a23762438c8dd10e209bc4704ddb896210f421f84df0a493766257819e9baf04ac20b81429bab08d40b64d678782359a6e9c55d0ba137462638d8d8d4a190a0c3c033030d047608e8d8c953b00cc54e4dcf80ca373633a86049b9708c43634dc987b205ac6514dc7856e0d4419b407580a6047403a4dc587a210b42ad8ac69a5710bc6954dc385be124c01e82b29b830f1c1a884469a6f0f1c22646fd8fc60e2c3f246fb86aa1454346833b07220e6c2238d3706691a3637d86fd0d1a2b1419a838f088d36061e3835b1b01173e29d85ce9b5f36bc3574dbf885a10bc63f4075807201d25fdcbbd038a2c3a0ffc0db03fd2e5e5fd8b9715e6071c56f4b9783922e5a5fdcb13178207145fd4dbd839230c26ddc0bf01960d026dcc00f003603c25f4c49b03252e5e0e58b9695ff35bc5604aef95de2fa40e381c515fd2fa65d481c915b52bbe5f48b9303962bba662c3c9198936de01080f69b6b00fc07b414b884202440a4414182820f940a54db38826111a6d8c41306b2111a6d7c6d50a6536b637d868d0dc936a66d48ac69b572b1c06d8da9808e03ba274cd9f014a367c0b0815f021a13a2056c0a7015a00a26d3c46703f118de35286369b4b04e40af42e987560eec1744da386de0b9a6d0c2c1015e0d026cfc135021605726cec54b0c2d366e07f86c6998b105c6628ac083170bc40c542558b3e09526ccc13b03f5343e0868d0e8dcb0d5c17882b70dc9365e05881609b2b13ec2c885b49b2711cc2854d918d3e1bc2329c6530709363e28085b49b1b035c0874d8b808a127c0ca4d89808e31fa35cc3e308910b862ed86b9088d0b6617082d9077d361e25a84b3077d361620883849b0714841a14d7b9af62dea6c0c0f9088d35fe14a83829afb2b142234d7b96c6081c59b4a5194de285c1038a509af3105c67b40f98dea1aa2079c0f9002603ca6b5c41d1ad6020a6bbc69d0c3135d614e800d8cea00326b9c58f0ca935c667d8d6f989a1a526b6c41d0d2a35ae355845d19ed35a6148840c9acf104422349cf8a96273a6b2c4bf0a69358e1de81629ac304cc13885971399357e02081948383070412b4d5d8cde0a726adc4fb103d356625b800f03450ac624c82b0817304dc05c815a867314542c786970672175404e826902c1355e09581509aab0b0c1df4d53989a11226a8cac50891353e025800c9a9b16942f14d4b85760cfa6a4c6ab193f117433c8c9e9a8f0f9c1864d458de22b142254d438ada14fa6a0c0af005134fe1598499065534f62cf825d0ba134ee2508c7e9a730ef40934d378d1a1aba69ac107024d34ce1a68c4e9a6315b40fc43398d2e04642c7851506760e6c19c4d2f89be142a656c67b05a10b4e65682d29a5b0c34341861e9a5716742064d298b1e0cea2e6c5cd0225349e17b847a9a4b0fac2eb4d23837e095a690c13902c5347e01080ee9a3b0aec1a04d1b85f20c9a68cc4970b15345e24b85089a2b0bdc2064d13816a0d0a682c38b054634120a7c0ff0256053a31fc419052a18fc1c145fb8bf61b62688c0d902b5343e08580289a1b) (ReplayFast.packedGroup 6 0x4cc2cb8ceb0899054e34b8c5d02a509c64c1827104d6268a4c1c97904de260a4bfc9810a2a25fa731c4150895391e35586791c53105472246e18abe0f44370445b845e116a453c9f1114d0e9e0b483a69b0b0f046c249f3878627ca169c3cb05a5279e20a89e68c7f0f0c31f4e119c220c9a4e4c55b0715148620a8e468a3b04cc34b8c5d0b2e272225dc5210a3a12ec7144e6184de25aa2c0c52313810556137858082a7054c0aa83eb0731397e11682849cbb133c72dc2bd05c5396628889c184ea353237ac35507dd1af637a865c8bb7317434b85d50bb60fac4e046b984de197433286bd0d2e2b1435c83989caf08ac2c549e58982279272ac291051a0cb2729c58f0b6939461bf837d03f5393e36a83ee9c7f148c725446188c215324cfc6fb0f91022e0df808a931f38fc4cf898e9c7f0d6c71f434586d20d1204fc09f0a2e17d22d8c3690b6133d625f8cf49ad314041864d3b86f635a2161cd3b0d5100761df801d0585393620a82609c9702d41b28e4985ea0d0a723c50f0b6937ce17a8df3068d39162c88e4389fa16d2660c43d1981390633686c2995b0d446568dc0933f0d6c4cf4d53882e354c6eb4e3f86aa262271ec2f9192132be1d88109195d34e602382e497f70d645fd43a9875234e2691cc871a4600a271dc015004a03ba71ccdab0ae538de04889389c6b0d6c1ac8986933f0d444cf4e33838e2d4a711ce2304fd38c602280f69c5f10bc69e4e2d86b6113269bc2b71a6e1aa408c8d329c5735443324e29987e1742713c65f050938961378840992b10b41bc859f0b8a093464a8ac69c47197c22e8ce09c43020c41c49f184de27c270fc6b704fd1afe35f844c868b0aec1a24e1d82fa05ec1284e1b9b42321a70cc6ab1c2f11746bc47298e5232e2168c2b706960b4224bc499092e2b1a70ac03f01e12df614a835716f9384e3098ce29c2312642844e0f884614040a58cbd0b691bb61b286ec9c1b11ac284472987761ca2705c4770a11194e20d86529c130dbc1518326828f0a0466781469c0f03fc3e84e05805e05ba701c86510a20a5442e4d3f9a7e0c9a700c1451bff333c1404dfd999e052a36dc3710319118623086da9bf702443dc4df98a0213ec4814df784d637922d7c30b1afe16ba556caad02a1299630f86230d061bcc5324da3854601cc6d14df3875a10326f5c2a3079e324403682e49bcb164453485b29bc30dcc0c642a985522752656ccad0d59377e20a84489bb709ac49946f7883e1bda6eac26b121d247e135891e9b4b107c6c74d95873e0552277c4ef05f929ae1358a6a9b271b4c29b430f99f20c3a6c4cd7f061d0d9e1ea82bb06ce0b92648c28f1921181e30385fe9aff0a4c2a089d49afb0dac0c64d478b1e16444c0441985e210626a0c26f12e126a6176804d0311261632f83eb0dd525f61a78c4e8b570da4625447988f225f4137898488f309ac13889a888eb11e423a82910b5534ee34b85da8093012469d424189fe14da0bac17302ea09020ffc1ff0451347623484770a15324e2338d9298ff0b6c6494c498942065a611c49f10f902a60548d4097f70d344cf4be98ede1dcc0144a73893236222d8c2bb0b6129c620684e70a460bf2537c6d50cc527c61358934914f37844f888a694d7107c6ca8a6999920a02533cb6f08aa308a532c5b507c6351a52dc4fb09792966147837b077d294e27f8532948b07740ec85e280b3042402c49f184d627c2394c2eb05ca124c63f441986ee10642fb47278e4e1ca401445fb8e3e1c7401440698bf614d2033c067000201a2516c7330e6a00a250cc2731b49282e05a8a0786d23472500c26d10810d1605a8523068927fe1a78532874f0dac22b83a707560d04204815a93e710646bf49f184da22724f7c41f1b2918f62a5863c8f2b139428545cf840a173a2e0c12b0b81047621f879480a7014c08e403b807631b24f6c2271b1527a60f8857293cf163c13789cc93cb11141ad86af0daa14da4f1c351056e0cd24f0c1390882167c217840c93b704e40ad49d982ca041c09386ef196d1e561bd828f07be15bc1df474d8b2e1bea3a3c7470e9a1e5427f87a28f27294c510820714e9194e2a586528e9735f437847478e8e13ec280874a8e8f1e4c27e874693ab0f342128ac693a70a44147836b016a0d024e8c28d0522109c1b883248b5716ac20649cb97f62fda4e4c2711387175c4e0c39f02a126b6146828f00e60f741724879882231246b345b78102070a2d8c0a905f60d022acc3c50ab112f62d883e30b6d0fbe27e8532856b010c24c82b4842f085c1f784bc842f27fc21d843f097a17ac43c81df0192379410b8228897b29940c389c1087e10f44d1843b135226b41aa84bc9383061c13483ff07fa37ac12b81d7128210ec49f843d127614541aa8a0701a229ca25ec9ff01a229a21d2c1d1097908361d289de830f08340c389fe935f05f40bd825889e313c423d420d9bf20832176c17105d924264e48a17034e28b231bc637098921e643c89e8830f03240c348e980822fa2470c49510fb01040c9420d9bd6061c6ef80c91401082e10589d9038e278a105c1c5039629120f2c9d51416072451041878416061c0f280c313a1079610580c3041a07940c38a71135e21f2106c20b030e083243ec3ef13cd082e47481e5830e082c0f289e503be28020f2c20b03ca))) (q (q (ReplayFast.packedGroup 6 0x25b44b983c91bbe1aac22e801919f624c200cc04f0f9e20f44b689730792377c355845d00ba255400c88990256382200cc96d12e601741bc84410272276c139813907a21dbc3b98407060e02ac00c808902a2084412d4307880e04e402787cf107a0f246ef86ab0cf211744aa84231232050467085b30b6a15041838dab158e011c077802101ae152427780b30a8a058a2a4c04f0f9e096c2a2c2690d7e250202ec04f0f9e25b41e4883d12e6108c3b8876d13ce0bbc17a895f1906246466d86a90d561ab408c845d0cf219ec353814119c204b409783d10b6616d42a085490a8a0e2c563894b05260d4415b89e3195a0b3c26a805d005a12942fa4cdb809e1f3c34a883c9907279c17c8409009e1f3c4b683c912e6377c355845d190622646bc883c9907013c3e7883d12da25cc1e48ddf0d5611743b78773015633ec67f8930815703b46618d0f0156058a622c40b19ad279e02787cf12da0f2441e837912e6377c6b886ab126211743538d790252226422089db881a16942f54385883a0e12089c28519b6044a36cc41d028518c620e845d099a050c1c1812d025e12246ba45db8bce25d22cac12d0289164e21b841d06ee04c433485971aed054620382570112330a027cd0102a2013c2f541558256279a027c04f02a225cc4a08d0112ea20f40b38e92809f05444b989411a0225d441e8e93107a34044ba8941009e24640a8897302aa09b436886d90cb2197c622827f040a33ec65e8cf282ab320c4984151907a250468089750bd225b420b815502ca2264137812b1af2186422e8c5d0d5605441c9844882ab20f44a085e912da34044ba8417009e24640aa889904de1adc13f822d11ad055641e89410bd225b46808975082e28644988153826209b42cb81450207186422e86970d56175c1c88448813f041c0b2815c809f20f44a0809f126234044ba826d009e25cc05dc4231bfe2b02027c04f016f17a44b6409f81c2013c4b6876f0ee605ac04f8899020e276c3778cdc813f25046808975107a1af46ab404f9a0225d47518349128220f420b844b0d52013c04e8153113202ec05b80e101ce2fa2027c9411a0225d404f89311d5a2264137804e813f34044ba883d082e3a8c1a4844b0d521dbc3b9851d1d55013e07589671a0225d44a0883d082e3a8c1a4844b0d5613343548c5d0ee21db475688990256054c0aa81510bb6013c2ca859302060f0420b86311aa60e0c01a80770912027c2f7860d01453abe22185ea9d5b041c1398d209d471dbc3b98ea31d57399444c4ea9943224c2732c3df1cc93a8e41e89411d4625b468089751d4f105c1378ea58d6e0a02751c9411a0225d441e876f0ee60f640b58457085225cc11a8ccd1d271af444c4d578bd225ca680cd01126230f46ab4d019d4620f42f3896d1aae041c2b783df1cf21dbc6ef8e6301060f1c4b3894b06f234044af834d1d49355e6ab85e712d9355e2b7883d1132105c095876f1282355c1348e931a9a148c4af814508ba1aac041844b1b82259c1a6894b1d4b346c4aa4d57907a105c09581450c32117462e86ab1aae0e4c6ef8ea38bca25ca750c4170256374a704c14b120528660588a189bd73a7c20483f706de382468d80d91ce2025c6f58cc29d3f10241fb836f054e3a7a30dc83d082e186c2244e9f81320c9a74ec2a700e20b9230dc1391262186c41e4e9b87b60baa734c4811cd13a6609c85a504ee095a53fc03114fd3a5e21582a30649173613c80bd0bc6101c20583470776058a0e1c23300be1732043cc6709ca021c0e14e95840630420bec17d02f6096a749c26b1261383633a860500c538162318e0c995f122c7024c3b820a32ba538c43f0bba29c2259c4b31b0e316461bc3d1056530ce6198c3b185e149c6184c33986630dc2968c389d23041c09389d901823442747c13702b530160d881ab17192e96602820504122e92602cbad040e301261ec1651879317e62f84011a01390e23d85a70aae07c46a14e419c82132254ec48703962a724edc10702ce276a627c1190d2e313c1cd833a9b67108c721450f8a1e36ca622c591188938ae71582809aa30e446a84e8d9a2a11ea692c3631c911ae61f085328d6f197435c86b70d2e0e4469249839306147435446bf845e0f2435f4d639ac6178a745c26f0bb62aaa656c3c7056e32b2278c37b06fa100420184f085b70c0c164829c855b0b6c156435f8a520ccc1af446b88d6134a744c4b700af015c0d18055077d3a1e29d81ea8c97028c307864a9d0b120c0b74e83834a05ba375c26f04411a2627d84230b1e1b9437586888b9b17344f943a786d60e9a740c10902ca02ac0ad4d1b80e60f7421582a306de03a417280e31922025c68d4e7f81b204fa42bc4110826105c42b49b38842108c4d94e7d88ba1aac2254e7b82d2316a6e6cdcd053939e66268cfa9cef0dfc1bc80f69ceb012c0168064983b1204176866d853a19b431d44ed89da070a605cc0b178a080c60e46bd8b1e09bc0958aad05020e7c35e4e738836088236cc45d19f51b4630c8cfa87c31b4436c8119158a112c22683e1071e0cd2738c0d901dd39be34a86b5196a09b414043a781660e9c0b483f307ee0d041dd815a9cdb041c0b381609cd7004c00781fb08da068a734c2cb0539399e0958aac9ccb08d4666cccd026a2762675c4170891054e13781529307) (ReplayFast.packedGroup 6 0x12bc19980a30a32035632d8610808308640c8818f15a900ee0258031090a0b2470682da801b0184109821d03922b3401d804101aa08441128b450402072456680bf163a012c0068b330a7600fc018848501962cf416482db0ce219d4364860500c604441e680f081ab02fc58e804b00621214150811101aa19d430280cb00c60b2459e40d58062121416d8548801b00c4242828902e6035405f80cb163a2cf403e804b001a0b6a150c03f00620a240b980f318e203bc1c082ff01aa0a8433a80bf163a01f46a742138426010410e81c909b22b54111c223031d13660208197892a065a01dc213008208740e484d9007629dc4708a908077088c01d44d980c213bc5444213808208740e4806104260b2c163854d09b22b322a6c2230076136453b453987a62b1a26cc0c701962a3a109c041063e08740e48061159a14e459784d903ba2d0c10983030a93032c59e4213890a0a7425285270ce6084a29cc06109de2a24243c1af090d13be030821d0392031c56644d98062031c54444c383ba2d0a243c4ab059600c42428c1d05da13fc6e8404189e6018459b80410731084e36284c28083308c5bd804111c22dd46368201043e084c5b38b63090e0b2c26c44878a76121c26cc0c71519121e2428031036e121c14e850109fe153436e84ca890f19c433986c90d8a153427e84ca843b018410e8b30863f088c637421d808a31b41118b5282ff00840c24061838e072c5678061018e2a2a030c1c709e605fc03084d903962b3c10e80cb05922d5a10ec02f090e02fc065821d163e2d5c0d382db06062d1c33781dd0d220d7c5ae421d817e032c58f8b570096373c16d41e9843a329a030c4f3095a13bc0e381cb159e153c0308043005e27ec243853902de18b431986c903d22d7c112831e83d31944088854904222d3c0f4838101e2035474341e98a7615442d68c8503d1152608880ef01aa036c7438b4e80c3071c0e58acf005e121c279853902de18d4301854900c114e6256804313f613bc100831f0a72081c5a780db04ce097c07b842d0b3e0e1c03f8c9501350c7e0218c8b07120c7c18a80f701b210342df82668a9f06d40d88b590b0a2d422a4c04b017e2c7a26cc4d91675151659a81c716a10e661cc8ad08a732d7c0e38b8489df27e40e38a0289b32dfc0e38b54895b38cc5bb43cd8702153a06fc24d01bd0e865a981c5166d0e665bb81c916a50e5e11786c686a30e5c1ca862886871be431385970732195a17dc41d058709ac11042979a1e0efa0a8c51d1555050e0998aac820304ac5568281073e197432f869708ba33842eb40b78846363a00cc5e90031023e00c80b7009e1f3c41e8941020224c41a88975022e226409c808f123208bc3638ac301f609a466b411784de18aa047c019011e259c08089311b8a0a4c07683d10aca10b469e84f31282061c02787cf107a1a5435686150d561a042cf83790792105c3b78773081a3204177895505620c2c1a6895f05f6235c661823300da045c68480fb0aee3162080c04f0f9e20f407ec41715fd023e02787cf107a1b8c02787cf107a023c3568694811f013c3e783c9107a105c31c83830526023c4af80fd022a016c080894b05760da4096c3db05c9040641e8417009e1f3c1e48383052600643b7877313e60b244aa8ab3085e0d9417a86ab1b420c9c22e808d0132025c0a18dd7005204c444c837f13c224c207ec43d107a105c02787cf07920e0c14980190ede1dcc07f8899016603f44a589f312aa10bc1b282f506860d046d08327064a12e41d68099012e141c2ce8cab081903f602787cf01fe2264059839f01f60f2441e83691896186c288816304d203f44ba85e107b6317a07ec2c30d29023e4a08151009e1f3c0478cd10466235a047c04f0f9e20f434a86ab08ba105c1e486390706023c01a8140811f013c3e7810101fa1aac31c8d85107a105c1e483830526252c14b84890ee21db40968631053a19ac2f6808f12050d462f28018825b0d34355845d0d52046402787cf107a0e7407e81011a660cdc03d812c852f013c3e7883d00320fa417782f112aa10bc1b78327011a35bc36c4151907a105c02787cf06a22acc355845d0dce013c3e7883d06a22acc355845d0d52046415b8417079218e41c182971b0a12244f18dc7038601ec2ca812c80f701dc03d86d8825b0ddc41e84170866013c3e787710eda17bc306812d074217d429c81508743105c21984d902a31a7409580a0825b0f2421984ad014203fc1d04019809e1f3c41e87710eda25cc211801912ce0f140a8896d1bbe1aa435586ad0232117426686790c2a33846bc814502820e0c2da83e9025a04bc0468035052613cc184895506520d941b7895f1296371c0e185ef0c1a02820e1c04b020204520a8c94112e600644b38151084e25540e185e712ea013c3e7883d08461bac44c83a712be0bc42c98ea8838711440a8c973128205440b483cc82a3250402787cf0032259c1eb8c5b1946252c4aa81c311ad006600c897302a205a44a083cd9132176c41e8423009e1bac3e7415180320f34651895512e620f44818019084637e4048830702a10f9e67c85b4860f187c31186830de616d425e83e71b11054641e80ab8122050200cc97312da006402787cf107a0f246ef86ab0cf211742158955120601760a583eb1b49006602787cf107a)) (q (ReplayFast.packedGroup 6 0xf343c1428786860a1c223875d09b21d7c1a6841305e2053422187770ade179463185a50a22132c3a38d3707c210c422583810d521aac08c86810cf2062c699830b061a0ae403b803501421834337829f0902122429784bd06a1111e07c875706860a1c3ae875f069a104c0dd87090e3e33f4355845d0bb6111c1f585b28bb71454047444788260bc43468c4f06761aa41c884468a071b9c4f144d981f21d5a1a1c0f906861d5a1f7c4c10c490d0e1a18287802e009c011801f050e28b21bdc28d002e009c1e8842b09b22b1a143c017004e008c00f85fb08860a1c3af837b1c32112a1bdc355011d0d0e50c829106f627843af81650bb615bc63185110eea110c143850306861cb41f083ef0e35140e28186af0daa1d1437a808e8bb70a441bd89e11d5d173e67085b48a071a5428145bf8ace0cea2d9c417028916563108cfa8a9b0594083854c8ad305942a8c1071971153e6b786688a9b09e46cb44ef82ca365a10ec591086a0bc410e447585e20d2c210814b012234b2208c1690db50d0e1aa872c85e72e946054287850e1cac211841d05e50a1e20a859481f303e43ad413f99461d7208ec169194503e608e80f90bd21dd208ec0f9023a16743af8239002e009c011801f027e17ec21185e70b2216b421d8133047210d41bd84750eee109c1a182f10eb903e607c876a823b0a1c08e804f0e29047607c82870ebe10d408e871307ae13bc380871102620ddc20e8169194617a4387871705e2164410e411d81f21d7c3b585450bd2005c0138023003e1ddc3ba85fb084608846e4875c81f303e400b80270046007c08e8a2c828709b428c411d8ebe03e42a88143051a10443bb811d01f6195c62e86a9010615342b4844b1b8a153a2a6c4170a991046135875f01f215440a189831ac20d5420883508287164420a81430b3a09ac09989cd0eed167600b80270046007c5164143823a03ec00b80270046007c516826b0285140e281844a8aa30a1c38440f9850e03e42a287088a070d5438a40f9850e03e438483df0882041c52c85910a06186434b85508a07140c20a8ac081f303e43ba4595882e10442a645698ebe37043c7844b069226b207cc2870e120f7c220810714b2159c1468dc50eee1d8c2cb826d01f2020a2a2c10702390d4614687991b8a1e8a143c545050e1d7a1a1c26d06860d442fb454f86aa1e6228cc5970a2a1752143c5030a320a1c28b859d1cde0bca28bc28d0f3637143d242f3851a153a143c2870eee165c21a86690c3210741bb81310d3a0bcc22e865f0c3a18e434b8659078a09b42ea81750bae09fc28b856904a708bc12945198b2a167400b80270046007c2fd84230a31167608884ef0ec5165600b8111004e0e0407845518ace1ddc13685d68a9f1e7c6e287968a9b0a3400b80270046007c3938dc50e5d15162a285e70a06107428c45458a8a1d8a2a4c233050915162f383d1051a044400b802701de158c563840f0a33005c0138023003e1dac57f85fa8a07005c0138023003e17ea277c28d002e009c4ea84d98ac603ba26bc59f099513561e286528997110409c8d3a895b12b459b44c795ba2bc40e38b06898710b4563417389aa05ca23fc4e115910cde6a4869485a30adc14a82f105a219dc19b44619bbe0e44686417182e212bc63c41959b4e0652227c42f19810f360b48a18872729bc29943858bd22412198c2eb05ce0a9c64842a1856e18fa129c38507061224230423b88120c92111c4490726195a110c34f09f6163c7298515189e1ba210ecd9113dd086608380b102b5084e19c86e8836706cc47c41ed997617520d9cc5b003210a44828c6511f6113c63284290a1a0fcc27d8b81069e1a6447e419d825615620c8c25304b5063e5ef8b8b040e2f6a09dcb4d03662cba087c61319a103d60188e6881ab007c013810f14b1019e6028aa480c300e407a4043808e0aba020c41d044100363078640800b018406a8b37000a099c0028061043a072406a8acd001a2cec0208545166e010c4fb89f509ae02fc12f8b1d018e032c11c859f15122cf402582191686067403385cb0137010c6504067963a08e4025807d027606f432385f10c020664597818f00ce0444077400580c208740e480d5159a003459d80410a8a2cdc0658b3d018e02fc5448b1d000a2cfc23f82cd0a5a064459782230d821a8c6f384c2800b032c59e80c7151202fc58e8043000a08e413289f713ea124c6df81ed013616f403f41ed8086124c6df80c7151202fc58e804b047201f44fb89f505fe0c5404b81ed0c22028c0508331066605345a184b11cfe10342cc8c5683db135c2d681ed16860844599823b03c22ce20f6c65b0bf214a4199851908b2140a002c07d0096135c1128b45042608645a1819d000a17f432281bc833b06ac0ce4005800a01940c78b2f0422173c59940058402001410881ed1665088e29682cd036e132a10cc07d0666192c0de421380fa135c2f986490379063e16282cd167e124c65840d5801a087406a818f0392088c569418f9892035600680d48083003410e81c900c2010459b80d598d22dc2020c04101aa31a456940d58432063a020c041159a11fc06380bf01962a2458e8b3d00fa012c296821316860ccc62180d50145084e5448b1d059a06440cec1dd165d064625581af098e36340ce40418082161459f41738a52) (q (ReplayFast.packedGroup 6 0x48c179438987ea102c6d487ab01ae335a19bc3f507a2179c092840b022236a406b8cd7100a35c444b42e9824a0abc0f583371c76179c2af85990b4a098c09281eb055e09a419b83f108160bb466b810b071203bc2bf857d008a00e4174845f1832305c5d68ab1036a0b2c466445f845a116611787b487e3009c00b80ee866f09a41be83370a8a1cd21bec2870e650cde2af85e704d2102c04f82ed8b42101c4028897150e108c09882ad0d56023c225844506920d544478d4b11250ad6083816702b90abe0f582690b4a222c15782b507a203ca15ac5a5024a09a40f5888b055e1f042c682b509aa24b215ac5a5024a20bc15787c108460ad42a085e7066e24ba15ac3f5055e36a406b8c44855f102c04f41eb8b4a07ac1168ddc83d71694135882f03d60492156c423033107ae0958423050a07a632f819988ba0512092c12503d206642f3816c833316942cc82630bbe06646ed8b6e83d316642d281e91bb606620f4c59911b216942cc8263045a066c2d2859904c6048c0d9c5df16dd066e2ef8c1483331664092889a82df3844286412584f204942cc840b0332179c4b7816f19ad06662d28599126505be07d81070fa208bc66241258b3220fa090c1b5171900be2f3816b005e15041c28121120e20742e088f5143221ea090c02f024215041c28de51bee09a4136828710fd04866e483850846107c40f40f582620872017c8c5070a16b4017816b1b9227540c680eb01d206cc0478c7f04ce13045ba402f870a16b447f816b1b9206cc47d850d011e130427d8357052a2e0c5c0802f16fd01862cb826d006709fc3478d510cc900be24982ac8003000450489ed0002282402283af07460c2c0c984950b1500060178001146628dc10d8266805f00bc2d6838501ea275c1f883a30196032422b402f8066018446280f513ae04844e2802f03d2122c0008a33055e05bc316863518fa180c0928a290b0a29040ed89eb0096032c0cc8064824b0bb40f5412180c200cc46280f5018e275a07ac1cb1486172451b406181ea018451b40f5800216145194061800228cc52081b5138a0de41bf821b024a0182019c1e9000228cc2c28a4108b200cc521819b147e14b451b80f5036a04844e240f5891603d20cdc0331486032c4eb81cb000228cc2c28a410bd60ad446240f58c6e0df2019c00114661614520845903d2122c01985eb0a1a0ad417f819b147a03d451f82c71c820a7207ac45903d2122c07a86730d8a1324165845e81eb03d422fc0cf1389066e15a850d006611640f4848b08060ebc24c83190a1228fc26f8a470bc614ac26286c30c5e05bc1038a37033628c222cc4ab094a28a40ee8a4686fb00045198a9d13ae086c0cf42b588060ebc0d48a45145107a65248001146607a451b42af8402067a0f5c585148100060008a3680670de401b8033147a0ad44eb4199859a28fa000c0011452101420183af076207ac0cc8211017e29140ec8a3b04b6058c0fec8a71bd106660cc80011452275c0198121138a06c40fe8a411d0a18d43018a41138a0abc0ed89ea855f0de41bf8e750b3a0b2c0888a3d008e03c20fec121138a06c44eb81eb03320004514837903b627ac0fe859d022236e46f741fd8bfe18bc65782251491048609089f883d706641bc837f033e275c01980f701e600e40238111138a28f40d8848d02de18d4301859d13d600040ed8a28833f00fc73b419b86fa0dfc121821103f904861bc837f00720482005c40106f20fc469f82ae800300042458483149215f45204001800218ec31781991d0600ac01789c50be627e2000c199034a0de400586510c5a0004685819f148211647418037005e28f46e189c4800306941bc8001009a3a0c74289c5091a29046e18a3c833308041018e511461002e0d2819b146e069422f85f5146207ac00581988beb0df41bf821103f517ce1bc837f0243048407845e1860617822f7c05106662374320860f014517b61048e94865f0a0c19785d482e701440b945e185b60b24337869106bd05ce03b81728bb717ac2be85d08a43036c078444d8a4211322e6c26f0d6d16760168de2890b0f141c142db890a0b6a297c05b14fd13be20b89b289b3274c07c44d788561b8225dc42f0975132e20f8d68897b10f46f9441b8836273a240c3c71c59111e09984151ba5104e07484e88617011410f8c6c81bf037c273415384d217944b485e712ca24f4047856f02a624b46a6830b11fd054e41c804f882e04c4027889504d6374a027c417009e054c4b5404f8bca013c4b443438a461732027c0b10ec21d8c1a187cb020e0a1c0b2815b0dde09e441c813512d632dc027434391fe0f246ef86ab0cf238a4047433b8b5a0992185c5110a46256c15cc35507c21bd2027c93d009e055444a858f082a0ae432e865f0cca1a5c33c8ac50b6a377c73183910a520cea15cc10707be2afc0b28126853f0f0432a4287820e13ba09fc42d09ad03e607c859d0eb604fc3af8017004e008c00f8be905721ddc2f487750e3e108c13785150b1e175437c86791ca6088427989d10eb904fe143876a81f30a1c07c875f053e04fc1a1830b0bd228643be877f06a3107c110430b868603e4143830a86870a1c1a1413f827e0d0e0b4876a827f04fc185ca190ef504fe1eb813e823b0f5c08e429f853e0ae614385e70ed50a7e14380f90f42) (ReplayFast.packedGroup 6 0x1aac266848509120a4c22e86690ea21d5433c86a90232150c67085b3028216d46d983e9025e023401a84f309f613d44948095065218241b2836f18c224ac493814f8a26278a03dc08f00f617944b7407b883a24bc33486230de6391448040118ade1794631851100221a5435486ab0d5a046422e84cd0c2a023c0a7819d12ae05341a1807b12c1070e2c583551ac9067634a86ad0bca15bc0a787750cf609dc2d2813902fa0d0c3198961129a0d541f788d8829f185c20e86950d56133424284890cf21174354811918c6144467085b3028236cc2da83e9025e00d427d80950c1219bc14e89e3068623f2008c08f0022053a059c0b30dd9053e2b785a504ee318c288813902fa10741a180f912a618cc4ae894906a60adc0ce814507d20cd40a7868a833b0d4c30e814f8cf60fbc46a40118ade179413b838119b20ec408582ff0862318c09c8a71002203c208ac35307dd01962f285e700ca045404787cd078233ac35586af08ba1b543e887c7029e062e67d87c0829f38fc3e4856f1382144437a87b8822b179c08a808f112e1a54355845d0cf2226c6708db310f504566b685e701fe04ac20e81450c3a185466880a184662352032c5e5014201942f3889680cb062c0508295025610740328145078a187430a8ce30466179c477406581fe0f1409584390ade10741bb8e73033a051413485470c32187430f85e71a9a317430a86390daa14440a78ce3022a12144f981c3046600c403286050d4a0bec47684fb0a610bee26484a709521a6a0c5c0a103160a6431186f31136222c4f7808e853319a4445418b83160a562f387cc831704ac20e83c505f6051430e861519c608cc2f388de814315bc31d838105fe0f042fa86ad0c2a1aac266845d0d52046431f834d0c7a028472c807b883a121414a834d0782062c69981c3073a01ea050c38105fe0f042fa86ab08ba1ecc22687b080f710742428cd10532045411980650bfa182c03d80a08c7f18fc1ac808e8c7f0e0417f83c10bea1aac22e89c10a4618f4460844d118518ee1c082ff078217d4355845d0c760d34334838105fe0f042fa86ab08ba18f445188a5089b13ec670844c8c7b0e0417f83c11c3217d231dc38105fe0f042fa86ab08ba19a41c082ff078217d4355845d0c7635e4450463b87020bfc1e085f50d5613341a28637883a1f044938295090918d66fe82848c670dbc09c8cd701160eac1dd8e9d1a1d013e496804f12c918c674f8c868c5f3324142429f81220a7a02ec67908ba0172316c1310295058665e8db2814b367c0528160814f013c05345ff87ea101c19342238c32117462e86ab044511de23b802882a73134222413d80e6134a027c04f1279029e41c81531259022e04b82f9027a029c04541538bfe054c0dd88948c5313447214153927a18a431681531d4118b64b5815512d118a62f286259cc23a8230dc56f0bc5183e04b8ce68c070eec69045ff90721f2c34a86b5196a24f4142823311a517e661a8bbf03962c422d7c5150b1e107c27d82f1189e19fc37485ae87df0f2c02f83ee8beb215c224445988b2232a263c73d045a1d3a252c4a517de131c0e28bb282ff05fc6da42598b3e09622f9c2cb06f9177e1478291067e03e221acdfb0f8d043e09580ff021e1b6220cc4350831170600a802501ed168e0028b6a8b4302f407c459d802236da040c081030915d61028a0c835b147c2ba89c0827706b409d8b48835b06b45b481a5167d06b60d481ad166916662608ce8832b16640ca8c6b194906560ca859996ce2d8c101820516f627b459b458d8de218840a04195808a0652223c44711b1157e2cf825d1a4514fe0f8853e8aa710ac1e88ac68a8b0f5c22b4447888e21ba287c41513de0d646a2444791aa2324465826b088d131620483f701320d940598327007a034a255c2f519e11186140865d0cca1a5c5628460894b131c0e481cb1729128603f8184826704cc1358e1e8917108c64f4483807a002a22fc1c514290fc62318a6c86fb06bc1be43e78aa614fa1c4c42f06550df601689a8866f124c62c8c37077d07ce0f9853e861b001456b8b5b038a2d02176c42b1a0d0abe2178326855b2ffc58b81c517910a7e20b8e7d028107e61f483eb07ce0c320f5c36b1a2506ce6d480f2833707e4179412386b2143c4f7409f8bce0abc2cc81b3033607ac098809f0b46163449f829f127a023c2118407055a1aac225844506920d6449b8123127104860908aa485d3004468f42af813e24420f5c09f0b4a24920d9c09f1061066e04f85991285057630c8ac082473a5c68b838a813f1664091891b0336057420585df013d066e2d28123024a177c091819b110216944878447122d066e2d281230b32098c2ee8c250b1a299c4128423011e14a453485b482bb179c2d28123121e245c4128d710f7d04966478dd51105048e2cc85a504c604940ae8123046e16942d081f90b32169413181250bbe066c0d98c088247177c2d085a503f2048c6048c15036708141018c2713da2ee2090c12117c5057609285990b4a098c0d94125824a0abc2c6815d0bce0ba42118ac10c461bcc20d81ea85d320ec31e883883d7013c4b2415d8b32169413181250b4207e413482af03d6102c1fa83d105d22b1c2f3833707120bb4083815d024631ec17942ed84d20f441be83f5158e0a3417684a11af6))))) (q (q (q (ReplayFast.packedGroup 6 0x17a40208065025e00440a8814301061aac22e81470cd224d20a3c1f1028d050e1c08107050e0594058826902b604d40a1822b0d9905460a8841d125e25c40a3851d02b905461c08107050e0594058826902b604a409a8143045609fc32f845d0d61050e0b2819d002e03da097c04100ca00440a1812f02a107c61e0841d048104be20e83c101061aac22e812f078210744538e2a825f061c1ef8107025e0a1c058828f052203e452c826906820d1c2b383490a220b820a8c143078210740a889f11c5505460a180830d56117420e889d025e2b043c14143883a050c23c897102a224ba0a1c897020e0a1c0b280b104d2056c0948e0082130424035812680cb01040dd81430022019417d8147912e020c35a8cb5008622020a1c02f008206ec2ae801100ca050c20e81470782020c35786d503e209061378e2a83e3066412e859f0e6a1ccc43d886f03e2144425d889106b2294a0f8c0b51c9616ac448888f06b2130412041998b3e15b40f883e6828f225c0958d4112023a2c0a385110122392c4a941438286020c35a86af196a1b540cc823d84de0a020ccc89310f60d5428a8a530a660a2c4484143912e050c745406592e2020c355845d1af22272020c02f0bd20104008819904a600bc2d6806504790666020802f00220664129c41d0f9a0f043e087d304da38aa0ccc0b1002216b420e8199047a020c35586af08ba133436a866919c205140a0848507d2023414986fb125608fc49483590c6e0c241ed83690b560aec67a82e2847f10bc629423d8022066449787690eca04c4334859304da165c2ac86190c3a117432c86970c72197c11f8253047906664b8854f1269010601780110bd201040cc8295083a1eac1378ea50f990a5620e86eb112e020c13bc6b5196a0a14119886e833310740e183bb04ee1f3404186ab08ba0662145c4f31c5d06660a28141033202cc21a427783860ef407d80b104e604e41e286cb010a339411988c70b3e05f412e855d0a7e107446a873f01061aac22e8145028233841f480910df6233c468842f097612f2020c041038603ec3e98971052a1b1a0cac45d158224d20c5c32906560a946934175817a3ab20a1c51512b90106020889c805f0044017817504ee062c0a182ff12ed050e6e483a7032a023c49981310b2e25844ab839d028506761ef85c11d21065608383a702d637244da89b911e226fc1a780b102b60fdc1dc89b109820a820c5c195002200bc0ba82770706062c35e888a832b0044017817504ee062c49a808f1b92004444e8a6b12b1062e0c5841d0706023c0a683df0531062e0b583a71b92136420e8377031604c40478959043a258a0c5c7811cca098c49181950a9615fc5bd4175833a062c1eb802f06c605d43ff87df026209b414581510f650a2e2cb83a702d21fe46518143073a1fda0bac02f031606741b183b1026219a413685970b26156430c861d08ba0a2c32c86970c72197c11f823d02ea094e26e853b078a10742eb827f0ad6094a1d8c02f03160674499836386c60e0c3e0439d88321be21b1c3630cd209b46ff4363811e107437583d70533222c1d381691256328c1108928833b00444bb802f0316023c00887d307ae004420e8377053222741d381691946256449a80f581ea258a0c5c02f06c6062c4b780830d56117433489328317023c0ce87cd01061aac22e818a833b0674497838384da02ea1b1c011005e023c4bb87d3033a25c21a6c53d13e50cd62478cb0805f00bc008827712ee0f3417fc89b05f709bc08040439cbe21ba017c277005e1af404782fb02d637241e6841d07022244110889306d615141f98699111e010c5be42fb8d7a023c2c783cd0f5621bc11982b790f6073e3178db2805f09dc00882b7011e0bec095816b1b92256427d802f0a1a02440a5863515ae187c063864f11b62a4c0d881ce85f70f3444e42b7879a004444e80110fa60a660958011083a0f140a2861d0c2a338c14ac23311b509de00885ea808301046b687d28083350402087fc838704e41398cd683330fac1f487d3133e1f320bcc3631a0d04f66318277077a3482082c01b020a3552008c5e7002104ee29180f9150d0046008808e825f05941ef8235199a34d4234847102f205dc09e813b15821d0204ac97d12a501ee06783288023004420e809507821124355845d1af204bc2f2854d00f504be1e0841d08921ad465a86af0daa04bc355845d0a9a053e560888a825f0a14115854d07be15bc4e081ad0a22148c28d80f90e66224c54081c2812b004404a85e512de04bc497826b017504be09789170a96122c32f8e5f11a904be1ef82350ade270429180f90a3614440d6812b083a1d9c4ae8a8113d2162c54384bf09a225241a9853503321b4a04ac54d112d01ee44b88811b3a226a032c6951ada1aac22e82988023179c032801100f6023c14a856f0bca0d0c3e883c1083a11243558679099a117435481190c2e2b041c18141028a33842a185470e161c343ed8293011a00d41f4812f1b6616d427984fb09ea1f6404a83290c120dbc630814f0fad0a562b7834318c614442f287d10c2e0f0420e84490d5613341c184890cf21174354811919c205040a28db30b6a00d41f4812f09f60254304866f053a278c3de407b80ca1f34008c01100f61a54355845d0cd2023c0ce85e51265067630b841d0d2a) (ReplayFast.packedGroup 6 0x44145400d801a0682044c273017a180c1a0408587ae0db4151838b0aaa15f472d805c80c30e5c48d405d86f2135c215804f8b4e3a32019c04f00660f5c2f4811d079a01740b48de1074e0534047806101090176008804f006604741d385e900b90216499896112ae25341368dad0a3101862118383053101764a88421011e25a4110895a8067013c008828b00ba02140198dc5051a011c0308089082e199c050810702ca038c37787530116104c01482691d0209fc66781ee8143022433380850f8102260308dc50ab602143e6816501c631ec0fb891704be35ea030c08501d61f3433387c080670a2c04280a101ca041c0b286ef01ea105c01989330eea022c0304033882e041c0b286ef01d2163c04487570ea613a40458269006503d64b78165084604bc0a1827f0cbe086422e81ee81cb1f4414587cd010a02243e040a18516021407587cd0f821f44044c58f082e09b40818cfa810b03d405080891b8a011c22083790272167c216840d027e041c0b28e8101c631ec37781750052320418a817b061a0212050c0f51b8a011c2ad83d1085a04fc2cf8139016209cc0e18c4102fa04342af8da8811708ac26386ce80bb013c02e808b0d2a1ad465a8e6f0a922322045c12f0142039202ec011009e022c088828b07a2066402e842d0ab60a4202ec19905161a54355867902220f4405882730386310407d8397123639342a08da90856245402e88f283330a2c07a8089827e097404441958a92236207ac5d30bd5022e008804f01160a2c0888917045e03d2072ce2301c903d61e880b104e6310407a842d0ab636a207ac96f0b1e24040e7808e81170044045804e8113158c09c83790882167c044842d1b8a3204623408b85161d9c3b581c3021a24040458953011202444b7858f0b1a3692045c08b19850396347827f073e0e4466f40ab82ca0862027c04f015617a41d381690bce25641e680e504c627f44bb8421126a03d404740e5809e02ac2f385e901ca0f340b484251bc20e9c07c83d70ac62a9c23480ed09d209a44bb80bb1269039605580110bce25aa055c04f002202ac18485ad0a2e25c44b583d101ca038c0b2841704320a1c0948269028a117432f86ab04fe112411583c70aa2094a0bac10702ca1bbc22081390b3e05d4740840d08ee0bf2072c0e5032a1f4a072c55b085a0f4414880898b3e04e412e89af088210b409c83790b3e10346e280470ab60f4412e81991a7a039415884e1092e323423d85d9099e00a42c58089041e0962184c04f015625c4277895902a60c2217fc35905fe112a184c7d312ee023c34a82ff85fe1aaa055c5e50156013c2a683090f9a023c27787c706b2112c355845d0cf20b443e843098612023c19586950d5611741e482e1126618b4482432b89de1a54355845d158224a2184c953011e25bc27782ff0cbe152446a42ff88ba19e416840ab809e02aa168c4fb0b9d02ae27780ab05a10b861ac844c815715bc6318511187a0d0c05582e105fe1ffc48287f906b213fc35c42ff811e13ec1ac8daf08950b863dd87f70fe60ae43fa40ab8d2a1aac35a845d196a0b8405586950d6a32d42a488c485c30a1411988ce85a330f42b78c630a220d0c09ec9530f9a028409e89bd136e23bc482834f0a9213fc1c9413d827a243402e8e26827b13ec142865f0cc6017436a89ff1215013e08e8011009e054c2a6813d07be16b428b89c902ca038c143821904d204a44b88417028a117432f86ab04fe112411583c704a71e444ec41538a9a17aa027c011009e0b442f2813d1392094c3fe87e110021fc420b815315810b4621784410bca04e42cf813d06f2156c6e283d1190234f4148cda901ae070a13cc42b09ae0dec1e88379054602cc71d847b1bd63452059c36f1cb9013e059804f0fa602cc027825392e2065620b8695032a1aaa027c011009e094c058842b07a209e46208e3f01f215bc3e68417052204a420585e30a3e0b441508da885a3135c1e885630716051422e865f050a134c72b429187a202c42158279188238fc07c844119ae057c0868291013e36a46b182a18e0e2a7a148c42b06f2135c14782651c7e03e42b18553054210ac1bc840d01360be46338cc302ee2e5c382404f8022013c14884170d2a1aac22e81ef01620a4434a86ab08ba0f2420b842b09ae0de413c8c410ade110466b815f051e03ec08682d108560de426b828f07a2099471f80f90bba103417c8c6705c236a46c580c90d962e5c47942e199862b043a942958716134a148c29108560f440588279188238fc07c856f0816178c14a851f09ae0f442b785630716134c2c5822b041e0a142b9865f027611743ce8cfb0ef10a4621584d706f209940588279188238fc07c856f0882335c0af828f021a0a44168c5e30543101c06880c906550a4621583d106f217742068c6705220a566d48e3b153d0a4617c85631986154c0bb8749062a2e5a059c01101650a3e270850884a7029c3fd40b3816617aa09ec0a7137502ce0e183bb016603e4085810d04e6022c05881390b4a04f40be802904a60a2e053896484a70aac54f8552848310741a641478526051a0f8c3c306960b420cec6971a19057607c80ac82a305ac08386ef074e03e465f414785de0c920a1c8d5045a245a097c26d125d01960e58ad080830eac0e1402f8972315a008c08f005e)) (q (ReplayFast.packedGroup 6 0x53e5e18b15038a2ff20a6c4e10a15050e2158379087a0d9417a8da105da321c147413f802204ce2f48942814b02e42f480a50022250c089811702560044211858f011e372449c84fb0b6a046637886210289025604a8126814b0464052411f92fe25e2052c0a50172047c099813d80222442099c1330022250c089858f09aa04ee008893c826704bc0898425024b10440478e7b002204944c383a713120d3c2d74125874e004449d80110d1224e2052c0a5023317a405c40e9867a0efa05ec01111ed029605280b9802224fa052c1250022045c1ec811f020e059c089812f014a02e41348e6d056a02f41fb8457011e0d24488801101d224f449d8213083503a6008897b12f2152c19c86e919e502e600889110022249408c893c814b04cc0b38107017203a41348e6d0b420292099c0110eb104be00889428173023c0b3818d0692041c074837907b210ec00889250da21d6c3ac86970672343449d8567017a02e41df815b058232aa092c11718ee047e008888c823335cc20d8391033a1ba208bc0110f85044e0088944821b163c6d9410382e2190a018c0310bc1040611582f281eb15b41f340d5883a121205dc03105b502de23184b28153107c5324095876e30ea034c22507150176280805c80c3145403486e480bb108c0488307029500ce6bf8a5a803b169c0c8847a80230074008803300c2017404780950bce17a417d8976812b179c09584251b920ee404586bd12b2253c4b184fb08ea241a02ec08f00ba17a444d405d8bce22740b5805d0319022e0b58d7c810b37ac0424061803a01842f485e70116381c4bb826f1ccd022e0958423028a117435e865f0fa6152446d4061803a17a4047803301160074030889b0f5622042c7822f056d01761b5837306e20172045c033003a00442f3856313aa0a4c44e889b0f56108c2c7808b1122010c43d408b8ac60e2c447886f0466017c08940618bce227202ec88f11261a244484011803a17a400e801100ba179c4b486bd12d50176019801111290076019801d00220184145805d01163a9c04a40a1815216aa04ac5e5123a35e422e865f1cbe236a045c5e501162274333888a8117022c047887b012a22441ac829e812b1ccc2cf84171b8a011c2ad89c9111e1204355845d028a338404a83e90df6224a045c5e51139018602e85e500c2022c0758ea711b61f4c1198d9a811703ac086406180ba1794312889480bb179444b8d41020225c2021c5010122383c05b83e9061d00762f5808f0ade00cc04580a100ba018400e84170086246c46c822d1cbe04cc65a89330d6a2704225852306aa2582021c117008602ec06a8e5f1c2e197a06ac73d1a36233a05dc9150e9e346a021c41701aa111c05d822d1cbe04cc021892681ab15bc20b89c10a463864225848106aa251a05dc90f025e244a00ec5eb011e007444d409f84a2366412b409586f210ac1b282f50aa633046d0828d190d010e35d8480803b025420b801d088e397c3328ac5089612041ac8355008638fc1a288b6808722e4448873b1a35007604a856f087e0f441bc81ad13821444291809f0456161408b88911b46047c00e841700860a1432f866508ba19e45628ce10b6a14b4225409f835a15bc4e0852301f2144413a8095013e2a7c1338e1c813f0f4408b858b097e010c23482950e71010e02186630cca1b54562853509020d5445c8d1b117902562b780951382220c09280ba812b1cc420b85110a46222408b8355110e112c68d86a90d56221408c845d0a05018601980a1112e25bc0958423122e23540f48e5e80bb17ac01980a10116025407a805d00c21f4407f862b072e09ac4904061814200cc045809501ea017420b8061013e1f741118ac0813f03fc3158397123d0186019808b0142025407a805d01aa1554030809f087e04ec09e82790f8d035604580a10066025407a805d027e018607f862b072e375202ec05d0fa203fc030405d811e040c02e856f087e0f4406a82a113810176081805c822f105c17f405d882e15bc21f83d101aa06b44e085230e0e1f241aa844b0d56117433c81ef05a201743e340f5812a226c07a87ab1ae2222a07ac08f07a215bc21f80d5138203d43998a9e81eb15bc4e08523035a0f4421f80d5082e03d438187af06aa112c355845d0cf207bc168805d0f5903d60d6827507a215bc21f80d5082e027c1e486950d56117417081ef02fa224402ec43f07a210ac71c805c812b225c04a87cd122e116c497409592de225c095856f087e0f443e680d50ece023c07f89c1153e148c288891712ba1a9c1178cc70c320e3c1e5811912920e2c04a40a1811603ac050803301ea04340a187d1022e25da0a1c15502061f4a086c7ab04ee1a5207ac0330142022c07a810d0ac6050c6ed862b0fa1050e081808f027f04ec1c587c7027b143c3e0413b8f821f14097ce790901043608687d1021a1a5435a8cb50329043604781030ade158c4e085230a221c1c3e480e506aa0f8426b853309f61f1a081ce190d2903d607a87ab0d2a1aac22e8417029d03d644d856f04ea06b41e8818701aa158c4f485a5011e1eac20b83c90d2a1aac35a845d196a07bc170854902fa017443b40a18116028407585eb01ea25bc21187cd058624ba07ac56f0ac61d9c4e080e50a22148c26b813c81cb27a4071c13b1381028601988968117) (ReplayFast.packedGroup 6 0x179c052406980d20adc0348132813b004440e406980d2179c168894480d308d407584d91b920cec04e8e65024a0bb4034409d82d6372402180730b5a016c04e819d10620ad40548545081e394c37486f10d2e19f4686880f106620e441a839106ae1662054c0cf008502762e985ad002223dc16d8146810b004441740698f0e0044392405d8a2207aa021c09d106217a42f3811f02d211442298455015a01a404e826511ee02144a1809d02aa056c02e88b1116a22ac2c780d50122010c0fc829306ae0d3c45483671159017604e81550256006406a899b012201740a589a501520f1412086b3069e26441498367134503560ad81191ca5021609f8443014a23dc26c822b084605444588737116a04342c786e90de21a5c310867d0d0e03544578563010a0aa407688a9028202340a188ad022a21ca06ac8b1087603540a28141052604a4046816f064e0ca44568401021e14542df415191ee2514047812b0846049e08c810c823f02742f385e9043a0f341eb8ca311ee250c44682db128902e605c893881c322c445a88b3023e227a056c0690456027422185e70bd202940568169030604743f581670fd902b604e8195013a08743e1809d0bd2250c034822b07520f5c22185e7014a08942c584bf01d6328c0738151024e0eec07d80e1013a23dc2f48147015a00620a3c15b116a22ac0a3858f008502b622180a5042223dc0aa815b09b204ac14886270da614dc29883490a2215141f983f507ee0cfc05680d3011a02040a4825b0c4609a43798157021a0ccc4d140ad815a077c0be429188ba19e40a5810d133508762f48264832b05ac3e1418387b234d209dc2910531043e23f8d19051d021621d808480d304ec0ca80690bd202744a1406982760064087809d0bce37243e1811d06e2108c21382ff00d202f409582fb126d02f608e888c80d30dc42138069195223dc08686e90de21a5c0c1821d017a24f217fc423116a04ac05e89a500d2264417dc1450796384a05ec0ff087202f4668861319c1087645688af0a2a33441cf8d2882770274418410f827602742f38939021e20c409583d7043a1fbc11a80eb134a039c0a8824113210876095858f1c1e23da087c939106204ac47b80911c1e0174087858f1349059e0b383a70fde1f941a887e68277027417d888c823f22ac0d685950de102e66a383a7084613ec2da86e90172047c4c040b9874e108c09880b9134626941bb821c817310dc05c813a85fb004441942df8022209211ec83300d220e204ec2b70022179c11e809d108107b627e828105fa2ab204ec11d011e0ad42c7801105be07b414088050a2219746928c5d0d2e02746ca8d0c856b004415a42fd87ca261216fc58f002207b428a8836847b179c11e82b6806719e401982de847b023c17d82d1002220d411e81ac85f70f3419d42c385860bb61d3801106a220da11ec0110de632d411e880485bf00440d68a5b105a152c433417980223892019c4fb0cf200cc176416f88760bd40bc816f09be0b7c27042ed8d0219e437b41ad89f606b2174cc7710190ade2f482b685c317a43d442df875a1a82161c011106902f6211812b028a187431186390de61b5c05e416782ce0b0a16dc12b0b1e383c49c42d180222102163c0110f4d0b0e1ec821b1a690ade008883e856b09bc40242a194f22a0c0e38a7a853f072c58242918522071c0e28b188533300457c81cb173d0a465e981c915d1084e1098290852f2ca40e28b2285170a2c53e4291985e2adc1658c2885172aa40e28a9a816f2fe40e28bbe80eb042c688403d80222672005c2df007a134c0058075016d0006000845f13b90a165df8b11038a2fe213fcbb917e60714585427987422b4213bcbf71b7a2c3a135c0c316ed095e0688b7684a703245bb423b87ee08ea128c8e70022205a111c9a7002221a20d2caa91576072453e4067834a019c5ee41a5834a069c6028bac834b2a6c0d28ab0844303242564213842630ac1668ab484270b1c1648ab883e3084c61a41a983e230c2090c1a9024108665968acb03962c8a109cbbf038e2fe20d4c213035206bc54d4213977e2ae40d38be283ef30c45de81cb161d07c65fb81c7177907be220829680af12dc2c48056806f123401b81a7009a0b243368dd88127012c051402d805a01dc73a8607012507a624d846e80af15ec02b41cf9062280441741ad883e394a0cec19d1042216c280886a833b06741c284ff10b9067627e8d5a8333119c239850882b700442108423133105460b5807306e61ca2092c16b01d603847328139024a1e1a0a3cded115504961ec8569074e041c69a8e8102b6016c0a8809d0f161e140f88788823f25e408f834f189d02f61bb80d5028e0fb205cc3770262108c4f786e90de21a74310868702920c0406a40a5827a02e40cc80a5024a02f20b0c00516ed049608880f3085a0de41748dc50ab60f4463d80471b5639c45288161033a16ec24c8124833b311c2e884ed172d05860648d7a829b2c0c5d681c517d901965bb8065166d0496640814c82272c0c5d681cb183502e605280bd01720444079842502260584092812e82c3044c008888d025604fc353858f02c2023a0ccc011127e065613385ad027d064600888ca830f31ec6c5853882eb0d9417a8e1b198105c606d8db482ab055427e84ff133105564d58501132d))) (q (q (ReplayFast.packedGroup 6 0xd6c1aa884c83ff017404541f99a6204f20f7ce8f005104c60988b93174208145ca41ed835628ba0bac4eb0315005e00b817483d7005c0f7404f802e013a00ec0170039079600b86308387005c30741c1802e3232070c01701c106ee00b8e42835b005c643419f802e32da0cec0171985065600b8ccc831b005c61f418b802e11ea014c0170051060e2348e0a812b005c0638099012905f619680cb064901ee063807a82df03bc0798047098505ae00c85c90bd505a62e4810e82cf0eec1d58d0282bb075c092415b88b208b411887c282b322ac008880882af0b142694155931e26344ce8353134d054e00b83bf03de05646284151828a203a0a5c191101d052613a80b8828b0064008814511c9051e418822d101d051600880a71ad621ca09fc275027d050e0a08a1114c2081c5264141828215d451241418406082452a413f803217aa09ec3df0b1504d609a8b09040e2bf209ac20304122c02099c033104904c60988bf104062faa098c209040e2f9a097cba102532f540e48aea824f286c50e840c815f2e9c5e68205176100e601c8d38804f06bc54a40238eb2004438e401f858202bc02c4017802e009c011801f0eb600442fd4125972e0272091c22309fe0472030c061023f04741a7803d807a218208ec99500222162030c35500c20d6408bc01110a904563a180110e3103f604b82f9071103ee10581e481f3081c59a40bd89fa2792055c4d7052902a62158538814b02d40ae40a1814203e41b485de8123326c179406981b6045202fc0a500bb017c0dd805c80bf004402f892480c30d641aa87891a36264a02fc05d0a9a00443ac805f0022105c02e8061015604d4054810702ca1bbc65b809107be251404788cb00d224dc2c284411a1224ec3a682ef05e224e41b782eb06620b9c1d682bd026a0a946954069802225142cb805d02ca04c420b8433078e11141ad84c10d521aac356869708ba19ec14380ab04d20fdc202840b1b0214641cd839512760b3c2fb806902920c0449c40a980221d6a048c3df02ca34d403780e1004e0a346e280f680c31d6c732405f80ba110c0a9405d822e004402e80fd124a070c07d86c71b96116202ec13d00ba01842cf81390066070c1de80fb075626bc2ae81170322023c019813904e602f434a86ad0c2a19ec008875b0d8e017c11589370152162a030c117002203f4492405d8022250c00888f70066110c048805d00c102460e183bd0bd627040eb8e9880c3105c21980110fd61edc3ea84fd1c8a04c42c8809113ca1bc41c683c10fc61a1434f87e905de158c50586fd00c21f9a02ec011011e017449240df8066037a08cc03303fd010e008804281670f6c0594115806608a2087c03304cd0436019825e81eb166c07a41058066067a07fc033042d039672a818a81c3059474840d586fe041205ec5a9038102a6267862880670064019808a80d30bd41b28da1198204dc09a84c5005100ce0548069002200cc12e882f00d20044019825d039e0a0432e8665017a1a5c562838105a201a400885970bae023c1c884811b6208f441a40bd8cca2b1471040a98bca00ca034c83101aa00cc2f2894500d2035405e80eb0152038467740bd817a0356019825d124902f607e87c28117022c49f409d813a23da05ccc85010a321449240ad850219742e68c5d0d2e0f941f189c2810704bc41f4069911a33b44184033803217ac04180690065022e008883a810700cc0088265107e023c2b789c10a461444008881d057220da019c08b010609944d5878d017208d41ef856f1382035428885230ac200cc2c5835507c23592041c0b9017a105405687370e4204ac075878b093a020a056c265082a23dc2b780b9046a0f7c05e89c101aa144429185610b1613444c780eb08961aac22e80e519ee2124056884681cb22c405688ae81c30f044c540d58ade038c2ab80e4817b153405c405f80be0d6c26082d28173006405c893e81231fb420a87eb09fa048c04889e5017a1f9205cc7c3128602e441840ad815a359a05ec7e319661f9a05cc6950d56117433c88f719c236cc04740ad9c9e1aba054c21b0ad101a600880688123105471483550e95022e00c893e80d3006441d406181220d3c17884ca80bb391c34a40438f4e08bc412403390c600444d04019803217a42f3804300ba00cc030801105c221b440683a7023a218c42e8069079a210a034c34f0a2a00441368597189e197440c82330505018602180610022210408e82c280c3010c008805d1009010e099883100ba010c1e6888c8087018402e85e70b5a010c05e80e1017205a4067818c80c300cc3e1405d8bce0174008806101fe01a415b805c80d301a44118e2503d901a607f801104de07b440e406180660b1c02ec8310bce04fc4a284230256049c47b40338bd201a413180a90086016c03985e71b920044019882b10da2174056881910a209bc1168357098209f4030866110c619ec04588651c060f0c16a40339b9200441e680d500ba200c403803310110356008885f1036214c019c4fb06ae13040198d9280bb05ac6e4858f04de03541b5808b0a8a0fcc207810d035a1ba434b805d0ba90436008882710262544116854b04fa332413040d58b1e004406a8351035a20a440a86f3045a332a06ac011104e21544098515045a0cba056c01105d102a603488310886) (ReplayFast.packedGroup 6 0x11cc0198ae0803f0074121824d049600cc105801d049a1b7c258803301be315c05380dd1d12007a00ec4b1013a00cc01181330286350c042806b0316139c12380bf01c1002600c80b90bd602742de85cb011e05ac2c285770b0615f40cb803b0066008c0998035088208a402f8147015200240a18d43007e361c1df84d3003a013c15d82d9048a1284091811704a100fe085810703650026019824b048639442528e89001100d600c80b90bd602742de85cb011e05ac2c285770b0615f40cb803b0266035401f8041006a050c102803117ae2f5474481470a52004405788cb01a2033c1174035811e027402082390496093401a80530066041406b4053804604ec2948251018a079c1208e88806b00cc0118053173a287c5e984db01b606cc06b8ae700f206f432385f10c0200d402380a51d12079a01ac111004637145e3859d006a067c55081ed171e32c40ed82c5164a012c03140d782e2026c6e240538266082460181c504c2032412f40418266089412580fb008228841048a7480830ffc1fd8041144614a40658126808308240e38a4a807f065c2be85830b0a02e40b580190bd6035404e85bd0b96023c01d8133015200fc5098041038e092c51a403f813a00fc12584a50192168a01fc09d09f213dc6a1813302860274019802301c207440ea824f037e063c00e84a3096a361c06b805303660164014803f008e04d40e58bb7175e08f45908a99176a14ec144804b02050386011825b094a03640b480950365035604e85bd0b96090c12280bf094a02a40648004817f04cc0988085028600cc0118101040a00c4094809502d102e62f2810e803f16c415d8369004600e4077801f0051029e292843d01d21032042c2250083088c527403b821a119c0198ae1092612542478491008200ec2c18585013a043c2e580b9095610f466984c30b7a00cc0478133028605a409a8085028e004471b4085821e006405484ff024605640538085106102e6020803b092a123c24884930b061614268809d19a6043c26185bd0b96119c0998033003205e405c83fb02fa2b840a08375044a06ba05cc46308ca12542478491092601042c185770b0a134404e810f0bca149426185bd0b9600cc047847d08ce04cc06a81fb02863a240a080f7026a01bc05c818f0152129427b81cb03aa2c845db8baf153208f45da804b051214ec10e40b9826608140a38031154605140d58b90807701040118585007602e42c180e0817302e42f2827a8077161424a849102660914121813100820444249848f01f204fc04e80a9094a071c06380bf01962c845d78a99007602ba0a0c0330046052207cc0f9006612542488133048a090c09882490082123c0118019040a08940a0820304ea17ac2c185cb013a04a40a4c17f012b032404a40f98082124c248801907a6130c0a485ea808300cc07c84930922043c08680f30082130a07cc491092a119c0998033003205b42c2815b15c203e20adc15b0265097e5c2820916810816104820504790946156825f03960942130cafb038e2c6a12fcae3162e071c57a41138226043408780a98b3e04cc0198a5f14ba2ecc2e285cb1842081c603824b01b60934252809b02d236d40548c968227044c0648b6a802b005401280f084bb055404742598b3e13b212ac25503a609620e4cc69065106be5d8829f183d022e04684a5176a2ec45d981d102e62e2a013c1af04ba022c0e48027170d06be5c78bcf035e2a8212ecae515b206bc1504251973207245714227844e129412881c9063e2fb2128c31f1605089e252831f1835087e1d783a304a2087c113858b008b011424a819284a30de41bf8e30848313c425b81e6843b12bc0814135843a04d456e423d9746283c0a0423384661384147850b0b763272119c5c706461432118c52d0a5630e2117cb2f03562a220dbcc35157606dc60d422d852e2b2a115c5bb051d080624d8045032506861eb8ca283370b7c4884103820606820bac20103350246100809080d705ec0ba401f80d6007a114c139021905d6258817482d308bc25041018282081404081010032080408781690087010c2f2805e82d305b45a24141810205040668b328283020404e8141045a2bbc0648b32828308ac0408141015e2a5c0eb8169045209445d58529175108a60d581d11711050604080d11665002e249800a81030274018c2090406040411480bf16560504087810d0b3e08b42f681c717d6172c127808103ae026c063840d0622304c6068aaf0062303a117c42d02fd08b611581688453080c104822b043a072c0b48c10844b0894104820314ad08965138205141d087609a821c82d305a4179422394c6081c509421d95b60814575421b975608145eb42179006021440840f996da03e45b041458066017c0a2420b8806394412d411786b20d5408b8216814f35ac053415582aa0044105421797f60d544c9417980320554042808f0032085c0bc83531175085e1ad8355117105e600c88bf010a2672056c24b0219022e0458b9b03962bda045c1c703922b92042c0ad190a021400880ad107e05e42b78019011604cc0478581106e0d5473186b5196a397c40741798032022c008884102f21182056c019011600442f2884102f202b2108c4c10a6d04ce10880110265084601989108087010c418420b841621841a9884e8417)) (q (ReplayFast.packedGroup 6 0x4160028254820700141424101800a086207dc005046103e6002828a81ef00140ae40f1800a07da033c00500cd02de00280b681df00142fc40ed800a0e82074c0051865039e002890881c3001410640df800a272a06ec00515d9036e0028b8c81af001450b40d5800a277a05fc005145502e60028b108163001458640af800a2fd2056c00516e102a60028c2a814f00145f040a5800a174204fc005157902660028b14812f00145bc4095800a2852049c005178502460028ade811700145dd4089800a2ee2042c005024901fe0028b3680d7001451c4069800a271a02dc0051789012e0028b0e8073001453e4033800a2b42015c005177900a60028b4a804b00145524023800a2a32010c005164500760028bd8803700145f64019800a2a1200bc0051605005627f8834802713f401640098032157402d85070a0a02742dd85e90012006c010802500260dfc034807f033a07042c38235005607cc037818b057a07aa004c005011e17a400c805b0a0e141407f809d0066000400480230382005411f801700de0f7c073801d01a2046c4e582af077e38f40aa401d8032039c1ef8023013a00042f2805b0b7603fc21781090052335401c4017800a00cc04e801d000a027401985e5011e005411f80b100c6006400085e901fe10bc4e582af02aa10240598c57029e0ccc0358836802b0064023809d0066000407f805b0b76320418c83130046179421780151b42005c014813700710056002809d0066016c18c89cb0032157400480470a0a141c01181c10bca023c2f4815507b627242c580f1099e06ec0ca80388013001404e80330002179404785e900b616ec282801901fe161411a8285002a012c015836f1952272c295814f03c2149425c827f01663a6c0048c8100da0792015c005011e02742f48085047e0554015408580b6141c040c0470565012e0028019011e08d4019809d0b0a0a1400a85e900b616ec2ae85070a0a27246e280ed041e0c640528d431396062c0258154802b005408a89c909821e1400887228067008c02d83211b8a00642ae85070a0a070404080331c29020602d83211b8a16ec21785850b06025470a407f81fe0dfc040407d800a30ba037c16d00c901ae008805d1339018e002822c80b70274002806a80970bd46c14039800a07f413d827e80330064047402f800a048200cc5e9000a027402d80190057272c00ec0d104f10066002805b024a16ec2e1809d0002066c03782f301b6007400c823f089e05d4023846d1ce203dc05581f8803b001404e819b00b604942e182f301b60d2400085e5085e05541628d0507b6007407b811100e600ac74f804700720a2c0b38c55076600bc061814f045a0ccc02580630bfa182c051807d00ee2bca037c00500b602742c282850a56001404e814f024a16ec03f806f03c2027a037c005013a053c2c28285069204942dd850500021794011842f08da14940ee81e305ea281c00b8089046e01bc1458121059a23ac43a8e8b119501fe002809d0bca0784004827e80b700140cd809d00fe032c0d4805b0b3e166c2dc8175005a161429681f080b7001403f809d019606a42f2842f0bb6016c0f8407f862e0c6c283819b0046031c064807f087a36846dd81c3075a020606c823280ff0c6c011807f0102055403c4081800a0c8418d85c305ce1614048407f86420c6c04b809900f2055405983db05ca063464881f501e901e60028b7280030014000406b84420492032c00504f1017e0028b6680b714b401640539ab2064a027c3330125010616483051b9a39d2016c00500ca00140278b2d00a600b409281d117ca075c61c8bc1162601dc0d385ef00bd00b6002805f000a010455d80050692016c0298b13009e2cb46348c2d06520c1416488e3002200b2020c0050081016e002805b00cb010455d405b800a016c0228c3480b7001402d84bf061606da02fc2571861014e0028252809f001413540438022212a020c0cd16ed00fe0028212807700145ba4035800a0582019c235027900c60028064804f00141cc401f85ee05f200cc42f0b3e008c11f80471cee005a004c1fd03fe073a002c10f013a00ec00285c90066002400c80c9044e05940214019801208a408685cb0b8a091401981d502c60eac01f4009821a00ec00285c90b8a034406480c300120c7c02740098032001406680c9007617242e2800900620c7c0998033003e082410280db01ee0544735802680630c7c086824b000a030c06480d1007617140998041026a0814112803103ae07445938bcd043605cc5c84019800a006406180c901a205b4086803b0b9216f42e585c5001204cc019818707a6013c047813d076a15b45708205017e02045e881d70069013e09982270226092c09a81cb1642075c045403b800a00ec0b286fe8077001400c8df0800b023c002804f0076002418f8b3f03ae149c5a14005800a00ea027c10d0266060450c8191042d010609985c90b8a1e4c08680a9010208145ea403b863e17242de85cb0b8a04cc0198b85140a280c5a0820716ca02b4186807f02e200ec0c2810d070e325201dc03302e214e464c4035806a14b42958bd2806b2f242938bca803f04bc13081c50396300a00ec1b307ba0f3c0794009821a16142bb85830afa065c01d8019017205ac2f585cb0b7a002400e824d0962007c1db83f9014e) (q (ReplayFast.packedGroup 6 0x404e800b18d2023c0a58007019a03040d08009002a00c401280188017052c047809d0006001c19485ff0042000406680c103d206840048017001e006c08d807500de075c0e9807e8013000c04184c1005201f4081835303ae392401e4007813a002c247801f02ae001c21380110019001e005848f003e055c00e80210012001c2f585850aee15f407180ab0002046408d80f280170274002832918d2038400580008033023c24c8c69004e00b200bc01700320452016c10b020614ac06f402b8002027200dc3ab0776006a006c125001a115a014c4150179009e0018c74804b000c644402380061432010c0030305007e0018e04803b000c0cc401b85c6044a00cc2a70225005e0388112802b0a94089400f80da044a006c36d02250026001809c800f07a400040038002000c00380cd00f1000e001800f011e17a40064003802a006400481d70006001407780fb011d000e1a4801501fa002404b800f0006005c24f8329003e08ec6af85b7042a0412004c019069200540048c6900f600fa00cc349002a03f400c800911c2072200cc57d012d00562838003014a005200bcc730aca31ea00ac0150002003c1a480c7002e10f4086823e802b10240078349002a00240eb8d13002f17a412e40158a0e21f4204834918d20aba007c00f002e005415e80b3099e15c4634800903ae0e9200bc00f139203d4000807100e6148200ac349001e0054001818d000a039200ac17702f60022007c00f0006004462d400f8006003c008c0cd0001003e04780ad0692003c5038c4b0812075c0f0815f0022031c039806f03d2009a008ca070812101c20082bb087a034c04d812c801f023c05a80ac80070fcc21784290006023c0568a0b001b044c02183570239000e0018007819e0002001c5c70006023408380f1000221c404781d701d1001606380008007171c217842d0852000c047802d024613fc02e8159108a254409588788007000c06480cb00f1000e0478011000610bc2e3801515ad000e068804a8003017c0238003000a14bc0078017004600040458021000e003401f80df091e00640858305059201dc199804f0c1a18443378693053a0a6c1ae84890c2d00360028007004a005a003c0050002003c00d808f09e606e40e6864d0da613940e8814b005e0034003401b801e139400b800300460014000802100ee011c045852f007e00ac56482c9060a075c04985c3009e016c30684891ab900060a58001000a074402c4001802e071400280030002015401481b50362069c05b801b00ae0072014c0170006008c0028063038a011c057848d0a5e010406f802581a203b2011c0c5000a07540f1810b03b6005c00180470a5e00fc06f80250116036c1648127009a008a012c1c5003a02bc1828036803334bc0048c88802f006400180050122011c01f814b0362161400b400f8006011c002802d001e00a4078802d010a009405d866f0d220b24181835f009100a60028060804b07540804023831228ba00cc0d10065003e05881cb011500161008004801b0d241b78211022500160018005008e0114016803f001a003c05880a706fa02a2007c0d1001e00ec2f98028801f02e424380dc801b034404a400583a2001400680d100690036023803f092a014a002c49b0326003c02380050936064c007801901a2052c047836f001a044a00cc3f1034500362608335007500166f7803e8007000c002820101f1000e0ea801903a2009402881d7013e12bc01c80770046000c199800d0145008e0688022808f017c023404983ae0122023cc69011e011c01680f7009214a4078806181a200c2024c0990396024a023c047011e1264035850b00920de403485c700be019c634805509c234bc68e8c9305620f3c2e180d9014217a4040816f00c2019406f4081879e0de4075806f026e04e464881eb0af20462035c06900ce012424c82ab03260022034c0670092017c24c850d0a120c6415182ab00d2064c07c4069822631a408780df059a040a033c1d118d2019a024c49900920202033c14b00b300bc093814a803b00740e280dc8093012418c8a7280ab035403581c501ad012602f849900920c74052805501fe052c02c81d101ce01a4640405981fe02fc0048df480ab045c1ff84050932012418e80a500be030c0698055001205ec043811103ca074415f80590bd205b202ac05f0932012418e81170186034c1b0808f014a0a9c189818318ea322406f806302160ccc295810305ae0b7402f80f907fe10140a585770b0a0cdc0a9810900ce04840d881d9148a015404481ad04e1030e05281d50186002462d8c890bd6077c30d4117893201241538192814b100c1fe80a4817f03fc0008c808093017c24c8d2f0a1a142c3ca804909c6037c6a5808f0bd202b608b811e814b102c1154097885e09640524095804600ec16580ac80ff186c2f5405f811e032406380230296017c01680cb00f214a404b81d7006a027202fc8e900fe06d40d8803b0b0a017a034c09500d2069c05f41278b0a019a03ac07503dd04961ea8112824322b4008880a81ff31ec10f80ff1901046e0398112807f00fc08ac2e702270bf449b411187ee04e4043405d908a017408e406581a20192021ce3506b20d6c021410f88ca11aa086c4831901001600281a4821700140a74109800a0532083c00504ed) (ReplayFast.packedGroup 0 0x4e80030106000404780230025000600080cf0055000604e8005013a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok19728 : (runProg 6 (evenMask 217) (s19728,get4 s19728 0) p19728).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H2_R1_H4_R1_H2_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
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
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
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
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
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
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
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
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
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
  have Z1042 := (m.sepC 20 (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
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
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1290 := (m.upC 24 1 [25, 8, 56] (by decide))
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
  have Z1334 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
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
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1552 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1566 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1567 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1568 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1569 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1571 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1588 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1612 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1613 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1618 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1678 := (m.sepC 32 (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1697 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1746 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1749 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1753 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1769 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1770 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1802 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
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
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1880 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1904 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1968 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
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
  have Z2034 := (m.upC 38 1 [36, 34, 54] (by decide))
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
  have Z2061 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2063 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2066 := (m.upC 39 0 [35, 47, 55] (by decide))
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
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2196 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2210 := (m.upC 42 0 [43, 40] (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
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
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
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
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2692 := (m.upC 52 0 [54, 48, 60] (by decide))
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
  have Z2738 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2747 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2898 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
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
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3185 := (m.upC 61 1 [60, 63, 57] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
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
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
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
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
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
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4077 := (m.poolC true [11, 28] [16] 0 0 (by decide))
  have Z4079 := (m.poolC true [11, 28] [32] 0 0 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4222 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4226 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4469 := (m.poolC true [26, 28] [16] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 28] [32] 0 0 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4493 := (m.poolC true [26, 47] [16] 0 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4497 := (m.poolC true [26, 55] [16] 0 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4499 := (m.poolC true [26, 55] [32] 0 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4562 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 30] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 15] [46] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 30] [46] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 15] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [6, 17] [46] 0 1 (by decide))
  have Z6116 := (m.poolC false [6, 18] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 20] [46] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 27] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 29] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 30] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6257 := (m.poolC false [15, 29] [40] 0 0 (by decide))
  have Z6260 := (m.poolC false [15, 29] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [15, 30] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [15, 53] [40] 1 0 (by decide))
  have Z6280 := (m.poolC false [15, 53] [46] 0 1 (by decide))
  have Z6284 := (m.poolC false [15, 54] [46] 0 1 (by decide))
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
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6340 := (m.poolC false [17, 54] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [17, 57] [40] 1 0 (by decide))
  have Z6344 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6368 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6372 := (m.poolC false [18, 30] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6412 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [20, 30] [40] 1 0 (by decide))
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
  have Z6500 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6520 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6526 := (m.poolC false [24, 57] [40] 1 0 (by decide))
  have Z6528 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [27, 30] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6556 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 57] [40] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [29, 30] [46] 0 1 (by decide))
  have Z6576 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6592 := (m.poolC false [29, 54] [46] 0 1 (by decide))
  have Z6596 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [30, 53] [46] 0 1 (by decide))
  have Z6664 := (m.poolC false [39, 54] [46] 0 1 (by decide))
  have Z6696 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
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
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [15, 24, 27] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [15, 24, 53] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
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
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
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
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [24, 54, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [29, 30, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [29, 30, 57] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  intro h16 h27 h30 h64 h72 h74 h78 h87 h88 h91 h96 h124 h128
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u10 := (R u74 Z459 74)
  have u23 := (R u87 Z1148 87)
  have u24 := (R u88 Z1201 88)
  have u86 := (R u88 (R u87 (R u72 Z1230 72) 87) 88)
  have u84 := (R u88 (R u87 (R u72 Z1233 72) 87) 88)
  have u120 := (R u88 (R u87 (R u72 Z1237 72) 87) 88)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s19728 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z5053 u120 120),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1307,(R Z6264 u16 16),Z1307,Z1307⟩,⟨(R u109 Z2322 109),Z7627,(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3353⟩,⟨⟨(R u65 Z226 65),(R (R Z5235 u27 27) u91 91),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R (R (R (R Z1649 u16 16) u24 24) u30 30) u64 64),Z6725,(R (R (R (R Z1649 u16 16) u24 24) u30 30) u64 64),(R (R (R (R Z1649 u16 16) u24 24) u30 30) u64 64)⟩,(R u49 Z2525 49),Z3672⟩,⟨⟨(R u43 Z521 43),(R (R (R Z5449 u27 27) u86 86) u91 91),(R u43 Z521 43),(R u43 Z521 43)⟩,⟨Z1950,Z6990,Z1950,Z1950⟩,Z2754,(R Z4052 u78 78)⟩,⟨⟨Z894,(R Z5716 u96 96),Z894,Z894⟩,⟨Z2155,(R Z7384 u16 16),Z2155,Z2155⟩,(R u124 Z3093 124),Z4550⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R (R Z5098 u78 78) u86 86) u120 120),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u74 Z1349 74),Z6336,(R u74 Z1349 74),(R u74 Z1349 74)⟩,⟨(R u45 Z2338 45),Z7764,(R u45 Z2338 45),(R u45 Z2338 45)⟩,Z3456⟩,⟨⟨(R (R Z321 u8 8) u23 23),Z5261,(R (R Z321 u8 8) u23 23),(R (R Z321 u8 8) u23 23)⟩,⟨Z1756,Z6789,Z1756,Z1756⟩,(R u113 Z2558 113),Z3735⟩,⟨⟨(R u74 Z602 74),Z5606,(R u74 Z602 74),(R u74 Z602 74)⟩,⟨Z1988,Z7072,Z1988,Z1988⟩,(R u87 Z2832 87),(R (R Z4150 u78 78) u96 96)⟩,⟨⟨(R (R Z962 u23 23) u27 27),(R Z5772 u96 96),(R (R Z962 u23 23) u27 27),(R (R Z962 u23 23) u27 27)⟩,⟨(R u43 Z2225 43),Z7421,(R u43 Z2225 43),(R u43 Z2225 43)⟩,(R u109 Z3143 109),Z4708⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R (R Z5137 u27 27) u78 78) u91 91),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1492,Z6430,Z1492,Z1492⟩,(R u109 (R u107 Z2421 107) 109),Z3505⟩,⟨⟨(R u88 (R u72 Z385 72) 88),(R Z5294 u120 120),(R u88 (R u72 Z385 72) 88),(R u88 (R u72 Z385 72) 88)⟩,⟨(R u107 Z1828 107),Z6863,(R u107 Z1828 107),(R u107 Z1828 107)⟩,Z2647,Z3793⟩,⟨⟨(R (R (R Z692 u10 10) u16 16) u30 30),(R (R (R (R Z5668 u27 27) u91 91) u96 96) u120 120),(R (R (R Z692 u10 10) u16 16) u30 30),(R (R (R Z692 u10 10) u16 16) u30 30)⟩,⟨Z2044,(R Z7303 u16 16),Z2044,Z2044⟩,Z2946,(R Z4270 u84 84)⟩,⟨⟨(R u87 Z1083 87),Z5956,(R u87 Z1083 87),(R u87 Z1083 87)⟩,⟨(R u43 Z2243 43),(R Z7457 u30 30),(R u43 Z2243 43),(R u43 Z2243 43)⟩,Z3193,(R (R Z4991 u27 27) u91 91)⟩⟩,⟨⟨⟨(R Z162 u8 8),(R Z5173 u78 78),(R Z162 u8 8),(R Z162 u8 8)⟩,⟨(R (R Z1567 u86 86) u96 96),Z6562,(R (R Z1567 u86 86) u96 96),(R (R Z1567 u86 86) u96 96)⟩,(R u49 Z2505 49),Z3616⟩,⟨⟨(R u74 Z488 74),(R Z5372 u84 84),(R u74 Z488 74),(R u74 Z488 74)⟩,⟨Z1880,Z6939,Z1880,Z1880⟩,(R u113 Z2712 113),Z3854⟩,⟨⟨Z775,(R (R Z5691 u27 27) u91 91),Z775,Z775⟩,⟨Z2076,(R Z7343 u16 16),Z2076,Z2076⟩,(R u124 Z2987 124),(R (R Z4490 u27 27) u91 91)⟩,⟨⟨(R u88 (R u87 Z1183 87) 88),Z6072,(R u88 (R u87 Z1183 87) 88),(R u88 (R u87 Z1183 87) 88)⟩,⟨(R u45 Z2299 45),(R Z7532 u30 30),(R u45 Z2299 45),(R u45 Z2299 45)⟩,Z3255,Z5011⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),(R Z5065 u78 78),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1322,Z6298,Z1322,Z1322⟩,⟨(R u109 Z2326 109),(R Z7697 u30 30),(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3375⟩,⟨⟨(R u65 Z239 65),Z5240,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u49 (R u1 Z1688 1) 49),(R Z6764 u16 16),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,(R u49 Z2530 49),Z3682⟩,⟨⟨(R u107 Z547 107),(R Z5463 u86 86),(R u107 Z547 107),(R u107 Z547 107)⟩,⟨Z1962,Z6999,Z1962,Z1962⟩,(R (R Z2782 u86 86) u120 120),(R (R Z4076 u27 27) u91 91)⟩,⟨⟨Z906,(R Z5754 u96 96),Z906,Z906⟩,⟨(R u74 Z2201 74),Z7400,(R u74 Z2201 74),(R u74 Z2201 74)⟩,(R u124 Z3098 124),(R Z4562 u96 96)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z5120 u78 78),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1355,Z6350,Z1355,Z1355⟩,⟨(R u109 Z2358 109),(R Z7776 u30 30),(R u109 Z2358 109),(R u109 Z2358 109)⟩,Z3465⟩,⟨⟨(R u72 Z330 72),(R Z5268 u96 96),(R u72 Z330 72),(R u72 Z330 72)⟩,⟨Z1774,(R Z6809 u30 30),Z1774,Z1774⟩,(R u49 Z2578 49),Z3758⟩,⟨⟨Z618,(R (R Z5655 u27 27) u91 91),Z618,Z618⟩,⟨Z1992,(R Z7098 u30 30),Z1992,Z1992⟩,Z2843,(R Z4168 u78 78)⟩,⟨⟨Z993,(R Z5782 u96 96),Z993,Z993⟩,⟨(R u107 Z2229 107),Z7440,(R u107 Z2229 107),(R u107 Z2229 107)⟩,(R u109 Z3151 109),(R Z4919 u78 78)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R (R Z5153 u78 78) u96 96) u120 120),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1496,Z6442,Z1496,Z1496⟩,(R (R Z2458 u16 16) u64 64),Z3522⟩,⟨⟨(R u88 (R u72 Z393 72) 88),(R (R (R Z5352 u27 27) u84 84) u91 91),(R u88 (R u72 Z393 72) 88),(R u88 (R u72 Z393 72) 88)⟩,⟨Z1850,Z6872,Z1850,Z1850⟩,(R Z2652 u60 60),Z3817⟩,⟨⟨(R (R Z696 u10 10) u30 30),(R (R Z5675 u27 27) u91 91),(R (R Z696 u10 10) u30 30),(R (R Z696 u10 10) u30 30)⟩,⟨Z2049,(R Z7310 u16 16),Z2049,Z2049⟩,Z2964,(R Z4350 u86 86)⟩,⟨⟨Z1105,(R Z5996 u30 30),Z1105,Z1105⟩,⟨(R u43 Z2249 43),Z7475,(R u43 Z2249 43),(R u43 Z2249 43)⟩,(R u128 Z3199 128),(R (R Z4995 u27 27) u91 91)⟩⟩,⟨⟨⟨(R Z167 u8 8),(R (R Z5183 u78 78) u120 120),(R Z167 u8 8),(R Z167 u8 8)⟩,⟨Z1572,(R Z6580 u30 30),Z1572,Z1572⟩,(R u113 Z2510 113),Z3620⟩,⟨⟨(R u74 Z500 74),(R (R Z5381 u84 84) u96 96),(R u74 Z500 74),(R u74 Z500 74)⟩,⟨Z1887,Z6943,Z1887,Z1887⟩,(R u113 Z2719 113),Z3873⟩,⟨⟨(R u72 Z812 72),(R (R Z5696 u27 27) u91 91),(R u72 Z812 72),(R u72 Z812 72)⟩,⟨(R u72 Z2082 72),(R Z7357 u16 16),(R u72 Z2082 72),(R u72 Z2082 72)⟩,(R u43 Z3011 43),(R (R Z4495 u27 27) u91 91)⟩,⟨⟨(R Z1276 u27 27),Z6116,(R Z1276 u27 27),(R Z1276 u27 27)⟩,⟨(R u45 Z2310 45),Z7584,(R u45 Z2310 45),(R u45 Z2310 45)⟩,(R u128 (R u124 Z3302 124) 128),(R Z5015 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R (R Z5078 u78 78) u84 84) u96 96),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u74 Z1339 74),Z6310,(R u74 Z1339 74),(R u74 Z1339 74)⟩,⟨(R u45 Z2330 45),Z7728,(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3390⟩,⟨⟨Z267,(R (R Z5250 u27 27) u91 91),Z267,Z267⟩,⟨(R u113 (R u65 Z1723 65) 113),(R Z6774 u16 16),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,(R u113 Z2550 113),Z3691⟩,⟨⟨Z565,(R (R (R Z5588 u27 27) u91 91) u96 96),Z565,Z565⟩,⟨Z1973,(R Z7004 u30 30),Z1973,Z1973⟩,Z2787,Z4100⟩,⟨⟨(R (R Z931 u84 84) u86 86),(R Z5760 u96 96),(R (R Z931 u84 84) u86 86),(R (R Z931 u84 84) u86 86)⟩,⟨(R u43 Z2213 43),Z7409,(R u43 Z2213 43),(R u43 Z2213 43)⟩,(R u45 Z3115 45),Z4618⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R (R (R Z5128 u27 27) u78 78) u91 91) u96 96),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1427,Z6406,Z1427,Z1427⟩,⟨(R Z2381 u78 78),(R Z7783 u30 30),(R Z2381 u78 78),(R Z2381 u78 78)⟩,Z3491⟩,⟨⟨(R u87 (R u72 Z334 72) 87),(R (R Z5273 u96 96) u120 120),(R u87 (R u72 Z334 72) 87),(R u87 (R u72 Z334 72) 87)⟩,⟨Z1780,(R Z6839 u30 30),Z1780,Z1780⟩,(R u113 Z2602 113),Z3762⟩,⟨⟨(R u45 Z628 45),(R (R (R Z5659 u27 27) u91 91) u120 120),(R u45 Z628 45),(R u45 Z628 45)⟩,⟨Z1996,(R Z7294 u16 16),Z1996,Z1996⟩,(R (R Z2862 u24 24) u64 64),Z4202⟩,⟨⟨Z1003,Z5816,Z1003,Z1003⟩,⟨(R u107 Z2234 107),Z7447,(R u107 Z2234 107),(R u107 Z2234 107)⟩,(R (R Z3180 u30 30) u64 64),(R Z4933 u120 120)⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z5163 u78 78),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1513,(R Z6500 u30 30),Z1513,Z1513⟩,(R u128 Z2477 128),Z3553⟩,⟨⟨(R u88 (R u72 Z399 72) 88),(R (R (R Z5356 u27 27) u84 84) u91 91),(R u88 (R u72 Z399 72) 88),(R u88 (R u72 Z399 72) 88)⟩,⟨Z1859,(R (R Z6923 u16 16) u30 30),Z1859,Z1859⟩,(R u124 Z2668 124),Z3826⟩,⟨⟨(R Z747 u16 16),(R (R Z5681 u27 27) u91 91),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z2054,(R Z7322 u16 16),Z2054,Z2054⟩,Z2971,(R (R Z4469 u27 27) u91 91)⟩,⟨⟨(R u88 (R u87 Z1175 87) 88),Z6032,(R u88 (R u87 Z1175 87) 88),(R u88 (R u87 Z1175 87) 88)⟩,⟨(R u124 (R u107 Z2271 107) 124),Z7481,(R u124 (R u107 Z2271 107) 124),(R u124 (R u107 Z2271 107) 124)⟩,Z3209,(R (R Z5000 u27 27) u91 91)⟩⟩,⟨⟨⟨(R u72 Z180 72),(R Z5197 u84 84),(R u72 Z180 72),(R u72 Z180 72)⟩,⟨Z1588,Z6616,Z1588,Z1588⟩,(R u113 Z2514 113),Z3637⟩,⟨⟨(R (R u74 Z507 74) u78 78),(R Z5417 u84 84),(R (R u74 Z507 74) u78 78),(R (R u74 Z507 74) u78 78)⟩,⟨(R u45 Z1892 45),Z6961,(R u45 Z1892 45),(R u45 Z1892 45)⟩,Z2731,Z3878⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z5701 u27 27) u91 91),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u72 Z2090 72),(R (R Z7363 u16 16) u30 30),(R u72 Z2090 72),(R u72 Z2090 72)⟩,(R u124 (R u107 Z3033 107) 124),(R (R (R Z4499 u27 27) u91 91) u120 120)⟩,⟨⟨Z1287,(R Z6136 u30 30),Z1287,Z1287⟩,⟨(R u109 Z2314 109),Z7595,(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3322,Z5028⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z5086 u78 78) u84 84),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1344,Z6320,Z1344,Z1344⟩,⟨(R u45 Z2334 45),(R Z7736 u30 30),(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3451⟩,⟨⟨(R u72 Z286 72),(R (R (R Z5254 u27 27) u91 91) u120 120),(R u72 Z286 72),(R u72 Z286 72)⟩,⟨Z1749,Z6783,Z1749,Z1749⟩,(R u113 Z2554 113),Z3713⟩,⟨⟨(R (R Z591 u10 10) u16 16),(R (R (R Z5594 u27 27) u91 91) u120 120),(R (R Z591 u10 10) u16 16),(R (R Z591 u10 10) u16 16)⟩,⟨Z1981,Z7031,Z1981,Z1981⟩,(R Z2810 u23 23),(R (R Z4126 u78 78) u84 84)⟩,⟨⟨(R (R Z957 u23 23) u27 27),(R Z5766 u96 96),(R (R Z957 u23 23) u27 27),(R (R Z957 u23 23) u27 27)⟩,⟨(R u43 Z2221 43),Z7417,(R u43 Z2221 43),(R u43 Z2221 43)⟩,(R u109 Z3134 109),(R Z4680 u120 120)⟩⟩,⟨⟨⟨(R u74 (R u65 Z63 65) 74),(R (R (R Z5132 u27 27) u78 78) u91 91),(R u74 (R u65 Z63 65) 74),(R u74 (R u65 Z63 65) 74)⟩,⟨Z1466,(R Z6416 u30 30),Z1466,Z1466⟩,⟨(R u45 (R u43 Z2395 43) 45),(R Z7791 u30 30),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,Z3498⟩,⟨⟨Z341,Z5278,Z341,Z341⟩,⟨(R u43 Z1802 43),(R Z6851 u30 30),(R u43 Z1802 43),(R u43 Z1802 43)⟩,(R u113 Z2613 113),Z3767⟩,⟨⟨(R u109 Z660 109),(R (R (R Z5664 u27 27) u91 91) u96 96),(R u109 Z660 109),(R u109 Z660 109)⟩,⟨Z2020,(R Z7299 u16 16),Z2020,Z2020⟩,(R u49 Z2898 49),Z4222⟩,⟨⟨Z1042,Z5852,Z1042,Z1042⟩,⟨(R u107 Z2238 107),(R Z7453 u30 30),(R u107 Z2238 107),(R u107 Z2238 107)⟩,(R u128 Z3185 128),(R (R (R Z4954 u27 27) u86 86) u91 91)⟩⟩,⟨⟨⟨Z139,(R Z5167 u78 78),Z139,Z139⟩,⟨Z1517,(R Z6536 u30 30),Z1517,Z1517⟩,(R u49 Z2490 49),Z3589⟩,⟨⟨(R u74 (R u65 Z437 65) 74),(R (R (R Z5361 u27 27) u84 84) u91 91),(R u74 (R u65 Z437 65) 74),(R u74 (R u65 Z437 65) 74)⟩,⟨Z1869,Z6932,Z1869,Z1869⟩,(R u49 Z2692 49),Z3831⟩,⟨⟨Z755,(R (R Z5686 u27 27) u91 91),Z755,Z755⟩,⟨Z2063,(R Z7327 u16 16),Z2063,Z2063⟩,(R u124 Z2983 124),(R (R (R Z4474 u27 27) u91 91) u96 96)⟩,⟨⟨(R u88 (R u87 Z1179 87) 88),Z6052,(R u88 (R u87 Z1179 87) 88),(R u88 (R u87 Z1179 87) 88)⟩,⟨(R u107 Z2275 107),(R Z7492 u30 30),(R u107 Z2275 107),(R u107 Z2275 107)⟩,(R Z3235 u64 64),Z5004⟩⟩,⟨⟨⟨(R u1 Z200 1),(R Z5207 u84 84),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u87 Z1618 87),Z6716,(R u87 Z1618 87),(R u87 Z1618 87)⟩,(R u113 Z2518 113),Z3653⟩,⟨⟨(R (R u74 Z511 74) u78 78),(R (R (R Z5445 u27 27) u86 86) u91 91),(R (R u74 Z511 74) u78 78),(R (R u74 Z511 74) u78 78)⟩,⟨(R u109 Z1925 109),Z6968,(R u109 Z1925 109),(R u109 Z1925 109)⟩,Z2747,Z3882⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z5710 u96 96),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u109 (R u107 Z2129 107) 109),(R (R Z7367 u16 16) u30 30),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,(R u128 (R u124 Z3085 124) 128),Z4534⟩,⟨⟨(R Z1302 u91 91),(R Z6242 u16 16),(R Z1302 u91 91),(R Z1302 u91 91)⟩,⟨(R u109 Z2318 109),(R Z7600 u30 30),(R u109 Z2318 109),(R u109 Z2318 109)⟩,Z3328,Z5040⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z5057 u78 78) u84 84),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1309,(R Z6278 u16 16),Z1309,Z1309⟩,⟨(R u109 Z2323 109),Z7628,(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3357⟩,⟨⟨(R u65 Z227 65),Z5236,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R (R (R Z1650 u16 16) u24 24) u64 64),Z6727,(R (R (R Z1650 u16 16) u24 24) u64 64),(R (R (R Z1650 u16 16) u24 24) u64 64)⟩,(R u49 Z2526 49),Z3675⟩,⟨⟨(R u43 Z525 43),(R (R (R (R Z5450 u27 27) u86 86) u91 91) u120 120),(R u43 Z525 43),(R u43 Z525 43)⟩,⟨Z1955,(R Z6992 u30 30),Z1955,Z1955⟩,Z2755,Z4054⟩,⟨⟨Z896,Z5737,Z896,Z896⟩,⟨(R Z2177 u10 10),(R Z7388 u16 16),(R Z2177 u10 10),(R Z2177 u10 10)⟩,(R u128 (R u124 Z3095 124) 128),Z4552⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z5101 u78 78) u86 86),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u74 Z1350 74),Z6340,(R u74 Z1350 74),(R u74 Z1350 74)⟩,⟨(R u45 Z2339 45),(R Z7770 u30 30),(R u45 Z2339 45),(R u45 Z2339 45)⟩,Z3458⟩,⟨⟨(R (R Z323 u8 8) u23 23),(R Z5264 u120 120),(R (R Z323 u8 8) u23 23),(R (R Z323 u8 8) u23 23)⟩,⟨Z1768,Z6791,Z1768,Z1768⟩,Z2575,Z3739⟩,⟨⟨(R u74 Z603 74),Z5607,(R u74 Z603 74),(R u74 Z603 74)⟩,⟨Z1989,(R Z7073 u30 30),Z1989,Z1989⟩,(R u87 Z2833 87),(R Z4154 u78 78)⟩,⟨⟨(R (R Z986 u84 84) u91 91),(R Z5773 u96 96),(R (R Z986 u84 84) u91 91),(R (R Z986 u84 84) u91 91)⟩,⟨(R u107 Z2226 107),Z7434,(R u107 Z2226 107),(R u107 Z2226 107)⟩,(R u109 Z3145 109),(R Z4716 u120 120)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z5146 u78 78),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1493,Z6434,Z1493,Z1493⟩,Z2435,Z3506⟩,⟨⟨(R u88 (R u72 Z387 72) 88),Z5296,(R u88 (R u72 Z387 72) 88),(R u88 (R u72 Z387 72) 88)⟩,⟨Z1833,Z6869,Z1833,Z1833⟩,(R Z2649 u60 60),Z3794⟩,⟨⟨(R (R Z693 u10 10) u16 16),(R (R (R Z5670 u27 27) u91 91) u96 96),(R (R Z693 u10 10) u16 16),(R (R Z693 u10 10) u16 16)⟩,⟨Z2046,(R Z7304 u16 16),Z2046,Z2046⟩,Z2952,(R (R Z4274 u84 84) u96 96)⟩,⟨⟨(R Z1093 u86 86),Z5960,(R Z1093 u86 86),(R Z1093 u86 86)⟩,⟨(R u43 Z2244 43),(R Z7458 u30 30),(R u43 Z2244 43),(R u43 Z2244 43)⟩,(R u128 Z3195 128),(R (R (R Z4992 u27 27) u91 91) u96 96)⟩⟩,⟨⟨⟨(R Z163 u8 8),(R Z5176 u78 78),(R Z163 u8 8),(R Z163 u8 8)⟩,⟨(R (R Z1568 u78 78) u96 96),Z6564,(R (R Z1568 u78 78) u96 96),(R (R Z1568 u78 78) u96 96)⟩,(R u113 Z2506 113),Z3617⟩,⟨⟨(R u74 Z489 74),(R (R Z5374 u84 84) u96 96),(R u74 Z489 74),(R u74 Z489 74)⟩,⟨Z1884,Z6940,Z1884,Z1884⟩,(R u113 Z2713 113),Z3861⟩,⟨⟨Z776,(R (R Z5692 u27 27) u91 91),Z776,Z776⟩,⟨Z2077,(R (R Z7344 u16 16) u30 30),Z2077,Z2077⟩,(R u124 Z2988 124),(R (R Z4492 u27 27) u91 91)⟩,⟨⟨(R u88 (R u87 Z1184 87) 88),Z6088,(R u88 (R u87 Z1184 87) 88),(R u88 (R u87 Z1184 87) 88)⟩,⟨(R u45 Z2300 45),(R Z7534 u30 30),(R u45 Z2300 45),(R u45 Z2300 45)⟩,Z3263,(R Z5012 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R Z5066 u78 78),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1334,Z6300,Z1334,Z1334⟩,⟨(R u109 Z2327 109),(R Z7703 u30 30),(R u109 Z2327 109),(R u109 Z2327 109)⟩,Z3382⟩,⟨⟨Z244,(R (R Z5247 u27 27) u91 91),Z244,Z244⟩,⟨(R u49 (R u1 Z1697 1) 49),(R Z6766 u16 16),(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,(R u49 Z2531 49),Z3683⟩,⟨⟨(R u107 Z551 107),(R Z5489 u86 86),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1964,(R Z7001 u30 30),Z1964,Z1964⟩,(R (R Z2783 u86 86) u120 120),Z4077⟩,⟨⟨Z907,(R Z5755 u96 96),Z907,Z907⟩,⟨Z2202,Z7401,Z2202,Z2202⟩,(R u124 Z3102 124),(R Z4566 u96 96)⟩⟩,⟨⟨⟨Z35,(R Z5125 u78 78),Z35,Z35⟩,⟨Z1413,(R Z6366 u30 30),Z1413,Z1413⟩,⟨(R u109 Z2360 109),(R Z7777 u30 30),(R u109 Z2360 109),(R u109 Z2360 109)⟩,Z3467⟩,⟨⟨(R u72 Z331 72),(R Z5269 u96 96),(R u72 Z331 72),(R u72 Z331 72)⟩,⟨Z1775,Z6812,Z1775,Z1775⟩,(R u49 Z2579 49),Z3759⟩,⟨⟨(R u45 Z622 45),(R (R Z5656 u27 27) u91 91),(R u45 Z622 45),(R u45 Z622 45)⟩,⟨Z1993,Z7126,Z1993,Z1993⟩,Z2846,(R Z4172 u78 78)⟩,⟨⟨Z997,(R (R Z5784 u96 96) u120 120),Z997,Z997⟩,⟨(R u107 Z2230 107),Z7441,(R u107 Z2230 107),(R u107 Z2230 107)⟩,Z3153,(R (R Z4925 u27 27) u91 91)⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z5157 u78 78),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1497,Z6444,Z1497,Z1497⟩,(R (R Z2459 u16 16) u64 64),Z3524⟩,⟨⟨(R u88 (R u72 Z395 72) 88),(R (R (R (R Z5353 u27 27) u84 84) u91 91) u96 96),(R u88 (R u72 Z395 72) 88),(R u88 (R u72 Z395 72) 88)⟩,⟨Z1853,(R Z6892 u30 30),Z1853,Z1853⟩,(R Z2653 u60 60),Z3818⟩,⟨⟨(R (R (R Z697 u10 10) u16 16) u30 30),(R (R (R Z5676 u27 27) u91 91) u120 120),(R (R (R Z697 u10 10) u16 16) u30 30),(R (R (R Z697 u10 10) u16 16) u30 30)⟩,⟨Z2050,(R (R Z7311 u16 16) u30 30),Z2050,Z2050⟩,Z2965,(R (R Z4356 u86 86) u120 120)⟩,⟨⟨Z1114,Z6000,Z1114,Z1114⟩,⟨(R u43 Z2251 43),Z7476,(R u43 Z2251 43),(R u43 Z2251 43)⟩,(R u128 Z3200 128),(R (R Z4996 u27 27) u91 91)⟩⟩,⟨⟨⟨(R u72 Z172 72),(R (R Z5188 u78 78) u120 120),(R u72 Z172 72),(R u72 Z172 72)⟩,⟨Z1575,(R Z6588 u30 30),Z1575,Z1575⟩,(R u113 Z2511 113),Z3632⟩,⟨⟨(R u74 Z501 74),(R Z5389 u84 84),(R u74 Z501 74),(R u74 Z501 74)⟩,⟨Z1888,Z6944,Z1888,Z1888⟩,(R u113 Z2720 113),Z3874⟩,⟨⟨(R u72 Z821 72),(R (R Z5697 u27 27) u91 91),(R u72 Z821 72),(R u72 Z821 72)⟩,⟨(R u72 Z2084 72),(R Z7358 u16 16),(R u72 Z2084 72),(R u72 Z2084 72)⟩,(R u43 Z3016 43),(R (R Z4496 u27 27) u91 91)⟩,⟨⟨(R Z1278 u27 27),Z6118,(R Z1278 u27 27),(R Z1278 u27 27)⟩,⟨(R u45 Z2311 45),Z7586,(R u45 Z2311 45),(R u45 Z2311 45)⟩,(R u128 (R (R Z3314 u96 96) u120 120) 128),(R (R Z5017 u96 96) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z5080 u78 78) u84 84),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u74 Z1341 74),Z6312,(R u74 Z1341 74),(R u74 Z1341 74)⟩,⟨(R u45 Z2331 45),Z7730,(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3433⟩,⟨⟨(R Z269 u8 8),(R (R Z5251 u27 27) u91 91),(R Z269 u8 8),(R Z269 u8 8)⟩,⟨Z1731,(R Z6775 u16 16),Z1731,Z1731⟩,(R u113 Z2551 113),Z3696⟩,⟨⟨(R (R Z586 u10 10) u16 16),(R (R Z5589 u27 27) u91 91),(R (R Z586 u10 10) u16 16),(R (R Z586 u10 10) u16 16)⟩,⟨Z1975,(R Z7005 u30 30),Z1975,Z1975⟩,Z2793,Z4104⟩,⟨⟨(R (R Z932 u84 84) u86 86),(R Z5761 u96 96),(R (R Z932 u84 84) u86 86),(R (R Z932 u84 84) u86 86)⟩,⟨(R u43 Z2214 43),Z7412,(R u43 Z2214 43),(R u43 Z2214 43)⟩,(R u45 Z3117 45),(R Z4636 u120 120)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R (R Z5129 u27 27) u78 78) u91 91),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1430,Z6410,Z1430,Z1430⟩,⟨(R u45 (R u43 Z2383 43) 45),(R Z7784 u30 30),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,Z3493⟩,⟨⟨(R u72 Z335 72),(R Z5275 u96 96),(R u72 Z335 72),(R u72 Z335 72)⟩,⟨Z1781,Z6842,Z1781,Z1781⟩,(R u113 Z2603 113),Z3763⟩,⟨⟨(R u45 Z634 45),(R (R Z5661 u27 27) u91 91),(R u45 Z634 45),(R u45 Z634 45)⟩,⟨Z2006,(R Z7296 u16 16),Z2006,Z2006⟩,(R (R Z2864 u24 24) u64 64),(R (R Z4206 u27 27) u91 91)⟩,⟨⟨Z1004,Z5830,Z1004,Z1004⟩,⟨(R u107 Z2235 107),Z7449,(R u107 Z2235 107),(R u107 Z2235 107)⟩,(R (R Z3181 u30 30) u64 64),Z4935⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z5164 u78 78),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1514,Z6520,Z1514,Z1514⟩,(R u128 Z2480 128),Z3555⟩,⟨⟨(R u72 Z401 72),(R (R (R Z5357 u27 27) u84 84) u91 91),(R u72 Z401 72),(R u72 Z401 72)⟩,⟨Z1862,(R Z6925 u16 16),Z1862,Z1862⟩,(R (R Z2677 u84 84) u120 120),Z3827⟩,⟨⟨(R Z748 u16 16),(R (R Z5682 u27 27) u91 91),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z2055,(R (R Z7323 u16 16) u30 30),Z2055,Z2055⟩,(R u124 Z2973 124),(R (R Z4470 u27 27) u91 91)⟩,⟨⟨(R u88 (R u87 Z1176 87) 88),(R Z6040 u16 16),(R u88 (R u87 Z1176 87) 88),(R u88 (R u87 Z1176 87) 88)⟩,⟨(R u107 Z2272 107),Z7483,(R u107 Z2272 107),(R u107 Z2272 107)⟩,Z3211,(R (R Z5001 u27 27) u91 91)⟩⟩,⟨⟨⟨(R u72 Z185 72),(R (R Z5198 u84 84) u96 96),(R u72 Z185 72),(R u72 Z185 72)⟩,⟨(R u87 Z1612 87),Z6664,(R u87 Z1612 87),(R u87 Z1612 87)⟩,(R u113 Z2515 113),Z3639⟩,⟨⟨(R (R u74 Z508 74) u78 78),(R (R (R Z5431 u27 27) u86 86) u91 91),(R (R u74 Z508 74) u78 78),(R (R u74 Z508 74) u78 78)⟩,⟨(R u45 Z1904 45),(R Z6962 u30 30),(R u45 Z1904 45),(R u45 Z1904 45)⟩,Z2734,Z3879⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R (R Z5703 u27 27) u91 91) u120 120),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u72 Z2093 72),(R (R Z7364 u16 16) u30 30),(R u72 Z2093 72),(R u72 Z2093 72)⟩,(R u107 Z3037 107),(R (R (R Z4500 u27 27) u91 91) u120 120)⟩,⟨⟨Z1290,Z6140,Z1290,Z1290⟩,⟨(R u109 Z2315 109),(R Z7597 u30 30),(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3324,Z5029⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z5087 u78 78) u84 84),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u74 Z1345 74),Z6326,(R u74 Z1345 74),(R u74 Z1345 74)⟩,⟨(R u45 Z2335 45),(R Z7737 u30 30),(R u45 Z2335 45),(R u45 Z2335 45)⟩,Z3452⟩,⟨⟨(R (R Z298 u78 78) u86 86),(R (R Z5256 u27 27) u91 91),(R (R Z298 u78 78) u86 86),(R (R Z298 u78 78) u86 86)⟩,⟨Z1753,(R Z6784 u30 30),Z1753,Z1753⟩,(R u113 Z2555 113),Z3716⟩,⟨⟨(R u74 Z592 74),(R (R Z5596 u27 27) u91 91),(R u74 Z592 74),(R u74 Z592 74)⟩,⟨Z1985,Z7032,Z1985,Z1985⟩,(R u87 Z2828 87),(R (R Z4132 u78 78) u86 86)⟩,⟨⟨(R (R Z958 u23 23) u27 27),(R Z5767 u96 96),(R (R Z958 u23 23) u27 27),(R (R Z958 u23 23) u27 27)⟩,⟨(R u43 Z2222 43),Z7418,(R u43 Z2222 43),(R u43 Z2222 43)⟩,(R u109 Z3137 109),Z4692⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R (R Z5133 u27 27) u78 78) u91 91),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1477,Z6418,Z1477,Z1477⟩,(R u109 (R u107 Z2409 107) 109),Z3500⟩,⟨⟨(R u87 Z343 87),Z5280,(R u87 Z343 87),(R u87 Z343 87)⟩,⟨(R u107 Z1815 107),(R Z6852 u30 30),(R u107 Z1815 107),(R u107 Z1815 107)⟩,(R u113 Z2617 113),Z3769⟩,⟨⟨(R u109 Z663 109),(R (R (R Z5665 u27 27) u91 91) u96 96),(R u109 Z663 109),(R u109 Z663 109)⟩,⟨Z2021,(R Z7300 u16 16),Z2021,Z2021⟩,(R u49 Z2902 49),Z4226⟩,⟨⟨(R Z1065 u23 23),Z5856,(R Z1065 u23 23),(R Z1065 u23 23)⟩,⟨(R u107 Z2239 107),(R Z7454 u30 30),(R u107 Z2239 107),(R u107 Z2239 107)⟩,(R u128 Z3186 128),(R Z4958 u86 86)⟩⟩,⟨⟨⟨Z141,(R (R Z5168 u78 78) u120 120),Z141,Z141⟩,⟨Z1518,Z6540,Z1518,Z1518⟩,(R u49 Z2493 49),Z3613⟩,⟨⟨(R u74 (R u65 Z440 65) 74),(R (R (R Z5362 u27 27) u84 84) u91 91),(R u74 (R u65 Z440 65) 74),(R u74 (R u65 Z440 65) 74)⟩,⟨Z1875,Z6935,Z1875,Z1875⟩,(R u49 Z2694 49),Z3842⟩,⟨⟨Z772,(R (R Z5687 u27 27) u91 91),Z772,Z772⟩,⟨Z2066,(R Z7328 u16 16),Z2066,Z2066⟩,(R u124 Z2984 124),(R (R (R Z4476 u27 27) u91 91) u96 96)⟩,⟨⟨(R u88 (R u87 Z1180 87) 88),Z6064,(R u88 (R u87 Z1180 87) 88),(R u88 (R u87 Z1180 87) 88)⟩,⟨(R u124 (R u107 Z2276 107) 124),Z7512,(R u124 (R u107 Z2276 107) 124),(R u124 (R u107 Z2276 107) 124)⟩,(R Z3236 u64 64),Z5005⟩⟩,⟨⟨⟨(R u1 Z205 1),(R (R (R Z5210 u27 27) u86 86) u91 91),(R u1 Z205 1),(R u1 Z205 1)⟩,⟨(R (R Z1621 u91 91) u96 96),Z6718,(R (R Z1621 u91 91) u96 96),(R (R Z1621 u91 91) u96 96)⟩,(R u113 Z2521 113),Z3654⟩,⟨⟨Z512,(R (R (R Z5446 u27 27) u86 86) u91 91),Z512,Z512⟩,⟨(R u109 Z1931 109),Z6969,(R u109 Z1931 109),(R u109 Z1931 109)⟩,Z2748,Z3884⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z5711 u96 96),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u109 (R u107 Z2139 107) 109),(R (R Z7368 u16 16) u30 30),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,(R u124 Z3087 124),Z4536⟩,⟨⟨(R Z1304 u91 91),(R Z6244 u16 16),(R Z1304 u91 91),(R Z1304 u91 91)⟩,⟨(R u109 Z2319 109),(R Z7601 u30 30),(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3337,Z5042⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R (R Z5061 u27 27) u78 78) u91 91),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1311,(R Z6280 u16 16),Z1311,Z1311⟩,⟨(R u109 Z2324 109),(R Z7688 u30 30),(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3359⟩,⟨⟨(R u65 Z232 65),Z5238,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R (R (R (R Z1651 u16 16) u24 24) u30 30) u64 64),(R Z6739 u30 30),(R (R (R (R Z1651 u16 16) u24 24) u30 30) u64 64),(R (R (R (R Z1651 u16 16) u24 24) u30 30) u64 64)⟩,(R u49 Z2528 49),Z3677⟩,⟨⟨(R u107 Z542 107),(R (R (R Z5452 u27 27) u86 86) u91 91),(R u107 Z542 107),(R u107 Z542 107)⟩,⟨Z1956,Z6995,Z1956,Z1956⟩,Z2768,(R Z4062 u86 86)⟩,⟨⟨Z899,Z5746,Z899,Z899⟩,⟨(R Z2178 u10 10),(R Z7393 u16 16),(R Z2178 u10 10),(R Z2178 u10 10)⟩,(R u128 (R u124 Z3096 124) 128),(R Z4554 u96 96)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R (R Z5115 u27 27) u78 78) u91 91),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u74 Z1352 74),Z6342,(R u74 Z1352 74),(R u74 Z1352 74)⟩,⟨(R u109 Z2356 109),(R Z7773 u30 30),(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3460⟩,⟨⟨(R u72 Z328 72),Z5266,(R u72 Z328 72),(R u72 Z328 72)⟩,⟨Z1769,(R Z6797 u30 30),Z1769,Z1769⟩,(R u49 Z2576 49),Z3741⟩,⟨⟨(R u74 Z605 74),(R (R (R Z5653 u27 27) u91 91) u96 96),(R u74 Z605 74),(R u74 Z605 74)⟩,⟨Z1990,Z7078,Z1990,Z1990⟩,(R Z2834 u120 120),(R Z4158 u78 78)⟩,⟨⟨Z991,(R Z5778 u96 96),Z991,Z991⟩,⟨(R u107 Z2227 107),(R Z7435 u30 30),(R u107 Z2227 107),(R u107 Z2227 107)⟩,(R u109 Z3147 109),Z4732⟩⟩,⟨⟨⟨(R u74 (R u65 Z69 65) 74),(R (R Z5149 u78 78) u96 96),(R u74 (R u65 Z69 65) 74),(R u74 (R u65 Z69 65) 74)⟩,⟨Z1494,Z6436,Z1494,Z1494⟩,(R Z2456 u64 64),Z3517⟩,⟨⟨(R u88 (R u72 Z389 72) 88),(R (R (R (R Z5315 u27 27) u84 84) u86 86) u91 91),(R u88 (R u72 Z389 72) 88),(R u88 (R u72 Z389 72) 88)⟩,⟨Z1837,Z6870,Z1837,Z1837⟩,(R Z2650 u60 60),Z3799⟩,⟨⟨(R (R (R Z694 u10 10) u16 16) u30 30),(R (R (R Z5671 u27 27) u91 91) u96 96),(R (R (R Z694 u10 10) u16 16) u30 30),(R (R (R Z694 u10 10) u16 16) u30 30)⟩,⟨Z2047,(R Z7305 u16 16),Z2047,Z2047⟩,Z2953,(R (R (R Z4324 u27 27) u86 86) u91 91)⟩,⟨⟨Z1101,Z5978,Z1101,Z1101⟩,⟨(R u43 Z2246 43),(R Z7459 u30 30),(R u43 Z2246 43),(R u43 Z2246 43)⟩,(R u128 Z3197 128),(R (R Z4993 u27 27) u91 91)⟩⟩,⟨⟨⟨(R Z164 u8 8),(R Z5181 u78 78),(R Z164 u8 8),(R Z164 u8 8)⟩,⟨(R (R (R Z1569 u78 78) u86 86) u96 96),(R Z6572 u30 30),(R (R (R Z1569 u78 78) u86 86) u96 96),(R (R (R Z1569 u78 78) u86 86) u96 96)⟩,(R u113 Z2507 113),Z3618⟩,⟨⟨(R u74 Z495 74),(R (R Z5377 u84 84) u96 96),(R u74 Z495 74),(R u74 Z495 74)⟩,⟨Z1885,Z6941,Z1885,Z1885⟩,(R u113 Z2714 113),Z3866⟩,⟨⟨(R u72 Z808 72),(R (R Z5693 u27 27) u91 91),(R u72 Z808 72),(R u72 Z808 72)⟩,⟨(R u72 Z2079 72),(R Z7349 u16 16),(R u72 Z2079 72),(R u72 Z2079 72)⟩,Z2991,(R (R Z4493 u27 27) u91 91)⟩,⟨⟨(R u87 Z1188 87),(R Z6108 u16 16),(R u87 Z1188 87),(R u87 Z1188 87)⟩,⟨(R u45 Z2301 45),(R Z7535 u30 30),(R u45 Z2301 45),(R u45 Z2301 45)⟩,(R u128 (R u124 Z3291 124) 128),(R Z5013 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z5071 u78 78),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1335,Z6306,Z1335,Z1335⟩,⟨(R u109 Z2328 109),Z7716,(R u109 Z2328 109),(R u109 Z2328 109)⟩,Z3385⟩,⟨⟨Z247,(R (R (R Z5248 u27 27) u91 91) u96 96),Z247,Z247⟩,⟨(R u113 (R u65 Z1714 65) 113),(R (R Z6770 u16 16) u30 30),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,(R u49 Z2532 49),Z3684⟩,⟨⟨(R u107 Z556 107),(R (R Z5499 u86 86) u120 120),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1967,(R Z7002 u30 30),Z1967,Z1967⟩,(R (R Z2784 u86 86) u120 120),Z4079⟩,⟨⟨Z908,(R Z5756 u96 96),Z908,Z908⟩,⟨(R u43 Z2210 43),(R Z7402 u30 30),(R u43 Z2210 43),(R u43 Z2210 43)⟩,Z3105,(R Z4582 u96 96)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z5126 u78 78),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1424,(R Z6368 u30 30),Z1424,Z1424⟩,⟨(R u109 Z2361 109),(R Z7778 u30 30),(R u109 Z2361 109),(R u109 Z2361 109)⟩,Z3488⟩,⟨⟨(R u87 (R u72 Z332 72) 87),(R Z5270 u96 96),(R u87 (R u72 Z332 72) 87),(R u87 (R u72 Z332 72) 87)⟩,⟨Z1778,Z6833,Z1778,Z1778⟩,(R u49 Z2586 49),Z3760⟩,⟨⟨(R u45 Z625 45),(R (R Z5657 u27 27) u91 91),(R u45 Z625 45),(R u45 Z625 45)⟩,⟨Z1994,(R Z7141 u30 30),Z1994,Z1994⟩,Z2852,(R (R Z4176 u78 78) u120 120)⟩,⟨⟨Z998,(R (R Z5785 u96 96) u120 120),Z998,Z998⟩,⟨(R u107 Z2232 107),(R Z7444 u30 30),(R u107 Z2232 107),(R u107 Z2232 107)⟩,Z3158,Z4929⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z5158 u78 78),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1498,Z6494,Z1498,Z1498⟩,(R (R Z2460 u16 16) u64 64),Z3528⟩,⟨⟨(R u88 (R u72 Z396 72) 88),(R (R (R Z5354 u27 27) u84 84) u91 91),(R u88 (R u72 Z396 72) 88),(R u88 (R u72 Z396 72) 88)⟩,⟨Z1856,(R Z6917 u16 16),Z1856,Z1856⟩,(R Z2654 u60 60),Z3823⟩,⟨⟨Z724,(R (R Z5678 u27 27) u91 91),Z724,Z724⟩,⟨Z2051,(R Z7315 u16 16),Z2051,Z2051⟩,(R Z2968 u60 60),(R Z4364 u86 86)⟩,⟨⟨(R (R Z1117 u24 24) u30 30),Z6006,(R (R Z1117 u24 24) u30 30),(R (R Z1117 u24 24) u30 30)⟩,⟨(R u107 Z2269 107),Z7477,(R u107 Z2269 107),(R u107 Z2269 107)⟩,Z3202,(R (R Z4997 u27 27) u91 91)⟩⟩,⟨⟨⟨(R u72 Z174 72),(R Z5192 u78 78),(R u72 Z174 72),(R u72 Z174 72)⟩,⟨Z1576,(R Z6592 u30 30),Z1576,Z1576⟩,(R u113 Z2512 113),Z3633⟩,⟨⟨(R u74 Z505 74),(R (R Z5408 u84 84) u120 120),(R u74 Z505 74),(R u74 Z505 74)⟩,⟨Z1889,(R Z6950 u30 30),Z1889,Z1889⟩,(R u113 Z2725 113),Z3875⟩,⟨⟨(R (R Z826 u78 78) u96 96),(R (R (R Z5698 u27 27) u91 91) u120 120),(R (R Z826 u78 78) u96 96),(R (R Z826 u78 78) u96 96)⟩,⟨Z2086,(R Z7360 u16 16),Z2086,Z2086⟩,(R u124 (R u107 Z3028 107) 124),(R (R (R Z4497 u27 27) u91 91) u120 120)⟩,⟨⟨Z1279,Z6120,Z1279,Z1279⟩,⟨(R u45 Z2312 45),(R Z7588 u30 30),(R u45 Z2312 45),(R u45 Z2312 45)⟩,Z3317,(R Z5019 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z5081 u78 78) u84 84),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1342,(R Z6314 u30 30),Z1342,Z1342⟩,⟨(R u45 Z2332 45),(R Z7733 u30 30),(R u45 Z2332 45),(R u45 Z2332 45)⟩,Z3434⟩,⟨⟨(R Z270 u8 8),(R (R Z5252 u27 27) u91 91),(R Z270 u8 8),(R Z270 u8 8)⟩,⟨Z1742,Z6780,Z1742,Z1742⟩,(R u113 Z2552 113),Z3708⟩,⟨⟨(R (R Z587 u10 10) u16 16),(R (R Z5590 u27 27) u91 91),(R (R Z587 u10 10) u16 16),(R (R Z587 u10 10) u16 16)⟩,⟨Z1976,(R Z7006 u30 30),Z1976,Z1976⟩,Z2795,(R Z4108 u120 120)⟩,⟨⟨(R Z933 u84 84),(R Z5763 u96 96),(R Z933 u84 84),(R Z933 u84 84)⟩,⟨(R u43 Z2217 43),Z7413,(R u43 Z2217 43),(R u43 Z2217 43)⟩,(R u45 Z3119 45),Z4644⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R (R Z5130 u27 27) u78 78) u91 91),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u124 Z1455 124),Z6412,(R u124 Z1455 124),(R u124 Z1455 124)⟩,⟨(R u45 (R u43 Z2393 43) 45),(R Z7787 u30 30),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,Z3495⟩,⟨⟨(R u87 (R u72 Z336 72) 87),(R Z5276 u96 96),(R u87 (R u72 Z336 72) 87),(R u87 (R u72 Z336 72) 87)⟩,⟨Z1782,(R Z6849 u30 30),Z1782,Z1782⟩,(R u113 Z2604 113),Z3764⟩,⟨⟨(R u109 Z657 109),(R (R Z5662 u27 27) u91 91),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z2017,(R Z7297 u16 16),Z2017,Z2017⟩,(R (R Z2865 u24 24) u64 64),(R (R Z4208 u27 27) u91 91)⟩,⟨⟨Z1005,Z5837,Z1005,Z1005⟩,⟨(R u107 Z2236 107),Z7450,(R u107 Z2236 107),(R u107 Z2236 107)⟩,(R (R Z3182 u30 30) u64 64),(R (R (R Z4940 u27 27) u84 84) u91 91)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z5165 u78 78),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1515,Z6526,Z1515,Z1515⟩,(R u128 Z2481 128),Z3557⟩,⟨⟨Z406,(R (R (R Z5358 u27 27) u84 84) u91 91),Z406,Z406⟩,⟨Z1863,(R Z6927 u16 16),Z1863,Z1863⟩,(R u49 Z2682 49),Z3829⟩,⟨⟨(R Z749 u16 16),(R (R (R Z5683 u27 27) u91 91) u120 120),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z2057,(R Z7325 u16 16),Z2057,Z2057⟩,(R u124 Z2975 124),(R (R Z4471 u27 27) u91 91)⟩,⟨⟨(R u88 (R u87 Z1177 87) 88),Z6044,(R u88 (R u87 Z1177 87) 88),(R u88 (R u87 Z1177 87) 88)⟩,⟨(R u107 Z2273 107),Z7484,(R u107 Z2273 107),(R u107 Z2273 107)⟩,(R Z3232 u64 64),(R Z5002 u96 96)⟩⟩,⟨⟨⟨(R Z191 u84 84),(R Z5199 u84 84),(R Z191 u84 84),(R Z191 u84 84)⟩,⟨(R u87 Z1613 87),Z6696,(R u87 Z1613 87),(R u87 Z1613 87)⟩,(R u113 Z2516 113),Z3641⟩,⟨⟨(R u74 Z509 74),(R (R (R Z5443 u27 27) u86 86) u91 91),(R u74 Z509 74),(R u74 Z509 74)⟩,⟨(R u109 Z1918 109),Z6965,(R u109 Z1918 109),(R u109 Z1918 109)⟩,Z2736,Z3880⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R (R Z5704 u27 27) u91 91) u120 120),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R Z2096 u120 120),(R (R Z7365 u16 16) u30 30),(R Z2096 u120 120),(R Z2096 u120 120)⟩,(R u107 Z3042 107),(R (R Z4508 u27 27) u91 91)⟩,⟨⟨Z1299,(R Z6234 u16 16),Z1299,Z1299⟩,⟨(R u109 Z2316 109),(R Z7598 u30 30),(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3325,(R Z5032 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R (R (R Z5090 u27 27) u78 78) u86 86) u91 91),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1346,Z6328,Z1346,Z1346⟩,⟨(R u45 Z2336 45),(R Z7739 u30 30),(R u45 Z2336 45),(R u45 Z2336 45)⟩,Z3454⟩,⟨⟨Z300,(R (R Z5257 u27 27) u91 91),Z300,Z300⟩,⟨Z1754,Z6786,Z1754,Z1754⟩,(R u113 Z2556 113),Z3719⟩,⟨⟨(R u74 Z593 74),(R (R Z5597 u27 27) u91 91),(R u74 Z593 74),(R u74 Z593 74)⟩,⟨Z1986,(R Z7053 u16 16),Z1986,Z1986⟩,(R u87 Z2829 87),(R (R (R Z4142 u27 27) u78 78) u91 91)⟩,⟨⟨(R Z959 u23 23),(R Z5769 u96 96),(R Z959 u23 23),(R Z959 u23 23)⟩,⟨(R u43 Z2223 43),Z7419,(R u43 Z2223 43),(R u43 Z2223 43)⟩,(R u109 Z3139 109),Z4702⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R (R (R Z5134 u27 27) u78 78) u91 91) u120 120),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z1489 u30 30),Z6422,(R Z1489 u30 30),(R Z1489 u30 30)⟩,(R u109 (R u107 Z2419 107) 109),Z3501⟩,⟨⟨(R u87 Z346 87),Z5285,(R u87 Z346 87),(R u87 Z346 87)⟩,⟨(R u107 Z1818 107),(R Z6853 u30 30),(R u107 Z1818 107),(R u107 Z1818 107)⟩,Z2626,Z3773⟩,⟨⟨(R u109 Z664 109),(R (R (R Z5666 u27 27) u91 91) u96 96),(R u109 Z664 109),(R u109 Z664 109)⟩,⟨Z2034,(R Z7301 u16 16),Z2034,Z2034⟩,(R u113 Z2928 113),(R (R (R Z4266 u27 27) u84 84) u91 91)⟩,⟨⟨(R Z1068 u23 23),(R Z5864 u120 120),(R Z1068 u23 23),(R Z1068 u23 23)⟩,⟨(R u107 Z2240 107),(R Z7455 u30 30),(R u107 Z2240 107),(R u107 Z2240 107)⟩,(R u128 Z3188 128),(R Z4959 u86 86)⟩⟩,⟨⟨⟨Z150,(R Z5170 u78 78),Z150,Z150⟩,⟨Z1552,Z6554,Z1552,Z1552⟩,(R u49 Z2495 49),Z3614⟩,⟨⟨(R u65 Z446 65),(R (R Z5363 u84 84) u96 96),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1877,Z6936,Z1877,Z1877⟩,(R u49 Z2700 49),Z3843⟩,⟨⟨Z773,(R (R Z5688 u27 27) u91 91),Z773,Z773⟩,⟨(R Z2071 u8 8),(R Z7329 u16 16),(R Z2071 u8 8),(R Z2071 u8 8)⟩,(R u124 Z2985 124),(R (R Z4484 u27 27) u91 91)⟩,⟨⟨(R u88 (R u87 Z1181 87) 88),(R Z6066 u30 30),(R u88 (R u87 Z1181 87) 88),(R u88 (R u87 Z1181 87) 88)⟩,⟨(R u107 Z2277 107),(R Z7522 u30 30),(R u107 Z2277 107),(R u107 Z2277 107)⟩,(R u128 Z3239 128),(R Z5008 u120 120)⟩⟩,⟨⟨⟨(R u1 Z206 1),(R Z5211 u86 86),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R (R (R Z1647 u24 24) u30 30) u64 64),(R Z6722 u30 30),(R (R (R Z1647 u24 24) u30 30) u64 64),(R (R (R Z1647 u24 24) u30 30) u64 64)⟩,Z2522,Z3658⟩,⟨⟨(R u43 Z516 43),(R (R (R Z5447 u27 27) u86 86) u91 91),(R u43 Z516 43),(R u43 Z516 43)⟩,⟨Z1939,Z6982,Z1939,Z1939⟩,Z2749,Z3885⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z5712 u96 96),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u109 (R u107 Z2140 107) 109),(R Z7377 u16 16),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,(R u128 (R u124 Z3089 124) 128),(R Z4540 u120 120)⟩,⟨⟨Z1305,(R (R Z6257 u16 16) u30 30),Z1305,Z1305⟩,⟨(R u109 Z2320 109),(R Z7602 u30 30),(R u109 Z2320 109),(R u109 Z2320 109)⟩,Z3351,Z5050⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z5064 u78 78),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1316,(R Z6284 u16 16),Z1316,Z1316⟩,⟨(R u109 Z2325 109),Z7693,(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3373⟩,⟨⟨(R u65 Z237 65),Z5239,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1678,Z6742,Z1678,Z1678⟩,(R u49 Z2529 49),Z3680⟩,⟨⟨(R u107 Z545 107),(R (R (R Z5453 u27 27) u86 86) u91 91),(R u107 Z545 107),(R u107 Z545 107)⟩,⟨Z1959,Z6997,Z1959,Z1959⟩,Z2777,(R (R Z4074 u27 27) u91 91)⟩,⟨⟨Z904,(R Z5753 u96 96),Z904,Z904⟩,⟨(R u74 Z2196 74),Z7398,(R u74 Z2196 74),(R u74 Z2196 74)⟩,(R u128 (R u124 Z3097 124) 128),(R Z4558 u96 96)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z5119 u78 78),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u74 Z1353 74),Z6344,(R u74 Z1353 74),(R u74 Z1353 74)⟩,⟨(R u109 Z2357 109),(R Z7774 u30 30),(R u109 Z2357 109),(R u109 Z2357 109)⟩,Z3462⟩,⟨⟨(R u87 (R u72 Z329 72) 87),Z5267,(R u87 (R u72 Z329 72) 87),(R u87 (R u72 Z329 72) 87)⟩,⟨Z1770,Z6800,Z1770,Z1770⟩,(R u49 Z2577 49),Z3756⟩,⟨⟨Z616,(R (R Z5654 u27 27) u91 91),Z616,Z616⟩,⟨Z1991,Z7080,Z1991,Z1991⟩,Z2841,(R Z4166 u78 78)⟩,⟨⟨Z992,(R (R Z5779 u96 96) u120 120),Z992,Z992⟩,⟨(R u107 Z2228 107),Z7438,(R u107 Z2228 107),(R u107 Z2228 107)⟩,(R u109 Z3150 109),(R (R (R Z4909 u27 27) u78 78) u91 91)⟩⟩,⟨⟨⟨(R u74 (R u65 Z70 65) 74),(R (R Z5151 u78 78) u96 96),(R u74 (R u65 Z70 65) 74),(R u74 (R u65 Z70 65) 74)⟩,⟨Z1495,Z6438,Z1495,Z1495⟩,(R Z2457 u16 16),Z3521⟩,⟨⟨(R u88 (R u72 Z391 72) 88),(R (R (R Z5340 u27 27) u84 84) u91 91),(R u88 (R u72 Z391 72) 88),(R u88 (R u72 Z391 72) 88)⟩,⟨Z1849,Z6871,Z1849,Z1849⟩,Z2651,Z3800⟩,⟨⟨(R (R Z695 u16 16) u30 30),(R (R Z5673 u27 27) u91 91),(R (R Z695 u16 16) u30 30),(R (R Z695 u16 16) u30 30)⟩,⟨Z2048,(R Z7307 u16 16),Z2048,Z2048⟩,Z2963,(R Z4340 u86 86)⟩,⟨⟨Z1102,(R Z5994 u30 30),Z1102,Z1102⟩,⟨(R u43 Z2247 43),Z7470,(R u43 Z2247 43),(R u43 Z2247 43)⟩,(R u128 Z3198 128),(R (R Z4994 u27 27) u91 91)⟩⟩,⟨⟨⟨(R Z166 u8 8),(R Z5182 u78 78),(R Z166 u8 8),(R Z166 u8 8)⟩,⟨(R (R (R Z1571 u78 78) u86 86) u96 96),(R Z6576 u30 30),(R (R (R Z1571 u78 78) u86 86) u96 96),(R (R (R Z1571 u78 78) u86 86) u96 96)⟩,(R u113 Z2508 113),Z3619⟩,⟨⟨(R u74 Z499 74),(R (R (R Z5378 u84 84) u96 96) u120 120),(R u74 Z499 74),(R u74 Z499 74)⟩,⟨Z1886,Z6942,Z1886,Z1886⟩,(R u113 Z2718 113),Z3868⟩,⟨⟨Z810,(R (R (R Z5694 u27 27) u91 91) u120 120),Z810,Z810⟩,⟨Z2080,(R (R Z7353 u16 16) u30 30),Z2080,Z2080⟩,Z2999,(R (R Z4494 u27 27) u91 91)⟩,⟨⟨(R u87 Z1200 87),Z6112,(R u87 Z1200 87),(R u87 Z1200 87)⟩,⟨(R u45 Z2309 45),Z7578,(R u45 Z2309 45),(R u45 Z2309 45)⟩,(R u128 (R u124 Z3296 124) 128),(R Z5014 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R (R (R Z5076 u27 27) u78 78) u84 84) u91 91),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u74 Z1336 74),Z6308,(R u74 Z1336 74),(R u74 Z1336 74)⟩,⟨Z2329,Z7721,Z2329,Z2329⟩,Z3388⟩,⟨⟨Z255,(R (R Z5249 u27 27) u91 91),Z255,Z255⟩,⟨(R u113 (R u65 Z1720 65) 113),(R Z6773 u16 16),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,(R u113 Z2549 113),Z3686⟩,⟨⟨(R Z559 u91 91),(R (R Z5587 u27 27) u91 91),(R Z559 u91 91),(R Z559 u91 91)⟩,⟨Z1968,(R Z7003 u30 30),Z1968,Z1968⟩,(R (R Z2786 u86 86) u120 120),Z4092⟩,⟨⟨(R (R Z930 u84 84) u86 86),(R (R Z5757 u96 96) u120 120),(R (R Z930 u84 84) u86 86),(R (R Z930 u84 84) u86 86)⟩,⟨(R u43 Z2212 43),Z7407,(R u43 Z2212 43),(R u43 Z2212 43)⟩,(R u45 Z3108 45),Z4616⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R (R Z5127 u27 27) u78 78) u91 91),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1425,Z6372,Z1425,Z1425⟩,⟨(R u109 Z2363 109),(R Z7782 u30 30),(R u109 Z2363 109),(R u109 Z2363 109)⟩,Z3489⟩,⟨⟨(R u72 Z333 72),(R Z5271 u96 96),(R u72 Z333 72),(R u72 Z333 72)⟩,⟨Z1779,Z6837,Z1779,Z1779⟩,(R u49 Z2588 49),Z3761⟩,⟨⟨(R u45 Z627 45),(R (R Z5658 u27 27) u91 91),(R u45 Z627 45),(R u45 Z627 45)⟩,⟨Z1995,(R Z7293 u16 16),Z1995,Z1995⟩,(R Z2861 u64 64),(R Z4184 u78 78)⟩,⟨⟨Z999,Z5789,Z999,Z999⟩,⟨(R u107 Z2233 107),Z7446,(R u107 Z2233 107),(R u107 Z2233 107)⟩,(R Z3179 u64 64),Z4930⟩⟩,⟨⟨⟨(R u1 Z99 1),(R Z5160 u78 78),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1500,Z6496,Z1500,Z1500⟩,(R u128 Z2475 128),Z3531⟩,⟨⟨(R u88 (R u72 Z398 72) 88),(R (R (R Z5355 u27 27) u84 84) u91 91),(R u88 (R u72 Z398 72) 88),(R u88 (R u72 Z398 72) 88)⟩,⟨Z1858,(R Z6919 u16 16),Z1858,Z1858⟩,(R u124 Z2662 124),Z3825⟩,⟨⟨(R Z746 u16 16),(R (R Z5679 u27 27) u91 91),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z2052,(R Z7321 u16 16),Z2052,Z2052⟩,(R Z2970 u60 60),(R (R Z4422 u27 27) u91 91)⟩,⟨⟨(R (R Z1121 u24 24) u30 30),Z6008,(R (R Z1121 u24 24) u30 30),(R (R Z1121 u24 24) u30 30)⟩,⟨(R u107 Z2270 107),Z7479,(R u107 Z2270 107),(R u107 Z2270 107)⟩,Z3204,(R (R (R Z4998 u27 27) u91 91) u120 120)⟩⟩,⟨⟨⟨(R u72 Z178 72),(R (R (R Z5196 u27 27) u84 84) u91 91),(R u72 Z178 72),(R u72 Z178 72)⟩,⟨Z1582,(R Z6596 u30 30),Z1582,Z1582⟩,(R u113 Z2513 113),Z3635⟩,⟨⟨(R (R u74 Z506 74) u78 78),(R Z5410 u84 84),(R (R u74 Z506 74) u78 78),(R (R u74 Z506 74) u78 78)⟩,⟨Z1890,Z6960,Z1890,Z1890⟩,(R u113 Z2726 113),Z3876⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z5700 u27 27) u91 91),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u72 Z2088 72),(R (R Z7362 u16 16) u30 30),(R u72 Z2088 72),(R u72 Z2088 72)⟩,(R u124 (R u107 Z3031 107) 124),(R (R (R Z4498 u27 27) u91 91) u120 120)⟩,⟨⟨Z1286,Z6132,Z1286,Z1286⟩,⟨(R u109 Z2313 109),Z7593,(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3321,(R Z5020 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R (R Z5084 u78 78) u84 84) u120 120),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u74 Z1343 74),(R Z6316 u30 30),(R u74 Z1343 74),(R u74 Z1343 74)⟩,⟨(R u45 Z2333 45),(R Z7734 u30 30),(R u45 Z2333 45),(R u45 Z2333 45)⟩,Z3437⟩,⟨⟨(R u72 Z277 72),(R (R Z5253 u27 27) u91 91),(R u72 Z277 72),(R u72 Z277 72)⟩,⟨Z1746,Z6782,Z1746,Z1746⟩,(R u113 Z2553 113),Z3710⟩,⟨⟨(R (R Z588 u10 10) u16 16),(R (R Z5593 u27 27) u91 91),(R (R Z588 u10 10) u16 16),(R (R Z588 u10 10) u16 16)⟩,⟨Z1979,Z7023,Z1979,Z1979⟩,Z2804,Z4116⟩,⟨⟨(R Z934 u86 86),(R (R Z5764 u96 96) u120 120),(R Z934 u86 86),(R Z934 u86 86)⟩,⟨(R u43 Z2218 43),(R Z7414 u30 30),(R u43 Z2218 43),(R u43 Z2218 43)⟩,(R u45 Z3121 45),Z4676⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R (R Z5131 u27 27) u78 78) u91 91),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R (R (R Z1460 u84 84) u91 91) u96 96),(R Z6414 u30 30),(R (R (R Z1460 u84 84) u91 91) u96 96),(R (R (R Z1460 u84 84) u91 91) u96 96)⟩,⟨(R u45 (R u43 Z2394 43) 45),(R Z7788 u30 30),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,Z3496⟩,⟨⟨(R u87 Z340 87),Z5277,(R u87 Z340 87),(R u87 Z340 87)⟩,⟨(R u43 Z1789 43),(R Z6850 u30 30),(R u43 Z1789 43),(R u43 Z1789 43)⟩,(R u113 Z2605 113),Z3765⟩,⟨⟨(R u109 Z659 109),(R (R (R Z5663 u27 27) u91 91) u96 96),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z2018,(R (R Z7298 u16 16) u30 30),Z2018,Z2018⟩,(R (R Z2866 u24 24) u64 64),(R Z4214 u96 96)⟩,⟨⟨Z1009,Z5845,Z1009,Z1009⟩,⟨(R u107 Z2237 107),Z7451,(R u107 Z2237 107),(R u107 Z2237 107)⟩,(R (R Z3184 u30 30) u64 64),(R (R Z4942 u84 84) u96 96)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z5166 u78 78),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1516,Z6528,Z1516,Z1516⟩,Z2483,Z3559⟩,⟨⟨(R u74 (R u65 Z434 65) 74),(R (R (R (R Z5359 u27 27) u84 84) u91 91) u120 120),(R u74 (R u65 Z434 65) 74),(R u74 (R u65 Z434 65) 74)⟩,⟨Z1866,(R Z6928 u16 16),Z1866,Z1866⟩,(R u49 Z2688 49),Z3830⟩,⟨⟨Z750,(R (R Z5685 u27 27) u91 91),Z750,Z750⟩,⟨Z2061,(R Z7326 u16 16),Z2061,Z2061⟩,(R u124 Z2976 124),(R (R Z4472 u27 27) u91 91)⟩,⟨⟨(R u88 (R u87 Z1178 87) 88),Z6050,(R u88 (R u87 Z1178 87) 88),(R u88 (R u87 Z1178 87) 88)⟩,⟨(R u124 (R u107 Z2274 107) 124),Z7486,(R u124 (R u107 Z2274 107) 124),(R u124 (R u107 Z2274 107) 124)⟩,(R Z3234 u64 64),Z5003⟩⟩,⟨⟨⟨(R u1 Z195 1),(R Z5200 u84 84),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1614,(R Z6715 u16 16),Z1614,Z1614⟩,(R u113 Z2517 113),Z3652⟩,⟨⟨(R (R u74 Z510 74) u78 78),(R (R (R (R Z5444 u27 27) u86 86) u91 91) u96 96),(R (R u74 Z510 74) u78 78),(R (R u74 Z510 74) u78 78)⟩,⟨(R u109 Z1924 109),Z6966,(R u109 Z1924 109),(R u109 Z1924 109)⟩,Z2738,Z3881⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z5707 u27 27) u91 91),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u45 (R u43 Z2103 43) 45),(R (R Z7366 u16 16) u30 30),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,(R u128 (R u124 Z3083 124) 128),(R (R Z4512 u27 27) u91 91)⟩,⟨⟨(R Z1301 u91 91),(R Z6236 u16 16),(R Z1301 u91 91),(R Z1301 u91 91)⟩,⟨(R u109 Z2317 109),(R Z7599 u30 30),(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3327,Z5034⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z5094 u78 78) u86 86),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u74 Z1347 74),Z6334,(R u74 Z1347 74),(R u74 Z1347 74)⟩,⟨(R u45 Z2337 45),Z7755,(R u45 Z2337 45),(R u45 Z2337 45)⟩,Z3455⟩,⟨⟨Z315,(R Z5258 u96 96),Z315,Z315⟩,⟨Z1755,Z6787,Z1755,Z1755⟩,(R u113 Z2557 113),Z3733⟩,⟨⟨(R u74 Z594 74),(R Z5604 u120 120),(R u74 Z594 74),(R u74 Z594 74)⟩,⟨Z1987,(R Z7055 u16 16),Z1987,Z1987⟩,(R u87 Z2831 87),(R (R (R Z4144 u27 27) u78 78) u91 91)⟩,⟨⟨(R Z960 u27 27),(R (R Z5770 u96 96) u120 120),(R Z960 u27 27),(R Z960 u27 27)⟩,⟨(R u43 Z2224 43),Z7420,(R u43 Z2224 43),(R u43 Z2224 43)⟩,(R u109 Z3141 109),Z4704⟩⟩,⟨⟨⟨(R u74 (R u65 Z66 65) 74),(R (R (R Z5136 u27 27) u78 78) u91 91),(R u74 (R u65 Z66 65) 74),(R u74 (R u65 Z66 65) 74)⟩,⟨(R Z1490 u30 30),Z6426,(R Z1490 u30 30),(R Z1490 u30 30)⟩,(R u109 (R u107 Z2420 107) 109),Z3503⟩,⟨⟨(R u88 (R u72 Z382 72) 88),Z5293,(R u88 (R u72 Z382 72) 88),(R u88 (R u72 Z382 72) 88)⟩,⟨(R u107 Z1819 107),Z6857,(R u107 Z1819 107),(R u107 Z1819 107)⟩,Z2628,Z3774⟩,⟨⟨(R Z665 u78 78),(R (R (R Z5667 u27 27) u91 91) u96 96),(R Z665 u78 78),(R Z665 u78 78)⟩,⟨Z2043,(R Z7302 u16 16),Z2043,Z2043⟩,Z2942,(R (R (R Z4268 u27 27) u84 84) u91 91)⟩,⟨⟨(R u87 Z1082 87),(R Z5871 u120 120),(R u87 Z1082 87),(R u87 Z1082 87)⟩,⟨(R u107 Z2241 107),(R Z7456 u30 30),(R u107 Z2241 107),(R u107 Z2241 107)⟩,Z3191,(R (R Z4979 u27 27) u91 91)⟩⟩,⟨⟨⟨Z161,(R Z5171 u78 78),Z161,Z161⟩,⟨(R (R (R Z1566 u78 78) u86 86) u96 96),Z6556,(R (R (R Z1566 u78 78) u86 86) u96 96),(R (R (R Z1566 u78 78) u86 86) u96 96)⟩,(R u49 Z2496 49),Z3615⟩,⟨⟨(R u65 Z449 65),(R Z5368 u84 84),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1879,(R Z6937 u30 30),Z1879,Z1879⟩,(R u113 Z2708 113),Z3847⟩,⟨⟨Z774,(R (R (R Z5689 u27 27) u91 91) u120 120),Z774,Z774⟩,⟨(R Z2072 u8 8),(R Z7330 u16 16),(R Z2072 u8 8),(R Z2072 u8 8)⟩,(R u124 Z2986 124),(R (R Z4488 u27 27) u91 91)⟩,⟨⟨(R u88 (R u87 Z1182 87) 88),(R Z6068 u30 30),(R u88 (R u87 Z1182 87) 88),(R u88 (R u87 Z1182 87) 88)⟩,⟨(R u124 (R u107 Z2278 107) 124),Z7529,(R u124 (R u107 Z2278 107) 124),(R u124 (R u107 Z2278 107) 124)⟩,(R u128 Z3241 128),Z5010⟩⟩,⟨⟨⟨(R u65 Z225 65),(R Z5221 u86 86),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R (R (R Z1648 u16 16) u30 30) u64 64),Z6724,(R (R (R Z1648 u16 16) u30 30) u64 64),(R (R (R Z1648 u16 16) u30 30) u64 64)⟩,(R u49 Z2523 49),Z3671⟩,⟨⟨(R u43 Z519 43),(R (R (R Z5448 u27 27) u86 86) u91 91),(R u43 Z519 43),(R u43 Z519 43)⟩,⟨Z1943,Z6988,Z1943,Z1943⟩,Z2750,Z3886⟩,⟨⟨Z883,(R (R Z5713 u96 96) u120 120),Z883,Z883⟩,⟨(R u109 (R u107 Z2141 107) 109),(R Z7379 u16 16),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,(R u128 (R u124 Z3091 124) 128),Z4548⟩,⟨⟨(R Z1306 u91 91),(R (R Z6260 u16 16) u30 30),(R Z1306 u91 91),(R Z1306 u91 91)⟩,⟨(R u109 Z2321 109),Z7619,(R u109 Z2321 109),(R u109 Z2321 109)⟩,Z3352,(R Z5052 u120 120)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p19728 ok19728)
