import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1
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
private def s30013 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3457353) (lf 57349) (lf 57349)) (node (lf 128105521160329) (lf 109963645616186) (lf 128105521160329) (lf 128105521160329)) (node (lf 8412670172895966150788) (lf 9371954912317672259668) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 6912794663) (lf 91263626346534) (lf 6912794663) (lf 6912794663))) (node (node (lf 900803497552822404) (lf 3359103) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 97318524477583) (lf 8264961083723387158552) (lf 97318524477583) (lf 97318524477583)) (node (lf 14832771277) (lf 1062977069569114216) (lf 14832771277) (lf 14832771277)) (node (lf 1144045712696983758) (lf 882802288551772208) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 1237015) (lf 89620801847326) (lf 1237015) (lf 1237015)) (node (lf 31339772698647) (lf 7527109338470707314718) (lf 31339772698647) (lf 31339772698647)) (node (lf 729111) (lf 6493992582353198022670) (lf 729111) (lf 729111)) (node (lf 113643749955257345633878072) (lf 1062977062656868412) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 3020234789) (lf 105563317338136) (lf 3020234789) (lf 3020234789)) (node (lf 499771) (lf 7084387489496965791790) (lf 499771) (lf 499771)) (node (lf 15101305045) (lf 747687702123823140) (lf 15101305045) (lf 15101305045)) (lf 3547567))) (node (node (node (lf 1335443) (lf 3359063) (lf 1335443) (lf 1335443)) (node (lf 6862972516324592599178) (lf 116561655005256) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 57729259970569) (lf 950352990869733412) (lf 57729259970569) (lf 57729259970569)) (node (lf 7047028777) (lf 8560081977201117233194) (lf 7047028777) (lf 7047028777))) (node (node (lf 11476885643) (lf 13087604776) (lf 11476885643) (lf 11476885643)) (node (lf 4362477615) (lf 900803496411463704) (lf 4362477615) (lf 4362477615)) (node (lf 131405666967695) (lf 6272631650169745866760) (lf 131405666967695) (lf 131405666967695)) (node (lf 7315529777) (lf 1044932977064640562) (lf 7315529777) (lf 7315529777))) (node (node (lf 3825410057) (lf 837769597188259894) (lf 3825410057) (lf 3825410057)) (node (lf 1107986675685277846) (lf 9371864810638310735902) (lf 1107986675685277846) (lf 1107986675685277846)) (node (lf 2023623) (lf 792711603769704462) (lf 2023623) (lf 2023623)) (node (lf 14020102023849557459036) (lf 1099008059235991614) (lf 14020102023849557459036) (lf 14020102023849557459036))) (node (node (lf 100617059360903) (lf 113260301500446) (lf 100617059360903) (lf 100617059360903)) (node (lf 34638576148511) (lf 9371954891426951331886) (lf 34638576148511) (lf 34638576148511)) (node (lf 141302345474257) (lf 8560081973902582349860) (lf 141302345474257) (lf 141302345474257)) (lf 3178789))) (node (node (node (lf 11074183301) (lf 3162467) (lf 11074183301) (lf 11074183301)) (node (lf 97318390292645) (lf 139653010145376) (lf 97318390292645) (lf 97318390292645)) (node (lf 128107132035209) (lf 950357389318963242) (lf 128107132035209) (lf 128107132035209)) (node (lf 16846266603) (lf 936842186350624810) (lf 16846266603) (lf 16846266603))) (node (node (lf 96217938911371) (lf 13422362691) (lf 96217938911371) (lf 96217938911371)) (node (lf 133603213631667) (lf 7084306415907579953182) (lf 133603213631667) (lf 133603213631667)) (node (lf 6510223437) (lf 8560054936911655288840) (lf 6510223437) (lf 6510223437)) (node (lf 7852679253) (lf 1044936275599523896) (lf 7852679253) (lf 7852679253))) (node (node (lf 1302683) (lf 1008908582051905594) (lf 1302683) (lf 1302683)) (node (lf 3825541145) (lf 819747499211669544) (lf 3825541145) (lf 3825541145)) (node (lf 14564368585) (lf 6567779561946705330196) (lf 14564368585) (lf 14564368585)) (lf 9445881521099734106334)) (node (node (lf 57727649128487) (lf 139649252048936) (lf 57727649128487) (lf 57727649128487)) (node (lf 4362592305) (lf 9371900852629469298742) (lf 4362592305) (lf 4362592305)) (node (lf 1892547) (lf 8781478931584518651940) (lf 1892547) (lf 1892547)) (lf 3211569))) (node (node (node (lf 13356032135) (lf 3375481) (lf 13356032135) (lf 13356032135)) (node (lf 26941189316623) (lf 6420241640352802766872) (lf 26941189316623) (lf 26941189316623)) (node (lf 13893197963) (lf 1062965522885083192) (lf 13893197963) (lf 13893197963)) (node (lf 1067481769849749676) (lf 9445795908718429044778) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 12013707411) (lf 17047249022) (lf 12013707411) (lf 12013707411)) (node (lf 4094107685) (lf 7084333437505344225310) (lf 4094107685) (lf 4094107685)) (node (lf 1728659) (lf 1071931485487333384) (lf 1728659) (lf 1728659)) (node (lf 7986896951) (lf 9445795916415010439224) (lf 7986896951) (lf 7986896951))) (node (node (lf 122056462254230) (lf 954875282128011340) (lf 122056462254230) (lf 122056462254230)) (node (lf 34638710399027) (lf 9371900844932887904296) (lf 34638710399027) (lf 34638710399027)) (node (lf 1810587) (lf 828743699323617300) (lf 1810587) (lf 1810587)) (lf 8658034785)) (node (node (lf 128104447402149) (lf 112161863598126) (lf 128104447402149) (lf 128104447402149)) (node (lf 1663171) (lf 900825486644019264) (lf 1663171) (lf 1663171)) (node (lf 6778560549) (lf 8781713118765142343716) (lf 6778560549) (lf 6778560549)) (lf 3522875)))) (node (node (node (node (lf 1106053) (lf 3440973) (lf 1106053) (lf 1106053)) (node (lf 8560118005452542083208) (lf 123157785346106) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 15503794375) (lf 1004399483054063624) (lf 15503794375) (lf 15503794375)) (node (lf 15638257831) (lf 1062940778772791334) (lf 15638257831) (lf 15638257831))) (node (node (lf 1138699) (lf 3473791) (lf 1138699) (lf 1138699)) (node (lf 131403384971431) (lf 7527109335172172431384) (lf 131403384971431) (lf 131403384971431)) (node (lf 8707854109071898132676) (lf 1153055659991761012) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1144045712428351662) (lf 9003056039848619868208) (lf 1144045712428351662) (lf 1144045712428351662))) (node (node (lf 10268893331) (lf 918841537642201128) (lf 10268893331) (lf 10268893331)) (node (lf 93694038668630720082395158) (lf 9371783745845017919518) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 103367511432038938879508502) (lf 8707601871202370748430) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 1007675) (lf 1071986461069115452) (lf 1007675) (lf 1007675))) (node (node (lf 8412490009117514285188) (lf 116558433779736) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 499757) (lf 8264979110216524578862) (lf 499757) (lf 499757)) (node (lf 1810645) (lf 6494019616045590200356) (lf 1810645) (lf 1810645)) (lf 3326217))) (node (node (node (lf 2483101701) (lf 3490135) (lf 2483101701) (lf 2483101701)) (node (lf 8633913991695749628042) (lf 113263388508236) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 114912455614661) (lf 116009483075620) (lf 114912455614661) (lf 114912455614661)) (node (lf 128108541542600) (lf 9445525692740786323498) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 1417349) (lf 13087653934) (lf 1417349) (lf 1417349)) (node (lf 11215908654132681343016) (lf 8265060162915189489688) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 8191291231262545068174) (lf 738665109840494600) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 13577380159482921353264) (lf 1153019369732145202) (lf 13577380159482921353264) (lf 13577380159482921353264))) (node (node (lf 101715094462601) (lf 900827140072210486) (lf 101715094462601) (lf 101715094462601)) (node (lf 4362543159) (lf 1008893186003435550) (lf 4362543159) (lf 4362543159)) (node (lf 1777753) (lf 9002812826777043746830) (lf 1777753) (lf 1777753)) (node (lf 14020074998952721350716) (lf 9445795923012080205892) (lf 14020074998952721350716) (lf 14020074998952721350716))) (node (node (lf 6715398561535624495238) (lf 139648580960286) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 69823216705567) (lf 7600896327959819272246) (lf 69823216705567) (lf 69823216705567)) (node (lf 1153045214564942040) (lf 9445525689442251440164) (lf 1153045214564942040) (lf 1153045214564942040)) (lf 3326245))) (node (node (node (lf 1006706695) (lf 3309929) (lf 1006706695) (lf 1006706695)) (node (lf 130303739125925) (lf 6862900447727854010392) (lf 130303739125925) (lf 130303739125925)) (node (lf 8560226109437932765320) (lf 1098994318964588586) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 16040943819) (lf 1098971775351881770) (lf 16040943819) (lf 16040943819))) (node (node (lf 113810124955783) (lf 13825065027) (lf 113810124955783) (lf 113810124955783)) (node (lf 1089973376418857106) (lf 7822176178857304195102) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 123709085573321) (lf 792708305234821128) (lf 123709085573321) (lf 123709085573321)) (node (lf 958549) (lf 1153022668267028536) (lf 958549) (lf 958549))) (node (node (lf 10671579283) (lf 1144016570873266234) (lf 10671579283) (lf 10671579283)) (node (lf 66524816023577) (lf 9371783751342576058408) (lf 66524816023577) (lf 66524816023577)) (node (lf 14564270233) (lf 9445471637450629873684) (lf 14564270233) (lf 14564270233)) (lf 1148555360443678942)) (node (node (lf 26940786647049) (lf 105564659515436) (lf 26940786647049) (lf 26940786647049)) (node (lf 96718788228421268288241712) (lf 864793391090106426) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 1925283) (lf 1044925280483246116) (lf 1925283) (lf 1925283)) (lf 3424565))) (node (node (node (lf 9740061028098481635332) (lf 3473785) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 25841409253391) (lf 7600833261072361553944) (lf 25841409253391) (lf 25841409253391)) (node (lf 59928820162629) (lf 1098979471933562936) (lf 59928820162629) (lf 59928820162629)) (node (lf 1957999) (lf 828759092486406192) (lf 1957999) (lf 1957999))) (node (node (lf 1220629) (lf 1008913529116033048) (lf 1220629) (lf 1220629)) (node (lf 7852204069) (lf 783713204634501150) (lf 7852204069) (lf 7852204069)) (node (lf 102762089264516544363790356) (lf 1071931485487349768) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 16577880247) (lf 127550328651836) (lf 16577880247) (lf 16577880247))) (node (node (lf 4362330137) (lf 1008922877850550356) (lf 4362330137) (lf 4362330137)) (node (lf 94905178124558541550665754) (lf 8264979109117012951084) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1728667) (lf 1062930883168141332) (lf 1728667) (lf 1728667)) (lf 8657838145)) (node (node (lf 101716168335497) (lf 11677925422) (lf 101716168335497) (lf 101716168335497)) (node (lf 46734143692805) (lf 927847084408291392) (lf 46734143692805) (lf 46734143692805)) (node (lf 15638241445) (lf 6494019617145101828134) (lf 15638241445) (lf 15638241445)) (lf 3375425)))) (node (node (node (node (lf 1597573) (lf 3440975) (lf 1597573) (lf 1597573)) (node (lf 90068884532267570048622626) (lf 112163071557696) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (node (lf 1646665) (lf 1062924286098661384) (lf 1646665) (lf 1646665)) (node (lf 16577781927) (lf 1153012772662394918) (lf 16577781927) (lf 16577781927))) (node (node (lf 5033517067) (lf 10939990040) (lf 5033517067) (lf 5033517067)) (node (lf 1071953480082866342) (lf 837753101628162072) (lf 1071953480082866342) (lf 1071953480082866342)) (node (lf 100948774286038799349235726) (lf 639585917903945736) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 8657952873) (lf 828760191998033970) (lf 8657952873) (lf 8657952873))) (node (node (lf 10671546515) (lf 1144021519011135528) (lf 10671546515) (lf 10671546515)) (node (lf 101717107957911) (lf 864777997927317534) (lf 101717107957911) (lf 101717107957911)) (node (lf 2023641) (lf 6789167509130851991566) (lf 2023641) (lf 2023641)) (node (lf 17114816699) (lf 1153052355081388092) (lf 17114816699) (lf 17114816699))) (node (node (lf 88858040197222780681601030) (lf 92369580261406) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 69823350956091) (lf 864786794020339758) (lf 69823350956091) (lf 69823350956091)) (node (lf 1040479) (lf 7674611236765148987428) (lf 1040479) (lf 1040479)) (lf 3260687))) (node (node (node (lf 4630814725) (lf 3490139) (lf 4630814725) (lf 4630814725)) (node (lf 59926672416811) (lf 139651667968076) (lf 59926672416811) (lf 59926672416811)) (node (lf 114912455614601) (lf 1044951123033391140) (lf 114912455614601) (lf 114912455614601)) (node (lf 128108541313192) (lf 828755794085740586) (lf 128108541313192) (lf 128108541313192))) (node (node (lf 1171471) (lf 13087719478) (lf 1171471) (lf 1171471)) (node (lf 106114751766697) (lf 954846691940007960) (lf 106114751766697) (lf 106114751766697)) (node (lf 1712209) (lf 6272640657369000624136) (lf 1712209) (lf 1712209)) (node (lf 111830139851395719213236274) (lf 8560226096787239862322) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 828746454143238280) (lf 100066497855542) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 35737953558553) (lf 7600842277067709333544) (lf 35737953558553) (lf 35737953558553)) (node (lf 5973385241) (lf 1071934784022216718) (lf 5973385241) (lf 5973385241)) (node (lf 69826975227967) (lf 9445777915210640457808) (lf 69826975227967) (lf 69826975227967))) (node (node (lf 8486322024707295297670) (lf 102265856147496) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 69823216607263) (lf 7527136373262611120182) (lf 69823216607263) (lf 69823216607263)) (node (lf 106994141370981130044981282) (lf 8781451909986754379812) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3260711))) (node (node (node (lf 9597689991) (lf 3408241) (lf 9597689991) (lf 9597689991)) (node (lf 15906250925) (lf 711652312061558808) (lf 15906250925) (lf 15906250925)) (node (lf 1663051) (lf 122607358165040) (lf 1663051) (lf 1663051)) (node (lf 1941613) (lf 1044928579018145834) (lf 1941613) (lf 1941613))) (node (node (lf 927828394254614662) (lf 15033720928) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 3825623061) (lf 6420241643651337650206) (lf 3825623061) (lf 3825623061)) (node (lf 123159329751240) (lf 801715504489578504) (lf 123159329751240) (lf 123159329751240)) (node (lf 134706416615636) (lf 1098979471933292600) (lf 134706416615636) (lf 134706416615636))) (node (node (lf 12550627467) (lf 1008913531800387648) (lf 12550627467) (lf 12550627467)) (node (lf 106115288719513) (lf 7822320299542938452008) (lf 106115288719513) (lf 106115288719513)) (node (lf 1007709) (lf 792714902304587796) (lf 1007709) (lf 1007709)) (lf 8658083937)) (node (node (lf 57727112224777) (lf 116559775957036) (lf 57727112224777) (lf 57727112224777)) (node (lf 17181450416) (lf 9371864826031473524794) (lf 17181450416) (lf 17181450416)) (node (lf 8929278100447367282850) (lf 1153011673150750756) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3408183))) (node (node (node (lf 9740205152083657170948) (lf 3219847) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 61026049810447) (lf 7527055291976643887128) (lf 61026049810447) (lf 61026049810447)) (node (lf 12249124504285802504260) (lf 129756532932668) (lf 12249124504285802504260) (lf 12249124504285802504260)) (node (lf 8523735087) (lf 96761184485424) (lf 8523735087) (lf 8523735087))) (node (node (lf 10182981044251920580612) (lf 107212585238552) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 7852236821) (lf 7527091324072197799966) (lf 7852236821) (lf 7852236821)) (node (lf 134704470204565) (lf 8707908112678497615880) (lf 134704470204565) (lf 134704470204565)) (node (lf 1144050111280365750) (lf 1044942872669356092) (lf 1144050111280365750) (lf 1144050111280365750))) (node (node (lf 303139) (lf 123158389522528) (lf 303139) (lf 303139)) (node (lf 137451504287914) (lf 954857687056285740) (lf 137451504287914) (lf 137451504287914)) (node (lf 9224371956932425629850) (lf 1098959680723992596) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 17249059040)) (node (node (lf 97318121808009) (lf 109963377180726) (lf 97318121808009) (lf 97318121808009)) (node (lf 117111747322053) (lf 9371900862525073948744) (lf 117111747322053) (lf 117111747322053)) (node (lf 16443547845) (lf 792724797909237798) (lf 16443547845) (lf 16443547845)) (lf 3547567)))) (node (node (node (node (lf 1597575) (lf 3424597) (lf 1597575) (lf 1597575)) (node (lf 102815948431499) (lf 12885884992) (lf 102815948431499) (lf 102815948431499)) (node (lf 57729796874309) (lf 1062965520066510862) (lf 57729796874309) (lf 57729796874309)) (node (lf 8121032807) (lf 8707908129171172032550) (lf 8121032807) (lf 8121032807))) (node (node (lf 1663115) (lf 10940039198) (lf 1663115) (lf 1663115)) (node (lf 1071952929991475342) (lf 864774699392434200) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 131405666967755) (lf 6272559592575707807752) (lf 131405666967755) (lf 131405666967755)) (node (lf 7449747505) (lf 8781478939281100046386) (lf 7449747505) (lf 7449747505))) (node (node (lf 12282159239) (lf 927848737165393964) (lf 12282159239) (lf 12282159239)) (node (lf 100617327796375) (lf 900806794946347038) (lf 100617327796375) (lf 100617327796375)) (node (lf 1728663) (lf 8707628892800135020558) (lf 1728663) (lf 1728663)) (node (lf 8658002029) (lf 1062963868517138494) (lf 8658002029) (lf 8658002029))) (node (node (lf 88859811120685952352403462) (lf 102265185058846) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 35738356146207) (lf 7822347324439237607470) (lf 35738356146207) (lf 35738356146207)) (node (lf 2089183) (lf 9445498667844487168036) (lf 2089183) (lf 2089183)) (lf 3408153))) (node (node (node (lf 13221568645) (lf 3440993) (lf 13221568645) (lf 13221568645)) (node (lf 33538393350181) (lf 123159530176596) (lf 33538393350181) (lf 33538393350181)) (node (lf 128107668906181) (lf 1098994318561935396) (lf 128107668906181) (lf 128107668906181)) (node (lf 7315742763) (lf 8707691958588081111082) (lf 7315742763) (lf 7315742763))) (node (node (lf 9961593105863866925062) (lf 12886237248) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 105564995944616) (lf 1143997876692516888) (lf 105564995944616) (lf 105564995944616)) (node (lf 5436465225) (lf 8707610875103090622472) (lf 5436465225) (lf 5436465225)) (node (lf 16577880243) (lf 9445831941913494585394) (lf 16577880243) (lf 16577880243))) (node (node (lf 972878684850667656) (lf 900822190994817082) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 66524279136281) (lf 6863008542915004121128) (lf 66524279136281) (lf 66524279136281)) (node (lf 8120901705) (lf 8707800029585975410702) (lf 8120901705) (lf 8120901705)) (node (lf 115457138711701987074490430) (lf 9445831971600308535400) (lf 115457138711701987074490430) (lf 115457138711701987074490430))) (node (node (lf 22542605918217) (lf 113260972589096) (lf 22542605918217) (lf 22542605918217)) (node (lf 35738356260921) (lf 9371846809433940754486) (lf 35738356260921) (lf 35738356260921)) (node (lf 1876163) (lf 828752495550857252) (lf 1876163) (lf 1876163)) (lf 3195179))) (node (node (node (lf 10134610055) (lf 3506545) (lf 10134610055) (lf 10134610055)) (node (lf 26941189349415) (lf 7379454317788934766616) (lf 26941189349415) (lf 26941189349415)) (node (lf 13893214411) (lf 1062972119417978928) (lf 13893214411) (lf 13893214411)) (node (lf 7315497005) (lf 8707908131370195288106) (lf 7315497005) (lf 7315497005))) (node (node (lf 1204243) (lf 983107) (lf 1204243) (lf 1204243)) (node (lf 7852236851) (lf 774706005379743774) (lf 7852236851) (lf 7852236851)) (node (lf 942163) (lf 74770951929864) (lf 942163) (lf 942163)) (node (lf 8121147507) (lf 9002947957855609290808) (lf 8121147507) (lf 8121147507))) (node (node (lf 1302559) (lf 954873085252239432) (lf 1302559) (lf 1302559)) (node (lf 105565532897432) (lf 7822338313941447966760) (lf 105565532897432) (lf 105565532897432)) (node (lf 104576584825608356753915930) (lf 6789203541226405904404) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 70927023808577)) (node (node (lf 57728185999369) (lf 100067235512366) (lf 57728185999369) (lf 57728185999369)) (node (lf 581699) (lf 9371954898024021098554) (lf 581699) (lf 581699)) (node (lf 7315693637) (lf 8560226089090658467876) (lf 7315693637) (lf 7315693637)) (lf 3359035))) (node (node (node (lf 92919001325701) (lf 3441021) (lf 92919001325701) (lf 92919001325701)) (node (lf 61027123585039) (lf 7379517368183718068248) (lf 61027123585039) (lf 61027123585039)) (node (lf 13758980293) (lf 140751649374268) (lf 13758980293) (lf 13758980293)) (node (lf 140203773485231) (lf 1062946276330930224) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 14295441557) (lf 900809546275553310) (lf 14295441557) (lf 14295441557)) (node (lf 11363716797751540088852) (lf 819742001653530654) (lf 11363716797751540088852) (lf 11363716797751540088852)) (node (lf 9002984002601856041108) (lf 9445795890026731372552) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 113643749955258445950943288) (lf 1044949469739221052) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 1368227) (lf 94568200896536) (lf 1368227) (lf 1368227)) (node (lf 1126002723126591642) (lf 7084369475098456277038) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 794717) (lf 9445831925420820168724) (lf 794717) (lf 794717)) (lf 3227907)) (node (node (lf 128104447385737) (lf 123157516910646) (lf 128104447385737) (lf 128104447385737)) (node (lf 117111747289221) (lf 1008918474770874444) (lf 117111747289221) (lf 117111747289221)) (node (lf 7449944167) (lf 801731997298212902) (lf 7449944167) (lf 7449944167)) (lf 3293509))))) (node (node (node (node (node (lf 90117) (lf 3490121) (lf 90117) (lf 90117)) (node (lf 6789194545579406164104) (lf 112162668904506) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 1630279) (lf 1144037459111116896) (lf 1630279) (lf 1630279)) (node (lf 16040927463) (lf 882796790993616934) (lf 16040927463) (lf 16040927463))) (node (node (lf 900812293645844612) (lf 3383707) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 131403519221927) (lf 819738703118647320) (lf 131403519221927) (lf 131403519221927)) (node (lf 15906513101) (lf 1099005866588143720) (lf 15906513101) (lf 15906513101)) (node (lf 1144045712696983726) (lf 1062946276330946608) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 2080579607) (lf 1144003926154002462) (lf 2080579607) (lf 2080579607)) (node (lf 65424767508519) (lf 7822257243650597011486) (lf 65424767508519) (lf 65424767508519)) (node (lf 974931) (lf 738668408241160206) (lf 974931) (lf 974931)) (node (lf 2056315) (lf 1071984262045827132) (lf 2056315) (lf 2056315))) (node (node (lf 88255274378863047984037892) (lf 109961363914776) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 4094124077) (lf 7379535394676855488558) (lf 4094124077) (lf 4094124077)) (node (lf 15101305037) (lf 8560036937906308562980) (lf 15101305037) (lf 15101305037)) (lf 3178761))) (node (node (node (lf 1597587) (lf 3408215) (lf 1597587) (lf 1597587)) (node (lf 8633913991695816810658) (lf 123158724870216) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 57729796874249) (lf 1004396186398179364) (lf 57729796874249) (lf 57729796874249)) (node (lf 66527500509225) (lf 8707655929791062081578) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 13624500363) (lf 11544059948) (lf 13624500363) (lf 13624500363)) (node (lf 3288703017) (lf 9371846792941266337816) (lf 3288703017) (lf 3288703017)) (node (lf 131405532717255) (lf 6493992579054663139336) (lf 131405532717255) (lf 131405532717255)) (node (lf 7047094321) (lf 1062947375842558002) (lf 7047094321) (lf 7047094321))) (node (node (lf 84628054252196339615170568) (lf 878304194132918326) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 1107986675685179542) (lf 8265096195010743402526) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 1630359) (lf 792711603903922190) (lf 1630359) (lf 1630359)) (node (lf 14020102023849557459004) (lf 1153055653616320574) (lf 14020102023849557459004) (lf 14020102023849557459004))) (node (node (lf 127005875364007) (lf 116558836432926) (lf 127005875364007) (lf 127005875364007)) (node (lf 69823216705591) (lf 1144009971320422446) (lf 69823216705591) (lf 69823216705591)) (node (lf 141302345441489) (lf 8707655926492527198244) (lf 141302345441489) (lf 141302345441489)) (lf 3195173))) (node (node (node (lf 13221666949) (lf 3195235) (lf 13221666949) (lf 13221666949)) (node (lf 11879686315) (lf 17046683768) (lf 11879686315) (lf 11879686315)) (node (lf 128107668906121) (lf 116009885728810) (lf 128107668906121) (lf 128107668906121)) (node (lf 15906726091) (lf 1044928579018129450) (lf 15906726091) (lf 15906726091))) (node (node (lf 113810124955787) (lf 13423370312) (lf 113810124955787) (lf 113810124955787)) (node (lf 837769598262853778) (lf 7379454321087469649950) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 6510223433) (lf 8707628889501600137224) (lf 6510223433) (lf 6510223433)) (node (lf 8121131093) (lf 1062950674377441336) (lf 8121131093) (lf 8121131093))) (node (node (lf 1269907) (lf 1008913531397734458) (lf 1269907) (lf 1269907)) (node (lf 8120639529) (lf 9371765736944066543656) (lf 8120639529) (lf 8120639529)) (node (lf 14564368537) (lf 6789140490831622602772) (lf 14564368537) (lf 14564368537)) (lf 1153061709118619870)) (node (node (lf 31338833174537) (lf 95669054717996) (lf 31338833174537) (lf 31338833174537)) (node (lf 4362575929) (lf 1008906380142968886) (lf 4362575929) (lf 4362575929)) (node (lf 1892515) (lf 9002839860469435924516) (lf 1892515) (lf 1892515)) (lf 3244337))) (node (node (node (lf 7305658333200028598407) (lf 3408249) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 61026184060967) (lf 6715389545532692463640) (lf 61026184060967) (lf 61026184060967)) (node (lf 8634004080183119200394) (lf 1071972722139840568) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 130307833036972) (lf 9445831937515448074282) (lf 130307833036972) (lf 130307833036972))) (node (node (lf 12013723795) (lf 734173610880778264) (lf 12013723795) (lf 12013723795)) (node (lf 4094107669) (lf 7527055295275178770462) (lf 4094107669) (lf 4094107669)) (node (lf 1744981) (lf 1098953083654209544) (lf 1744981) (lf 1744981)) (node (lf 8523800631) (lf 9445831945212029468728) (lf 8523800631) (lf 8523800631))) (node (node (lf 122056462254222) (lf 954875284275494988) (lf 122056462254222) (lf 122056462254222)) (node (lf 34638710399019) (lf 1008898683561574440) (lf 34638710399019) (lf 34638710399019)) (node (lf 2056415) (lf 8707691946493453205524) (lf 2056415) (lf 2056415)) (lf 8658034753)) (node (node (lf 101716705222823) (lf 113261375242286) (lf 101716705222823) (lf 101716705222823)) (node (lf 1613893) (lf 7822338327135587500096) (lf 1613893) (lf 1613893)) (node (lf 15906709733) (lf 9003074047650059616292) (lf 15906709733) (lf 15906709733)) (lf 3244351)))) (node (node (node (node (lf 1138821) (lf 3457357) (lf 1138821) (lf 1138821)) (node (lf 8560118009301034107016) (lf 12483231802) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 13490512007) (lf 1044951121154342920) (lf 13490512007) (lf 13490512007)) (node (lf 16577847527) (lf 1098969576328626214) (lf 16577847527) (lf 16577847527))) (node (node (lf 2885804043) (lf 3506559) (lf 2885804043) (lf 2885804043)) (node (lf 131403384971407) (lf 7600896311467144855576) (lf 131403384971407) (lf 131403384971407)) (node (lf 1695823) (lf 6051171642093026263048) (lf 1695823) (lf 1695823)) (node (lf 7449976937) (lf 9003074054247129382960) (lf 7449976937) (lf 7449976937))) (node (node (lf 10671562903) (lf 927833887449874467) (lf 10671562903) (lf 10671562903)) (node (lf 93696104730989123407855638) (lf 7379562407478526738462) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1777875) (lf 8781388847497343172622) (lf 1777875) (lf 1777875)) (node (lf 8523833403) (lf 1099008059235991612) (lf 8523833403) (lf 8523833403))) (node (node (lf 1026913085091496068) (lf 123155503644696) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 35738356244535) (lf 837765196256067630) (lf 35738356244535) (lf 35738356244535)) (node (lf 1810637) (lf 6789167521225479897124) (lf 1810637) (lf 1810637)) (lf 3162383))) (node (node (node (lf 4630585349) (lf 3359067) (lf 4630585349) (lf 4630585349)) (node (lf 1417261) (lf 116561923440716) (lf 1417261) (lf 1417261)) (node (lf 128106595147973) (lf 122606552842276) (lf 128106595147973) (lf 128106595147973)) (node (lf 128108541542568) (lf 801734196187250730) (lf 128108541542568) (lf 128108541542568))) (node (node (lf 1679493) (lf 12214255651) (lf 1679493) (lf 1679493)) (node (lf 97318524526761) (lf 918817894920978456) (lf 97318524526761) (lf 97318524526761)) (node (lf 8781650092566125297806) (lf 8560027915313891016712) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 13577380159482652917808) (lf 1044932977064656946) (lf 13577380159482652917808) (lf 13577380159482652917808))) (node (node (lf 101715094446217) (lf 918841538581725238) (lf 101715094446217) (lf 101715094446217)) (node (lf 3825655849) (lf 1144001175227400222) (lf 3825655849) (lf 3825655849)) (node (lf 6510288981) (lf 8707691943194918322190) (lf 6510288981) (lf 6510288981)) (node (lf 14020102020550485573692) (lf 9445831951809099235396) (lf 14020102020550485573692) (lf 14020102020550485573692))) (node (node (lf 8486322024707362447522) (lf 94569274638376) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 34638307647519) (lf 7822257256844736544822) (lf 34638307647519) (lf 34638307647519)) (node (lf 1153045214564942032) (lf 6789203550022498926628) (lf 1153045214564942032) (lf 1153045214564942032)) (lf 3162407))) (node (node (node (lf 2617319431) (lf 3342697) (lf 2617319431) (lf 2617319431)) (node (lf 15906218155) (lf 7379409281792660979736) (lf 15906218155) (lf 15906218155)) (node (lf 8560262138234951729288) (lf 116010288382000) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 16040943787) (lf 1153014971685634090) (lf 16040943787) (lf 16040943787))) (node (node (lf 113811198697607) (lf 13826023502) (lf 113811198697607) (lf 113811198697607)) (node (lf 8929061901273685835922) (lf 8264898036627138740254) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 123709085556937) (lf 8560081958509419560968) (lf 123709085556937) (lf 123709085556937)) (node (lf 134706416615636) (lf 1044936275599540280) (lf 134706416615636) (lf 134706416615636))) (node (node (lf 10671579275) (lf 900827140743299136) (lf 10671579275) (lf 10671579275)) (node (lf 66524279021593) (lf 7527136365566029725736) (lf 66524279021593) (lf 66524279021593)) (node (lf 778333) (lf 6789167512429386874900) (lf 778333) (lf 778333)) (lf 2105473)) (node (node (lf 57727649128485) (lf 109962706092076) (lf 57727649128485) (lf 57727649128485)) (node (lf 141300197695665) (lf 7822320309438543102010) (lf 141300197695665) (lf 141300197695665)) (node (lf 1990851) (lf 1062939679261163556) (lf 1990851) (lf 1990851)) (lf 3506485))) (node (node (node (lf 9740205152082650513412) (lf 3506553) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 61026049810471) (lf 8264916047727113371672) (lf 61026049810471) (lf 61026049810471)) (node (lf 100344827939109294114947140) (lf 14965784636) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 7449960527) (lf 828759092620623920) (lf 7449960527) (lf 7449960527))) (node (node (lf 5704425491) (lf 83570937061400) (lf 5704425491) (lf 5704425491)) (node (lf 7852204053) (lf 9371729702649489375262) (lf 7852204053) (lf 7852204053)) (node (lf 102762974726248130400632852) (lf 1098953083654225928) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 17114783975) (lf 129749620342844) (lf 17114783975) (lf 17114783975))) (node (node (lf 6509813785) (lf 116561319755860) (lf 6509813785) (lf 6509813785)) (node (lf 102816351084699) (lf 837764096744439852) (lf 102816351084699) (lf 102816351084699)) (node (lf 2056395) (lf 1098959680723976212) (lf 2056395) (lf 2056395)) (lf 8658034785)) (node (node (lf 128105521160359) (lf 139649654702126) (lf 128105521160359) (lf 128105521160359)) (node (lf 97926681079912863791333380) (lf 954868682172563520) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 16443613413) (lf 6789167522324991524902) (lf 16443613413) (lf 16443613413)) (lf 3408193)))) (node (node (node (node (lf 1138823) (lf 3457359) (lf 1138823) (lf 1138823)) (node (lf 90068884478223274941366282) (lf 113262583201856) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 57729259987013) (lf 950349690858405902) (lf 57729259987013) (lf 57729259987013)) (node (lf 15503777959) (lf 8707745999584586399782) (lf 15503777959) (lf 15503777959))) (node (node (lf 1171595) (lf 10201096216) (lf 1171595) (lf 1171595)) (node (lf 8781442908838841073806) (lf 9371783742546483036184) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 100949364644900102929465358) (lf 639585918038163464) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 7449944145) (lf 828760192132251698) (lf 7449944145) (lf 7449944145))) (node (node (lf 12282159251) (lf 918828892922937388) (lf 12282159251) (lf 12282159251)) (node (lf 135802102669491) (lf 7527172388865490616350) (lf 135802102669491) (lf 135802102669491)) (node (lf 1777815) (lf 765690006005432334) (lf 1777815) (lf 1777815)) (node (lf 16846315707) (lf 1153055653616320572) (lf 16846315707) (lf 16846315707))) (node (node (lf 88859811120685952419553314) (lf 94568603549726) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 35738356211759) (lf 7527172397661583638574) (lf 35738356211759) (lf 35738356211759)) (node (lf 778271) (lf 8560054952304818077732) (lf 778271) (lf 778271)) (lf 3293455))) (node (node (node (lf 1122437) (lf 3318163) (lf 1122437) (lf 1122437)) (node (lf 33538124898341) (lf 116562057658446) (lf 33538124898341) (lf 33538124898341)) (node (lf 128106595147913) (lf 1044957720103157796) (lf 128106595147913) (lf 128106595147913)) (node (lf 128108407095464) (lf 7231952432688632627242) (lf 128108407095464) (lf 128108407095464))) (node (node (lf 43432789794827) (lf 12483584058) (lf 43432789794827) (lf 43432789794827)) (node (lf 97318457409704) (lf 9371900836136794882072) (lf 97318457409704) (lf 97318457409704)) (node (lf 53331750412365) (lf 6494001586253917896712) (lf 53331750412365) (lf 53331750412365)) (node (lf 16577896691) (lf 9003056040948131495986) (lf 16577896691) (lf 16577896691))) (node (node (lf 972861642219094152) (lf 1144014371850010678) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 66524816023607) (lf 7822203205952626606120) (lf 66524816023607) (lf 66524816023607)) (node (lf 6510288969) (lf 1098956382189092878) (lf 6510288969) (lf 6510288969)) (node (lf 115457138711704186634747998) (lf 9003074071839315427408) (lf 115457138711704186634747998) (lf 115457138711704186634747998))) (node (node (lf 1384489) (lf 105564391079976) (lf 1384489) (lf 1384489)) (node (lf 96111964126363120197550110) (lf 864791192066850870) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 1892581) (lf 9002812838871671652388) (lf 1892581) (lf 1892581)) (lf 3309863))) (node (node (node (lf 10134560903) (lf 3441009) (lf 10134560903) (lf 10134560903)) (node (lf 15906218149) (lf 9371657641756916432920) (lf 15906218149) (lf 15906218149)) (node (lf 5302231115) (lf 1004417077924724784) (lf 5302231115) (lf 5302231115)) (node (lf 893035) (lf 1062942977796063274) (lf 893035) (lf 893035))) (node (node (lf 927837190347636870) (lf 15033172035) (lf 927837190347636870) (lf 927837190347636870)) (node (lf 7852204083) (lf 7527046288075924013086) (lf 7852204083) (lf 7852204083)) (node (lf 123159329734856) (lf 828737102253850632) (lf 123159329734856) (lf 123159329734856)) (node (lf 134706416615636) (lf 8707746009480191049784) (lf 134706416615636) (lf 134706416615636))) (node (node (lf 1269909) (lf 107215269593152) (lf 1269909) (lf 1269909)) (node (lf 101717107875993) (lf 8265042157312772997160) (lf 101717107875993) (lf 101717107875993)) (node (lf 761883) (lf 792714902438805524) (lf 761883) (lf 761883)) (lf 8658083905)) (node (node (lf 31339370061833) (lf 123156845821996) (lf 31339370061833) (lf 31339370061833)) (node (lf 140750441873584) (lf 8265096210403906191418) (lf 140750441873584) (lf 140750441873584)) (node (lf 1876069) (lf 1044925280483262500) (lf 1876069) (lf 1876069)) (lf 3424567))) (node (node (node (lf 92919001325703) (lf 3375485) (lf 92919001325703) (lf 92919001325703)) (node (lf 34637770711055) (lf 7600842268271616311320) (lf 34637770711055) (lf 34637770711055)) (node (lf 114912724082885) (lf 129757338239036) (lf 114912724082885) (lf 114912724082885)) (node (lf 7449731119) (lf 882802288551755824) (lf 7449731119) (lf 7449731119))) (node (node (lf 10268876947) (lf 774708756708950046) (lf 10268876947) (lf 10268876947)) (node (lf 7852040213) (lf 7600878300367170224158) (lf 7852040213) (lf 7852040213)) (node (lf 9003002018649834406084) (lf 9003056017858387312648) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 66528440295481) (lf 1062957271447273532) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 319523) (lf 1144037463741677664) (lf 319523) (lf 319523)) (node (lf 137451504287898) (lf 1008900882584829996) (lf 137451504287898) (lf 137451504287898)) (node (lf 1810525) (lf 9003056024455457079316) (lf 1810525) (lf 1810525)) (lf 17249059008)) (node (node (lf 128104984289445) (lf 112162400469046) (lf 128104984289445) (lf 128104984289445)) (node (lf 125908377215173) (lf 9371954905720602493000) (lf 125908377215173) (lf 125908377215173)) (node (lf 16443547813) (lf 792724798043455526) (lf 16443547813) (lf 16443547813)) (lf 3178821)))) (node (node (node (node (lf 1204363) (lf 3473749) (lf 1204363) (lf 1204363)) (node (lf 129205167038635) (lf 139650862661696) (lf 129205167038635) (lf 129205167038635)) (node (lf 44535120437257) (lf 1098994317085540366) (lf 44535120437257) (lf 44535120437257)) (node (lf 8121032805) (lf 9003074048749571244070) (lf 8121032805) (lf 8121032805))) (node (node (lf 10403045515) (lf 10603749406) (lf 10403045515) (lf 10403045515)) (node (lf 1450033) (lf 7527172385566955733016) (lf 1450033) (lf 1450033)) (node (lf 114912858300559) (lf 666607515668217864) (lf 114912858300559) (lf 114912858300559)) (node (lf 8657936489) (lf 9002839868166017318962) (lf 8657936489) (lf 8657936489))) (node (node (lf 1253401) (lf 1144008874291871788) (lf 1253401) (lf 1253401)) (node (lf 135801968418983) (lf 7822338308443889827870) (lf 135801968418983) (lf 135801968418983)) (node (lf 1827015) (lf 8781415869095107444750) (lf 1827015) (lf 1827015)) (node (lf 8658001981) (lf 1062977062656868414) (lf 8658001981) (lf 8658001981))) (node (node (lf 100617059377319) (lf 105563719991326) (lf 100617059377319) (lf 100617059377319)) (node (lf 69823350956079) (lf 8265096203806836424750) (lf 69823350956079) (lf 69823350956079)) (node (lf 1826975) (lf 6567833613938326896676) (lf 1826975) (lf 1826975)) (lf 3490073))) (node (node (node (lf 1220741) (lf 3473761) (lf 1220741) (lf 1220741)) (node (lf 59926672416805) (lf 14228062292) (lf 59926672416805) (lf 59926672416805)) (node (lf 128106595131529) (lf 1004399485067329574) (lf 128106595131529) (lf 128106595131529)) (node (lf 7449960491) (lf 8781478934883053535274) (lf 7449960491) (lf 7449960491))) (node (node (lf 9961593105864873598986) (lf 12885450816) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 1466419) (lf 6420223629252828135454) (lf 1466419) (lf 1466419)) (node (lf 6510223439) (lf 6789167505832317108232) (lf 6510223439) (lf 6510223439)) (node (lf 16846315699) (lf 101159230996536) (lf 16846315699) (lf 16846315699))) (node (node (lf 972878684850651272) (lf 900827140340645946) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 4362543145) (lf 7379517376979811090472) (lf 4362543145) (lf 4362543145)) (node (lf 5973286937) (lf 8707908115977032499214) (lf 5973286937) (lf 5973286937)) (node (lf 141304358985975) (lf 9003083094431732973676) (lf 141304358985975) (lf 141304358985975))) (node (node (lf 57727112241189) (lf 116559507521576) (lf 57727112241189) (lf 57727112241189)) (node (lf 35738356260913) (lf 8265060179407863906358) (lf 35738356260913) (lf 35738356260913)) (node (lf 1876131) (lf 7674674287159932289060) (lf 1876131) (lf 1876131)) (lf 3244331))) (node (node (node (lf 11208351879) (lf 3359091) (lf 11208351879) (lf 11208351879)) (node (lf 26941189349391) (lf 7600815246673852039192) (lf 26941189349391) (lf 26941189349391)) (node (lf 15772262603) (lf 1098994319367241776) (lf 15772262603) (lf 15772262603)) (node (lf 7315497005) (lf 9003056036550084984874) (lf 7315497005) (lf 7315497005))) (node (node (lf 3422724115) (lf 1597560) (lf 3422724115) (lf 3422724115)) (node (lf 3422855189) (lf 9371720695450234617886) (lf 3422855189) (lf 3422855189)) (node (lf 1745107) (lf 882780298319200264) (lf 1745107) (lf 1745107)) (node (lf 8523817079) (lf 8707908139066776682552) (lf 8523817079) (lf 8523817079))) (node (node (lf 4228112407) (lf 1008916280780783688) (lf 4228112407) (lf 4228112407)) (node (lf 101717040758936) (lf 8265060171711282511912) (lf 101717040758936) (lf 101717040758936)) (node (lf 1810643) (lf 801722101559345172) (lf 1810643) (lf 1810643)) (lf 8658083937)) (node (node (lf 97318121824421) (lf 102266258800686) (lf 97318121824421) (lf 97318121824421)) (node (lf 614467) (lf 1144016568390189114) (lf 614467) (lf 614467)) (node (lf 7315693605) (lf 8707800041680603316260) (lf 7315693605) (lf 7315693605)) (lf 3391803))) (node (node (node (lf 110511187370117) (lf 3473789) (lf 110511187370117) (lf 110511187370117)) (node (lf 97318524510375) (lf 7527091320773662916632) (lf 97318524510375) (lf 97318524510375)) (node (lf 15906480331) (lf 140746079068220) (lf 15906480331) (lf 15906480331)) (node (lf 140203773452495) (lf 1071953475719888944) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 117108257235077) (lf 900827138461597726) (lf 117108257235077) (lf 117108257235077)) (node (lf 11363716799950965997588) (lf 9371765731446508404766) (lf 11363716799950965997588) (lf 11363716799950965997588)) (node (lf 9003002017000365523092) (lf 9445831918823750402056) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 113643749955258445950812216) (lf 1062963868517138492) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 1400995) (lf 95667712540696) (lf 1400995) (lf 1400995)) (node (lf 4362575931) (lf 7527091332868290822190) (lf 4362575931) (lf 4362575931)) (node (lf 6241820749) (lf 6272640672762163413028) (lf 6241820749) (lf 6241820749)) (lf 3252619)) (node (node (lf 101716705222793) (lf 12214796342) (lf 101716705222793) (lf 101716705222793)) (node (lf 7822338331541218279556) (lf 9371954907919625748556) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 7047274535) (lf 828753594928267302) (lf 7047274535) (lf 7047274535)) (lf 3342661))))) (node (node (node (node (node (lf 90119) (lf 3375437) (lf 90119) (lf 90119)) (node (lf 8560118009301034123428) (lf 113262180548666) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 5302198343) (lf 950349690455752712) (lf 5302198343) (lf 5302198343)) (node (lf 16577798375) (lf 936839987327369254) (lf 16577798375) (lf 16577798375))) (node (node (lf 900812294652502150) (lf 3408255) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 131403519221903) (lf 9371765728147973521432) (lf 131403519221903) (lf 131403519221903)) (node (lf 15906480325) (lf 1099008065611399276) (lf 15906480325) (lf 15906480325)) (node (lf 1076488969238724782) (lf 1098975073886781488) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 3691192343) (lf 900812289282998307) (lf 3691192343) (lf 3691192343)) (node (lf 34638307680295) (lf 8264979101420431556638) (lf 34638307680295) (lf 34638307680295)) (node (lf 974919) (lf 7674584203072756809742) (lf 974919) (lf 974919)) (node (lf 1040507) (lf 1099005860212703292) (lf 1040507) (lf 1040507))) (node (node (lf 774711505958748292) (lf 112160387203096) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 532541) (lf 7527109347266800336942) (lf 532541) (lf 532541)) (node (lf 1843421) (lf 8707610890496253411364) (lf 1843421) (lf 1843421)) (lf 3211529))) (node (node (node (lf 7158066364012550996100) (lf 3424599) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 8633859947400709554314) (lf 13422755912) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 99135754527527676485877828) (lf 950356289404665892) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 108807751456828358694338600) (lf 8781442906086034505770) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 1417355) (lf 13087637548) (lf 1417355) (lf 1417355)) (node (lf 4362477613) (lf 7600977376260437671960) (lf 4362477613) (lf 4362477613)) (node (lf 131405532717199) (lf 6789140484234552836104) (lf 131405532717199) (lf 131405532717199)) (node (lf 13577380159482921549904) (lf 1071954575231516722) (lf 13577380159482921549904) (lf 13577380159482921549904))) (node (node (lf 84122774184073) (lf 864791194952532022) (lf 84122774184073) (lf 84122774184073)) (node (lf 1107986125593821334) (lf 954849990474891294) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 2023575) (lf 8781442890692871716878) (lf 2023575) (lf 2023575)) (node (lf 14020102023849557327932) (lf 9003056050843736145988) (lf 14020102023849557327932) (lf 14020102023849557327932))) (node (node (lf 127005338427527) (lf 123155906297886) (lf 127005338427527) (lf 127005338427527)) (node (lf 34638576082975) (lf 7084387493895012302902) (lf 34638576082975) (lf 34638576082975)) (node (lf 9445746397716005191888) (lf 8781442902787499622436) (lf 9445746397716005191888) (lf 9445746397716005191888)) (lf 3227941))) (node (node (node (lf 13221798021) (lf 3309923) (lf 13221798021) (lf 13221798021)) (node (lf 130304007577771) (lf 6420178589958019465240) (lf 130304007577771) (lf 130304007577771)) (node (lf 8560262142083443769540) (lf 122606955495466) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 15906726059) (lf 1062942977796046890) (lf 15906726059) (lf 15906726059))) (node (node (lf 113811198697611) (lf 13690830915) (lf 113811198697611) (lf 113811198697611)) (node (lf 1089973376620322978) (lf 7527028273677414498334) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 114912858317001) (lf 8781415865796572561416) (lf 114912858317001) (lf 114912858317001)) (node (lf 991349) (lf 1071957873766400056) (lf 991349) (lf 991349))) (node (node (lf 1269899) (lf 102265521111098) (lf 1269899) (lf 1269899)) (node (lf 8120639513) (lf 7822257249148155150376) (lf 8120639513) (lf 8120639513)) (node (lf 15101272265) (lf 738671706776043540) (lf 15101272265) (lf 15101272265)) (lf 1153061709118554334)) (node (node (lf 57728185999399) (lf 100067101294636) (lf 57728185999399) (lf 57728185999399)) (node (lf 4362575921) (lf 9371954895824997842998) (lf 4362575921) (lf 4362575921)) (node (lf 1990891) (lf 90164114718756) (lf 1990891) (lf 1990891)) (lf 3375413))) (node (node (node (lf 1122313) (lf 3424633) (lf 1122313) (lf 1122313)) (node (lf 61026184060943) (lf 6862963498122637312024) (lf 61026184060943) (lf 61026184060943)) (node (lf 1679437) (lf 1098979471933464632) (lf 1679437) (lf 1679437)) (node (lf 1067481769849749676) (lf 801737494722134064) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 12013756563) (lf 878304192119652376) (lf 12013756563) (lf 12013756563)) (node (lf 7852236857) (lf 7600842271570151194654) (lf 7852236857) (lf 7852236857)) (node (lf 64327135043605) (lf 1152996279987961864) (lf 64327135043605) (lf 64327135043605)) (node (lf 7986798647) (lf 107756703432764) (lf 7986798647) (lf 7986798647))) (node (node (lf 122056462221454) (lf 112163273244748) (lf 122056462221454) (lf 122056462221454)) (node (lf 33539064487979) (lf 6863008545114027376684) (lf 33539064487979) (lf 33539064487979)) (node (lf 1826971) (lf 9002839851673342902292) (lf 1826971) (lf 1826971)) (lf 1056865)) (node (node (lf 97318121824393) (lf 116559910174766) (lf 97318121824393) (lf 97318121824393)) (node (lf 46734412161093) (lf 8265060184905422045248) (lf 46734412161093) (lf 46734412161093)) (node (lf 16443580645) (lf 9445795905419894161444) (lf 16443580645) (lf 16443580645)) (lf 3277119)))) (node (node (node (node (lf 1204357) (lf 3490125) (lf 1204357) (lf 1204357)) (node (lf 32438747504683) (lf 139650460008506) (lf 32438747504683) (lf 32438747504683)) (node (lf 13893165191) (lf 1044957718224109576) (lf 13893165191) (lf 13893165191)) (node (lf 16040911047) (lf 1153012772662378534) (lf 16040911047) (lf 16040911047))) (node (node (lf 5033287691) (lf 3539327) (lf 5033287691) (lf 5033287691)) (node (lf 131403384938639) (lf 7822257240352062128152) (lf 131403384938639) (lf 131403384938639)) (node (lf 61028331806735) (lf 6272532570977943535624) (lf 61028331806735) (lf 61028331806735)) (node (lf 7449976913) (lf 9003083061446384140336) (lf 7449976913) (lf 7449976913))) (node (node (lf 10268893319) (lf 954870334661230632) (lf 10268893319) (lf 10268893319)) (node (lf 93696104730989123407757334) (lf 7527136360068471586846) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1827033) (lf 6494001589552452780046) (lf 1827033) (lf 1827033)) (node (lf 17114816755) (lf 1153051255569743932) (lf 17114816755) (lf 17114816755))) (node (node (lf 1026915284114751620) (lf 10201530392) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 35738356244527) (lf 9371783754641110941742) (lf 35738356244527) (lf 35738356244527)) (node (lf 794719) (lf 765702100633337892) (lf 794719) (lf 794719)) (lf 3211535))) (node (node (node (lf 2483200005) (lf 3391835) (lf 2483200005) (lf 2483200005)) (node (lf 26941055131685) (lf 123158993305676) (lf 26941055131685) (lf 26941055131685)) (node (lf 110514274869385) (lf 122606552858660) (lf 110514274869385) (lf 110514274869385)) (node (lf 1049465172316979368) (lf 8707664936990316838954) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 1679533) (lf 12215148598) (lf 1679533) (lf 1679533)) (node (lf 106114751783085) (lf 9371864807339775852568) (lf 106114751783085) (lf 106114751783085)) (node (lf 8781650092566125265038) (lf 8707601867903835865096) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 13577380158383141290032) (lf 1062947375842574386) (lf 13577380158383141290032) (lf 13577380158383141290032))) (node (node (lf 119309428007061) (lf 1008906383028650038) (lf 119309428007061) (lf 119309428007061)) (node (lf 3825655833) (lf 6715398561528040243240) (lf 3825655833) (lf 3825655833)) (node (lf 5973385289) (lf 9002839848374808018958) (lf 5973385289) (lf 5973385289)) (node (lf 2089087) (lf 8707908152260916215888) (lf 2089087) (lf 2089087))) (node (node (lf 8486285992611741450374) (lf 95668786282536) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 69823216672815) (lf 8264979114614571089974) (lf 69823216672815) (lf 69823216672815)) (node (lf 843877) (lf 801730897652367396) (lf 843877) (lf 843877)) (lf 3211559))) (node (node (node (lf 2617368583) (lf 3285391) (lf 2617368583) (lf 2617368583)) (node (lf 11879686309) (lf 7822131139562495524888) (lf 11879686309) (lf 11879686309)) (node (lf 8560262142083443769480) (lf 122607358148656) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 16846250155) (lf 882798990016888874) (lf 16846250155) (lf 16846250155))) (node (node (lf 113811198828687) (lf 14228414548) (lf 113811198828687) (lf 113811198828687)) (node (lf 4094107699) (lf 756691606870229022) (lf 4094107699) (lf 4094107699)) (node (lf 114912791199944) (lf 8707655911099364409352) (lf 114912791199944) (lf 114912791199944)) (node (lf 16443654372) (lf 1062950674377457720) (lf 16443654372) (lf 16443654372))) (node (node (lf 12550660251) (lf 918841539252813888) (lf 12550660251) (lf 12550660251)) (node (lf 94300641436780481776779288) (lf 864783495485456424) (lf 94300641436780481776779288) (lf 94300641436780481776779288)) (node (lf 761939) (lf 765693304540315668) (lf 761939) (lf 761939)) (lf 8658083961)) (node (node (lf 31338833158153) (lf 112161729380396) (lf 31338833158153) (lf 31338833158153)) (node (lf 12953518256) (lf 8265042167208377647162) (lf 12953518256) (lf 12953518256)) (node (lf 1990819) (lf 1071946878650122276) (lf 1990819) (lf 1990819)) (lf 3522869))) (node (node (node (lf 79791760605869319544422404) (lf 3539321) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 34637770743823) (lf 774702706844860440) (lf 34637770743823) (lf 34637770743823)) (node (lf 12249124497688531386436) (lf 122609505796156) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 7449927759) (lf 8707691961886615994416) (lf 7449927759) (lf 7449927759))) (node (node (lf 5704458261) (lf 89620399194136) (lf 5704458261) (lf 5704458261)) (node (lf 4093943829) (lf 6863008537417445982238) (lf 4093943829) (lf 4093943829)) (node (lf 102762974708232082422267924) (lf 8707745983091911983112) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 17114783927) (lf 134148203724860) (lf 17114783927) (lf 17114783927))) (node (node (lf 6510092319) (lf 1144030866671910996) (lf 6510092319) (lf 6510092319)) (node (lf 138001260109995) (lf 8265060173910305767468) (lf 138001260109995) (lf 138001260109995)) (node (lf 1663131) (lf 1153002877057728532) (lf 1663131) (lf 1663131)) (lf 8658034753)) (node (node (lf 128104447402121) (lf 102266795671606) (lf 128104447402121) (lf 128104447402121)) (node (lf 97926681115941660810297348) (lf 918844283200045128) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 15906676933) (lf 765703200144965670) (lf 15906676933) (lf 15906676933)) (lf 3440961)))) (node (node (node (node (lf 1204359) (lf 3375445) (lf 1204359) (lf 1204359)) (node (lf 90068884532267569981440010) (lf 116561118134336) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 40136939708425) (lf 950356287928270862) (lf 40136939708425) (lf 40136939708425)) (node (lf 9076870068535266164902) (lf 8560226090190170095654) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 1269899) (lf 13087473688) (lf 1269899) (lf 1269899)) (node (lf 1071953480082866318) (lf 7379562404179991855128) (lf 1071953480082866318) (lf 1071953480082866318)) (node (lf 100949364644900102929432590) (lf 8707502788712033533960) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 7449944113) (lf 8560118010396182773810) (lf 7449944113) (lf 7449944113))) (node (node (lf 10671546503) (lf 918841537910636588) (lf 10671546503) (lf 10671546503)) (node (lf 101717107859607) (lf 7822320294045380313118) (lf 101717107859607) (lf 101717107859607)) (node (lf 1728711) (lf 7674611224670521081870) (lf 1728711) (lf 1728711)) (node (lf 16846250171) (lf 1062957271447273534) (lf 16846250171) (lf 16846250171))) (node (node (lf 88859811084653856798556166) (lf 95668115193886) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 35738356211743) (lf 7822338317239982850094) (lf 35738356211743) (lf 35738356211743)) (node (lf 1843423) (lf 8707628904894762926116) (lf 1843423) (lf 1843423)) (lf 3178773))) (node (node (node (lf 10000343173) (lf 3375457) (lf 10000343173) (lf 10000343173)) (node (lf 59926403964965) (lf 123159127523406) (lf 59926403964965) (lf 59926403964965)) (node (lf 128107132035269) (lf 1062965521542905892) (lf 128107132035269) (lf 128107132035269)) (node (lf 7449976939) (lf 7674674290458467172394) (lf 7449976939) (lf 7449976939))) (node (node (lf 43433863667727) (lf 12482797626) (lf 43433863667727) (lf 43433863667727)) (node (lf 105564995961004) (lf 1008889887468552216) (lf 105564995961004) (lf 105564995961004)) (node (lf 5436465229) (lf 747672308961034248) (lf 5436465229) (lf 5436465229)) (node (lf 16846332147) (lf 9003074055346641010738) (lf 16846332147) (lf 16846332147))) (node (node (lf 972878684850667668) (lf 864793393975787578) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 31339772715033) (lf 783718702192640040) (lf 31339772715033) (lf 31339772715033)) (node (lf 8120967257) (lf 1152999578522845198) (lf 8120967257) (lf 8120967257)) (node (lf 115457138711704186634616894) (lf 9003074085033454960744) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 26940786663461) (lf 109962437656616) (lf 26940786663461) (lf 26940786663461)) (node (lf 96114251527134608856891438) (lf 7822320307239519846454) (lf 96114251527134608856891438) (lf 96114251527134608856891438)) (node (lf 1925349) (lf 9445534696641506197540) (lf 1925349) (lf 1925349)) (lf 3326247))) (node (node (node (lf 11208302727) (lf 3457393) (lf 11208302727) (lf 11208302727)) (node (lf 1062946280693907620) (lf 6420223625954293252120) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 7181279307) (lf 1044957720908464176) (lf 7181279307) (lf 7181279307)) (node (lf 893005) (lf 9002893906963499352106) (lf 893005) (lf 893005))) (node (node (lf 927837191354310794) (lf 15033983072) (lf 927837191354310794) (lf 927837191354310794)) (node (lf 4094058533) (lf 7600833264370896437278) (lf 4094058533) (lf 4094058533)) (node (lf 696403) (lf 8560117987306438590472) (lf 696403) (lf 696403)) (node (lf 16443539668) (lf 8560226100085774745656) (lf 16443539668) (lf 16443539668))) (node (node (lf 1810581) (lf 1144019869408149568) (lf 1810581) (lf 1810581)) (node (lf 106115288604825) (lf 900812292504485928) (lf 106115288604825) (lf 106115288604825)) (node (lf 1007699) (lf 8560081965106489327636) (lf 1007699) (lf 1007699)) (lf 8658083961)) (node (node (lf 57728186064937) (lf 11543707692) (lf 57728186064937) (lf 57728186064937)) (node (lf 140750441873584) (lf 9371900854828492554298) (lf 140750441873584) (lf 140750441873584)) (node (lf 7047258181) (lf 1062939679261179940) (lf 7047258181) (lf 7047258181)) (lf 3522871))) (node (node (node (lf 110511187370119) (lf 3391869) (lf 110511187370119) (lf 110511187370119)) (node (lf 61027123585063) (lf 7822203197156533583896) (lf 61027123585063) (lf 61027123585063)) (node (lf 130306155323595) (lf 134154579509308) (lf 130306155323595) (lf 130306155323595)) (node (lf 69826438094895) (lf 936845484885508144) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 14295408787) (lf 837759151492251678) (lf 14295408787) (lf 14295408787)) (node (lf 11363716799950966112292) (lf 7822239229252087496734) (lf 11363716799950966112292) (lf 11363716799950966112292)) (node (lf 8117540287063797563540) (lf 8781713103371979554824) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 66528306077753) (lf 1098986069003108412) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 352291) (lf 86871619387416) (lf 352291) (lf 352291)) (node (lf 137451504222362) (lf 1144008871808794668) (lf 137451504222362) (lf 137451504222362)) (node (lf 6510321749) (lf 9003074038853966594068) (lf 6510321749) (lf 6510321749)) (lf 141304291655872)) (node (node (lf 101716168319113) (lf 113261912113206) (lf 101716168319113) (lf 101716168319113)) (node (lf 117111478853765) (lf 1144024264971583560) (lf 117111478853765) (lf 117111478853765)) (node (lf 15369543845) (lf 8560081975002093977638) (lf 15369543845) (lf 15369543845)) (lf 3195205)))) (node (node (node (node (lf 1335435) (lf 3490133) (lf 1335435) (lf 1335435)) (node (lf 102816082649227) (lf 112163608428616) (lf 102816082649227) (lf 102816082649227)) (node (lf 57730333745221) (lf 1098959680724262932) (lf 57730333745221) (lf 57730333745221)) (node (lf 8121032777) (lf 792726996932493354) (lf 8121032777) (lf 8121032777))) (node (node (lf 11476787339) (lf 13087522846) (lf 11476787339) (lf 11476787339)) (node (lf 3288719405) (lf 7822320290746845429784) (lf 3288719405) (lf 3288719405)) (node (lf 131405666967751) (lf 8707529810309797806088) (lf 131405666967751) (lf 131405666967751)) (node (lf 7315726417) (lf 97860696113202) (lf 7315726417) (lf 7315726417))) (node (node (lf 1677893641) (lf 1144021519279570988) (lf 1677893641) (lf 1677893641)) (node (lf 828762948696850582) (lf 8265060166213724373022) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 2023647) (lf 6567833601843698991118) (lf 2023647) (lf 2023647)) (node (lf 8657936445) (lf 1099005860212703294) (lf 8657936445) (lf 8657936445))) (node (node (lf 96218610196615) (lf 109961766567966) (lf 96218610196615) (lf 96218610196615)) (node (lf 69823350956063) (lf 9371900848231422787630) (lf 69823350956063) (lf 69823350956063)) (node (lf 1843297) (lf 792723698397610020) (lf 1843297) (lf 1843297)) (lf 3522841))) (node (node (node (lf 1351813) (lf 3490145) (lf 1351813) (lf 1351813)) (node (lf 59927477755949) (lf 139652204838996) (lf 59927477755949) (lf 59927477755949)) (node (lf 128107668971721) (lf 1044957720237375526) (lf 128107668971721) (lf 128107668971721)) (node (lf 7181262891) (lf 93462649602090) (lf 7181262891) (lf 7181262891))) (node (node (lf 9961593105864873598982) (lf 13087801408) (lf 9961593105864873598982) (lf 9961593105864873598982)) (node (lf 3959873587) (lf 6715371534432717832222) (lf 3959873587) (lf 3959873587)) (node (lf 53331750395977) (lf 765686707470549000) (lf 53331750395977) (lf 53331750395977)) (node (lf 9224480056519836713138) (lf 882806686598266936) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 1269787) (lf 918841538850160698) (lf 1269787) (lf 1269787)) (node (lf 4362543129) (lf 7600878305864728363048) (lf 4362543129) (lf 4362543129)) (node (lf 8120901657) (lf 9003056021156922195982) (lf 8120901657) (lf 8120901657)) (node (lf 141304358985967) (lf 9445831973799331790956) (lf 141304358985967) (lf 141304358985967))) (node (node (lf 31339370061863) (lf 123156577386536) (lf 31339370061863) (lf 31339370061863)) (node (lf 4362592317) (lf 9371864823832450269238) (lf 4362592317) (lf 4362592317)) (node (lf 1925351) (lf 8560118002699601379364) (lf 1925351) (lf 1925351)) (lf 3309867))) (node (node (node (lf 13355835527) (lf 3391859) (lf 13355835527) (lf 13355835527)) (node (lf 61026184060971) (lf 8264898033328603856920) (lf 61026184060971) (lf 61026184060971)) (node (lf 13758980235) (lf 1098994319501459506) (lf 13758980235) (lf 13758980235)) (node (lf 130307833233612) (lf 8781713122063677227050) (lf 130307833233612) (lf 130307833233612))) (node (node (lf 10134659219) (lf 17046986878) (lf 10134659219) (lf 10134659219)) (node (lf 7852154917) (lf 6715398556030482104350) (lf 7852154917) (lf 7852154917)) (node (lf 1728707) (lf 1044909887320457224) (lf 1728707) (lf 1728707)) (node (lf 8121147495) (lf 9003056044246666379320) (lf 8121147495) (lf 8121147495))) (node (node (lf 4228112399) (lf 109964249989192) (lf 4228112399) (lf 4228112399)) (node (lf 105565532782744) (lf 9371873823335123632168) (lf 105565532782744) (lf 105565532782744)) (node (lf 1810635) (lf 9002812830075578630164) (lf 1810635) (lf 1810635)) (lf 8658083905)) (node (node (lf 101716168335525) (lf 105564793733166) (lf 101716168335525) (lf 101716168335525)) (node (lf 1614019) (lf 7527172407557188288576) (lf 1614019) (lf 1614019)) (node (lf 7852564549) (lf 8707908128071660404772) (lf 7852564549) (lf 7852564549)) (lf 3440955))) (node (node (node (lf 110512261243017) (lf 3506557) (lf 110512261243017) (lf 110512261243017)) (node (lf 97318524510351) (lf 7600878297068635340824) (lf 97318524510351) (lf 97318524510351)) (node (lf 130306155323589) (lf 140752454680636) (lf 130306155323589) (lf 130306155323589)) (node (lf 140203773452463) (lf 1098975073886765104) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 14295408773) (lf 1008895937332641822) (lf 14295408773) (lf 14295408773)) (node (lf 1499191) (lf 7084387480700872769566) (lf 1499191) (lf 1499191)) (node (lf 778329) (lf 6493920524759159963662) (lf 778329) (lf 778329)) (node (lf 113643491687329514818043960) (lf 1071971067906097212) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 1466531) (lf 100065759117336) (lf 1466531) (lf 1466531)) (node (lf 4362575931) (lf 8264961095818015064110) (lf 4362575931) (lf 4362575931)) (node (lf 761941) (lf 6494001601647080685604) (lf 761941) (lf 761941)) (lf 3293443)) (node (node (lf 128105521225897) (lf 139650191573046) (lf 128105521225897) (lf 128105521225897)) (node (lf 8412634141899923931268) (lf 9371900865823608832078) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7449927719) (lf 8560118003799113007142) (lf 7449927719) (lf 7449927719)) (lf 3375433))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3391821) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 8560081976655523119240) (lf 116560715481146) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 13893181639) (lf 1004392885984198664) (lf 13893181639) (lf 13893181639)) (node (lf 15638257863) (lf 1044926379994873894) (lf 15638257863) (lf 15638257863))) (node (node (lf 900812294652502148) (lf 3441023) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 96218744414351) (lf 7379535382582227583000) (lf 96218744414351) (lf 96218744414351)) (node (lf 15906611405) (lf 1153055659186454644) (lf 15906611405) (lf 15906611405)) (node (lf 1144045712696787118) (lf 8707908134668730171440) (lf 1144045712696787118) (lf 1144045712696787118))) (node (node (lf 3691241495) (lf 900827139132686376) (lf 3691241495) (lf 3691241495)) (node (lf 34638307581975) (lf 837756400163045406) (lf 34638307581975) (lf 34638307581975)) (node (lf 974871) (lf 8560027918612425900046) (lf 974871) (lf 974871)) (node (lf 1007731) (lf 1153049056546455612) (lf 1007731) (lf 1007731))) (node (node (lf 1026915284316102818) (lf 113259898847256) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 4362575917) (lf 7822257252446690033710) (lf 4362575917) (lf 4362575917)) (node (lf 14832804045) (lf 8781397866791225835556) (lf 14832804045) (lf 14832804045)) (lf 3293449))) (node (node (node (lf 1409359877) (lf 3473751) (lf 1409359877) (lf 1409359877)) (node (lf 8633913990596238000266) (lf 139651399532616) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 99135754527527676485877768) (lf 1004399484933111844) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 128108474212521) (lf 9002803834970951778346) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 1679499) (lf 11677491246) (lf 1679499) (lf 1679499)) (node (lf 4362477609) (lf 7822338305145354944536) (lf 4362477609) (lf 4362477609)) (node (lf 8781650092566125297862) (lf 738665109706276872) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 13577380159482921549872) (lf 1098976173398392882) (lf 13577380159482921549872) (lf 13577380159482921549872))) (node (node (lf 101715094462613) (lf 878307492667850806) (lf 101715094462613) (lf 101715094462613)) (node (lf 1515577) (lf 9371900839435329765406) (lf 1515577) (lf 1515577)) (node (lf 9076798002143725928598) (lf 9002803819577788989454) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 14020102023849020457020) (lf 9003074065242245660740) (lf 14020102023849020457020) (lf 14020102023849020457020))) (node (node (lf 127005875298439) (lf 10604183582) (lf 127005875298439) (lf 127005875298439)) (node (lf 69823216705583) (lf 7527109351664846848054) (lf 69823216705583) (lf 69823216705583)) (node (lf 1013431976714764496) (lf 9002803831672416895012) (lf 1013431976714764496) (lf 1013431976714764496)) (lf 3309861))) (node (node (node (lf 1105927) (lf 3342691) (lf 1105927) (lf 1105927)) (node (lf 11611234469) (lf 6715326495137909162008) (lf 11611234469) (lf 11611234469)) (node (lf 7969930299079227113608) (lf 1062965521945559082) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 16846282987) (lf 1071950177185005610) (lf 16846282987) (lf 16846282987))) (node (node (lf 96217938911367) (lf 13691805772) (lf 96217938911367) (lf 96217938911367)) (node (lf 1089971177395601554) (lf 7600815249972386922526) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 123709085573325) (lf 9002776794681489833992) (lf 123709085573325) (lf 123709085573325)) (node (lf 8121131093) (lf 1098979471933276216) (lf 8121131093) (lf 8121131093))) (node (node (lf 1532059) (lf 107214866939962) (lf 1532059) (lf 1532059)) (node (lf 66524816023593) (lf 8264979106917989695528) (lf 66524816023593) (lf 66524816023593)) (node (lf 15101272217) (lf 9002749779680795328532) (lf 15101272217) (lf 15101272217)) (lf 1153061708850118878)) (node (node (lf 57727112241161) (lf 102266124582956) (lf 57727112241161) (lf 57727112241161)) (node (lf 4362543153) (lf 7527136375461634375738) (lf 4362543153) (lf 4362543153)) (node (lf 1925315) (lf 936838887815741476) (lf 1925315) (lf 1925315)) (lf 3391797))) (node (node (node (lf 40134926082057) (lf 3449251) (lf 40134926082057) (lf 40134926082057)) (node (lf 34637770743847) (lf 7527046284777389129752) (lf 34637770743847) (lf 34637770743847)) (node (lf 59928551710789) (lf 1098994319904112696) (lf 59928551710789) (lf 59928551710789)) (node (lf 130307430383788) (lf 9002812845468741419056) (lf 130307430383788) (lf 130307430383788))) (node (node (lf 7748434236364146507923) (lf 900827138058944536) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 3825508373) (lf 8264925058224903012382) (lf 3825508373) (lf 3825508373)) (node (lf 102762974726248130400632900) (lf 1062924286098391048) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 17114783987) (lf 114354578505788) (lf 17114783987) (lf 17114783987))) (node (node (lf 999886538786652302) (lf 1144026468625399884) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 34638576115755) (lf 819749698234925100) (lf 34638576115755) (lf 34638576115755)) (node (lf 2056403) (lf 81368021696532) (lf 2056403) (lf 2056403)) (lf 1056833)) (node (node (lf 128104984289447) (lf 123156980039726) (lf 128104984289447) (lf 128104984289447)) (node (lf 55531042054213) (lf 918839885153534016) (lf 55531042054213) (lf 55531042054213)) (node (lf 15638241477) (lf 9445831934216913190948) (lf 15638241477) (lf 15638241477)) (lf 3350935)))) (node (node (node (node (lf 1335429) (lf 3359055) (lf 1335429) (lf 1335429)) (node (lf 90067113590792198824411146) (lf 109964048269376) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 8486430125394151096454) (lf 1062924286098563080) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16040911015) (lf 1098969576328642598) (lf 16040911015) (lf 16040911015))) (node (node (lf 2885902347) (lf 1335363) (lf 2885902347) (lf 2885902347)) (node (lf 792729753094504590) (lf 8264979098121896673304) (lf 792729753094504590) (lf 792729753094504590)) (node (lf 100949364644900102929465414) (lf 6493893499862860808200) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 7449976881) (lf 9445831940813982957616) (lf 7449976881) (lf 7449976881))) (node (node (lf 12282175639) (lf 107213658980392) (lf 12282175639) (lf 12282175639)) (node (lf 101717107957927) (lf 7822284265248361283614) (lf 101717107957927) (lf 101717107957927)) (node (lf 1777863) (lf 6494019603950962294798) (lf 1777863) (lf 1777863)) (node (lf 17114816747) (lf 1099009158747635772) (lf 17114816747) (lf 17114816747))) (node (node (lf 30239724216359) (lf 139648178307096) (lf 30239724216359) (lf 30239724216359)) (node (lf 35738356244511) (lf 8265006131814288850990) (lf 35738356244511) (lf 35738356244511)) (node (lf 778319) (lf 765702100767555620) (lf 778319) (lf 778319)) (lf 3244303))) (node (node (node (lf 4630683653) (lf 3440987) (lf 4630683653) (lf 4630683653)) (node (lf 33538393350187) (lf 13691191372) (lf 33538393350187) (lf 33538393350187)) (node (lf 128107132035271) (lf 1004417077119418404) (lf 128107132035271) (lf 128107132035271)) (node (lf 1049465172316979368) (lf 828755793951522858) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 112161729888388) (lf 12214362166) (lf 112161729888388) (lf 112161729888388)) (node (lf 106114751783081) (lf 8265096191712208519192) (lf 106114751783081) (lf 106114751783081)) (node (lf 8781650092016033906830) (lf 8781388844198808289288) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 1990771) (lf 1098976173398409266) (lf 1990771) (lf 1990771))) (node (node (lf 119309428007049) (lf 1008913531129298998) (lf 119309428007049) (lf 119309428007049)) (node (lf 8120639543) (lf 7379481348182792060968) (lf 8120639543) (lf 8120639543)) (node (lf 8120901717) (lf 1062927584633257998) (lf 8120901717) (lf 8120901717)) (node (lf 69827243663423) (lf 9003056057440805912656) (lf 69827243663423) (lf 69827243663423))) (node (node (lf 8486322021408760414342) (lf 100066832859176) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 69823216672799) (lf 9371783759039157452854) (lf 69823216672799) (lf 69823216672799)) (node (lf 876647) (lf 8707664933691781955620) (lf 876647) (lf 876647)) (lf 3227943))) (node (node (node (lf 4765048839) (lf 3375473) (lf 4765048839) (lf 4765048839)) (node (lf 130304007577765) (lf 8264852997332330070040) (lf 130304007577765) (lf 130304007577765)) (node (lf 8560262142083443753096) (lf 116010288398384) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 15772246187) (lf 936842186350641194) (lf 15772246187) (lf 15772246187))) (node (node (lf 783713206178758790) (lf 14228676692) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 3825623077) (lf 9371702681051725103134) (lf 3825623077) (lf 3825623077)) (node (lf 123159329751244) (lf 9002803816279254106120) (lf 123159329751244) (lf 123159329751244)) (node (lf 16443654356) (lf 1071957873766416440) (lf 16443654356) (lf 16443654356))) (node (node (lf 12550627475) (lf 954870336271843392) (lf 12550627475) (lf 12550627475)) (node (lf 106115288719529) (lf 7527172394363048755240) (lf 106115288719529) (lf 106115288719529)) (node (lf 761931) (lf 7231889370199221420052) (lf 761931) (lf 761931)) (lf 1056895)) (node (node (lf 57728185999397) (lf 113261241024556) (lf 57728185999397) (lf 57728185999397)) (node (lf 17181450424) (lf 8265060181606887161914) (lf 17181450424) (lf 17181450424)) (node (lf 1597603) (lf 1098968476816998436) (lf 1597603) (lf 1597603)) (lf 3359031))) (node (node (node (lf 9740205152083657170950) (lf 3187075) (lf 9740205152083657170950) (lf 9740205152083657170950)) (node (lf 61027123585067) (lf 7379481339386699038744) (lf 61027123585067) (lf 61027123585067)) (node (lf 12249124504285802504266) (lf 127557509644348) (lf 12249124504285802504266) (lf 12249124504285802504266)) (node (lf 8523735119) (lf 9002839867066505691184) (lf 8523735119) (lf 8523735119))) (node (node (lf 5704425477) (lf 83570937323544) (lf 5704425477) (lf 5704425477)) (node (lf 7852236837) (lf 7084369466302363254814) (lf 7852236837) (lf 7852236837)) (node (lf 134704738771093) (lf 8560226073697495678984) (lf 134704738771093) (lf 134704738771093)) (node (lf 16577781943) (lf 140746078797884) (lf 16577781943) (lf 16577781943))) (node (node (lf 6510092313) (lf 123156242038880) (lf 6510092313) (lf 6510092313)) (node (lf 102816283967642) (lf 927836089292013612) (lf 102816283967642) (lf 102816283967642)) (node (lf 2056347) (lf 1044916484390240276) (lf 2056347) (lf 2056347)) (lf 141304358772929)) (node (node (lf 101716705222821) (lf 105565330604086) (lf 101716705222821) (lf 101716705222821)) (node (lf 97926681115943859833552900) (lf 927851482454802504) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 15906676901) (lf 9002776811174164250662) (lf 15906676901) (lf 15906676901)) (lf 3522881)))) (node (node (node (node (lf 1335431) (lf 3391829) (lf 1335431) (lf 1335431)) (node (lf 102816082665643) (lf 123158187999296) (lf 102816082665643) (lf 102816082665643)) (node (lf 57729259986953) (lf 116008006680590) (lf 57729259986953) (lf 57729259986953)) (node (lf 1908841) (lf 8707800042780114944038) (lf 1908841) (lf 1908841))) (node (node (lf 1400971) (lf 10603487262) (lf 1400971) (lf 1400971)) (node (lf 1071953480082833550) (lf 7527136356769936703512) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 114912858300615) (lf 8781289765007005958152) (lf 114912858300615) (lf 114912858300615)) (node (lf 8657952817) (lf 8707691962986127622194) (lf 8657952817) (lf 8657952817))) (node (node (lf 12282224791) (lf 927836092177694764) (lf 12282224791) (lf 12282224791)) (node (lf 135802102669479) (lf 8265042151815214858270) (lf 135802102669479) (lf 135802102669479)) (node (lf 2023635) (lf 8560054940210190172174) (lf 2023635) (lf 2023635)) (node (lf 1144052310303654074) (lf 1044949469739221054) (lf 1144052310303654074) (lf 1144052310303654074))) (node (node (lf 88859811120682653817520134) (lf 100066161770526) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 69823350956087) (lf 8265060175009817395246) (lf 69823350956087) (lf 69823350956087)) (node (lf 1827023) (lf 8781415881189735350308) (lf 1827023) (lf 1827023)) (lf 3375385))) (node (node (node (lf 11074084997) (lf 3408225) (lf 11074084997) (lf 11074084997)) (node (lf 59927477723179) (lf 13825409102) (lf 59927477723179) (lf 59927477723179)) (node (lf 114912455598217) (lf 1062972118612672548) (lf 114912455598217) (lf 114912455598217)) (node (lf 7315742795) (lf 8560118005998136262698) (lf 7315742795) (lf 7315742795))) (node (node (lf 9961448981879698046982) (lf 13087752250) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 105564995961000) (lf 9371954879332323426328) (lf 105564995961000) (lf 105564995961000)) (node (lf 53331750412361) (lf 8560036922513145774088) (lf 53331750412361) (lf 53331750412361)) (node (lf 16443662515) (lf 9445795913116475555890) (lf 16443662515) (lf 16443662515))) (node (node (lf 7969822186296669536392) (lf 878307492936286266) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 66524279136297) (lf 9371729708147047514152) (lf 66524279136297) (lf 66524279136297)) (node (lf 6510288921) (lf 1098956382189109262) (lf 6510288921) (lf 6510288921)) (node (lf 115457138711704186097745982) (lf 9445795942803289505896) (lf 115457138711704186097745982) (lf 115457138711704186097745982))) (node (node (lf 31338833174565) (lf 112161460944936) (lf 31338833174565) (lf 31338833174565)) (node (lf 1581121) (lf 8265042165009354391606) (lf 1581121) (lf 1581121)) (node (lf 1990885) (lf 828752495416639524) (lf 1990885) (lf 1990885)) (lf 3162411))) (node (node (node (lf 13355786375) (lf 3482023) (lf 13355786375) (lf 13355786375)) (node (lf 1433647) (lf 6715371531134182948888) (lf 1433647) (lf 1433647)) (node (lf 5167996939) (lf 1062965522348212272) (lf 5167996939) (lf 5167996939)) (node (lf 892973) (lf 8707800044979138199594) (lf 892973) (lf 892973))) (node (node (lf 927837191354310790) (lf 1335416) (lf 927837191354310790) (lf 927837191354310790)) (node (lf 4094058517) (lf 7822194193255813709854) (lf 4094058517) (lf 4094058517)) (node (lf 680003) (lf 8707691939896383438856) (lf 680003) (lf 680003)) (node (lf 2023543) (lf 8707800052675719594040) (lf 2023543) (lf 2023543))) (node (node (lf 14765211796) (lf 918844288233209928) (lf 14765211796) (lf 14765211796)) (node (lf 105565532897448) (lf 9371846801737359360040) (lf 105565532897448) (lf 105565532897448)) (node (lf 1007691) (lf 9002803822876323872788) (lf 1007691) (lf 1007691)) (lf 70927023808609)) (node (node (lf 57727649128457) (lf 139649520484396) (lf 57727649128457) (lf 57727649128457)) (node (lf 565315) (lf 1008908579166224442) (lf 565315) (lf 565315)) (node (lf 7047258149) (lf 1098968476817014820) (lf 7047258149) (lf 7047258149)) (lf 3277113))) (node (node (node (lf 110512261111943) (lf 3416479) (lf 110512261111943) (lf 110512261111943)) (node (lf 61026049777679) (lf 6863008534118911098904) (lf 61026049777679) (lf 61026049777679)) (node (lf 14027432139) (lf 140746078969916) (lf 14027432139) (lf 14027432139)) (node (lf 140203773485263) (lf 1044931877553012784) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 10268876933) (lf 864780749256523806) (lf 10268876933) (lf 10268876933)) (node (lf 11363716799950966112276) (lf 8264961087021922041886) (lf 11363716799950966112276) (lf 11363716799950966112276)) (node (lf 9003002018649834406036) (lf 9003074032256896827400) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 113643749955258445950943320) (lf 1153029265336860732) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 1351843) (lf 92369177608216) (lf 1351843) (lf 1351843)) (node (lf 1126002723126591642) (lf 6863008546213539004462) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 6510321741) (lf 9445795896623801139220) (lf 6510321741) (lf 6510321741)) (lf 17248813248)) (node (node (lf 128105521160357) (lf 116560447045686) (lf 128105521160357) (lf 128105521160357)) (node (lf 125908377247941) (lf 954875279242330188) (lf 125908377247941) (lf 125908377247941)) (node (lf 9003074085041038983332) (lf 801731997163995174) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 3227973)))) (node (node (node (node (lf 1597579) (lf 3539285) (lf 1597579) (lf 1597579)) (node (lf 129205167055019) (lf 113263120072776) (lf 129205167055019) (lf 129205167055019)) (node (lf 48933166948361) (lf 1004393987374891044) (lf 48933166948361) (lf 48933166948361)) (node (lf 8121032745) (lf 7674638261661448142890) (lf 8121032745) (lf 8121032745))) (node (node (lf 13624270987) (lf 11275624488) (lf 13624270987) (lf 13624270987)) (node (lf 3288719401) (lf 8265042148516679974936) (lf 3288719401) (lf 3288719401)) (node (lf 114912858267791) (lf 6125057697579801018376) (lf 114912858267791) (lf 114912858267791)) (node (lf 7315726385) (lf 882803388063383602) (lf 7315726385) (lf 7315726385))) (node (node (lf 3825410069) (lf 95668451344430) (lf 3825410069) (lf 3825410069)) (node (lf 1107986675685277862) (lf 918821193455861790) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 1826967) (lf 6789194530728616263694) (lf 1826967) (lf 1826967)) (node (lf 7852630077) (lf 1153049056546455614) (lf 7852630077) (lf 7852630077))) (node (node (lf 100616656707719) (lf 112160789856286) (lf 100616656707719) (lf 100616656707719)) (node (lf 34638576148527) (lf 1008901982096457774) (lf 34638576148527) (lf 34638576148527)) (node (lf 106390194929471084095537232) (lf 7674638258362913259556) (lf 106390194929471084095537232) (lf 106390194929471084095537232)) (lf 3490079))) (node (node (node (lf 1613957) (lf 3514795) (lf 1613957) (lf 1613957)) (node (lf 59927477723173) (lf 15033368672) (lf 59927477723173) (lf 59927477723173)) (node (lf 119311039013001) (lf 1004399485335765034) (lf 119311039013001) (lf 119311039013001)) (node (lf 16040960235) (lf 882798990016872490) (lf 16040960235) (lf 16040960235))) (node (node (lf 81605370723245044522893318) (lf 13423108168) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 102816619585683) (lf 6862945487022662680606) (lf 102816619585683) (lf 102816619585683)) (node (lf 5436448841) (lf 765686707604766728) (lf 5436448841) (lf 5436448841)) (node (lf 2007157) (lf 936849882932019256) (lf 2007157) (lf 2007157))) (node (node (lf 3959676955) (lf 954870335869190202) (lf 3959676955) (lf 3959676955)) (node (lf 8120705081) (lf 8264961092519480180776) (lf 8120705081) (lf 8120705081)) (node (lf 15101272277) (lf 9003074035555431710734) (lf 15101272277) (lf 15101272277)) (lf 141304358953199)) (node (node (lf 26940786663433) (lf 11275272232) (lf 26940786663433) (lf 26940786663433)) (node (lf 4362592313) (lf 8265096208204882935862) (lf 4362592313) (lf 4362592313)) (node (lf 1990887) (lf 8707691955289546227748) (lf 1990887) (lf 1990887)) (lf 3178801))) (node (node (node (lf 11208417415) (lf 3252619) (lf 11208417415) (lf 11208417415)) (node (lf 34637904994343) (lf 9371702677753190219800) (lf 34637904994343) (lf 34637904994343)) (node (lf 15772278987) (lf 1044951124375568440) (lf 15772278987) (lf 15772278987)) (node (lf 130307833233580) (lf 9003074050948594499626) (lf 130307833233580) (lf 130307833233580))) (node (node (lf 10403094675) (lf 17046683715) (lf 10403094675) (lf 10403094675)) (node (lf 7852154901) (lf 6862972508620426952734) (lf 7852154901) (lf 7852154901)) (node (lf 1990867) (lf 1062924286098374664) (lf 1990867) (lf 1990867)) (node (lf 8121147447) (lf 9003074058645175894072) (lf 8121147447) (lf 8121147447))) (node (node (lf 86441664369572064459407374) (lf 1144024269602144328) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 1531963) (lf 8265096200508301541416) (lf 1531963) (lf 1531963)) (node (lf 2056413) (lf 9445534687845413175316) (lf 2056413) (lf 2056413)) (lf 1056889)) (node (node (lf 92919941079177) (lf 109962840309806) (lf 92919941079177) (lf 92919941079177)) (node (lf 1630403) (lf 7822320312737077985344) (lf 1630403) (lf 1630403)) (node (lf 7852564517) (lf 9003056033251550101540) (lf 7852564517) (lf 7852564517)) (lf 3506491))) (node (node (node (lf 756688309476966532) (lf 3539325) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 131403519221931) (lf 7822239225953552613400) (lf 131403519221931) (lf 131403519221931)) (node (lf 14027432133) (lf 134154579509310) (lf 14027432133) (lf 14027432133)) (node (lf 140203773255855) (lf 1153018270220517424) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 954846693886673028) (lf 1008913529518686238) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 34638441930791) (lf 7379535385880762466334) (lf 34638441930791) (lf 34638441930791)) (node (lf 974937) (lf 6272631653468280750094) (lf 974937) (lf 974937)) (node (lf 113643749955258445145505848) (lf 1153035862406725692) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 1351717) (lf 102264782405656) (lf 1351717) (lf 1351717)) (node (lf 4094124077) (lf 9371765740242601426990) (lf 4094124077) (lf 4094124077)) (node (lf 761933) (lf 6789149506826970382372) (lf 761933) (lf 761933)) (lf 3350935)) (node (node (lf 128104984289417) (lf 105565599039546) (lf 128104984289417) (lf 128104984289417)) (node (lf 8412670170696942895236) (lf 1008922872817385556) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 7986798631) (lf 8707691956389057855526) (lf 7986798631) (lf 7986798631)) (lf 3424585))))))
set_option maxRecDepth 524288 in
private def p30013 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x40be2cd902ea133128406a509789d6205c40e8877107e218c442887d0dee1ccc3458720a12b3dac43150938d8e1bea7cbc4db1f2d42462a48134a11f0c2c3e8c3690fa21f6e43b87daa11b1c14820508b806602ba844d08306151f3e44187cea10f166c0858f4aa087162482146798cf241fa842c0930049420e7e387cea1034124430482191062084284507f8dce1bac2e84f9589b63e523f7c7f10fdd41f607481569027215c409507b8d8a1bea7a9c6df065e3d4a83cc61d0caa3c0283bc5390c3a1bfa81fcf79207d414e2c883b120a541d60a0904ea0e714cc261859ea07f0dcc1ba82c1207d18b6304862ca0e33d24012506f81820092836c505084d3d562cd8f548a3b14742928f549fe3136c7f8506b85de36d2834c30b0fa7219c3e95025a04a2202833c5990e8615bc0b050658b323d2a831c70f0e1a1742830c5990e221d2227bc4db09ed417e2f1865e89e7136c279483d907e20f2043c40b0a4d02160428009010d4176301905b8bc618b282cc6790cfa174282bc70906fa1c9282ac2bd1d39414e3388736a0a30cb4185504f8b36045c0b0504d8b0a055a3eac7f10fa940ae8158816a0971914112504991062202823c5910dc60e5c39a5045829a166c7aa83730222045c163504381f2055a820c5910dc60ebc39a503f843e174281ec1a3064940ee3718397204140e607b80f3004940de203844ca06b21dc43a481990321c944338878a0670af417b503190ce2062817c1171ea940862c887050ea6408439a902d90ea40ae43b88849ed33da443a5029821e04d23cfc83f0f3d409e41e883f10d5409644187e8a047043c3768320a0431d4c80fc7050e4940760858f548ccf165433341838062060a80dc5410b1213d280cc58707e213d27c5c09705123e2a80bc06b0f571eac43787828c27184c3088526a02b1c44809c6ed0e853f360bc86131f993fbe0bc8357062e149c3098fee81cb17142e480e505914046435879b907e1e6a807c5e30c5540362f2862aa01708ac32f50098c56401e2df86cca00b17143664fd18c8a025c7e84fed85fe17f47f650018c124002050c0a10ae1400e2e2865ea003016c0d84fff8bc618247fec1e70c553ee60be8fb89ff718ec138808b04253fe6140860903ce3eea7fbc0cf00b2149a7fac0e1058705f41614ff3811609a41094ff18b0213da7f7c061035910ae21586289fdb05c40db827503253f9604e8fe49fd7025c0574fe982fa1adc1634fe782fa1aec16347f990661fe27f2c27d04493f8e2f1865c9fc3211c3d04fdf88f6121c2b84fdd8bd61b327edc5e50d993f6623c85709faf090c1134fd5881600927e9c3d709ca0fb27e8c24b044d3f3e2a085269f9b01840d74f7780863dda7e5c093019d3f2631f865e829f05440a780249f4717a47d14fc7910621827e2c7bb0ef63e1a7e1c28700b608942de81b08f7f1eac43787bf05513d0e1158fa28f3b05dc7a147818f021e720c5c1770bd2062a7e0c5ef1f7f05dc0c5440187ba10027dec0610a4d3eee02d81ac830f05dc0c34f8982ee3e227dcc0e11f25211e43787aa830b05dc0c247af848e3eaa0c2c22b030917d60bb80450bea062a3bdc77b0f5d1dfe2d8877f108d3ede31c82109f6b19747d9c6410c8615c27d8c63f0d05069e2e88025034e174401286ef1f5f0464191418d82ee17cc35b818d001a0b1a3dcc8710f713eb60ed8fac9f37076c0bb827b1f5e06242d985b51f353ebe004800b035a16f41124fad849a3eae0bb8185807a06127d4c14706e53e9e2f98fa29f4b05dc0c64fa382ee00f40c64fa187ba01142fa83fc9f3f0f7402285f507fd3e760bb85e9030d1ede43787b69f3706b400982249f33144c1914f978a823e562c484f68fef217c3fb4f938d6e0b227c8c17703093e3e0bb80450bea06223d2c85f0f493e3632780a3044d3e2e32582249f130b0c162800d0b6e0632333c5810a7e169a331c6630b6a199a7c3c175009a09a40ca40d78c0618a206ac0d50026035a662cf87097e33127c3ccc5096a287a7c2c17d0286051c1644f838d9228ea674c4bf0c3a3cb2662ca290972287264bc04b0bf60652649c0a30ae132362f286ca9587027c2b8426f958609bc64b826d198909be13c826f19192b0e65f8c9304e233a2319c6331586187c58c4acd90d2200642b88008c67188430e8acc8c6318cc2d986309f03165426d853f0a4d3dfe0e081b519553d862ca84c708b212a221cc5971ec110ae21c842b0a4d3df632682249ef7191c3404f798e2a1c4c2e8444f82960092224c44f0a1e11227bbc3dd09e217c42004f7582ee17d40c646478c92191c2b8445f88be15c432384ae9ee7152409b4f71828605140124f6f8a9204e27b6c8371ed721dc40b4f6990ee20da7b3c461095d3d960bb817904111cee2cc85270e7615c27b1c597080e116426284a89ec3101c2564f5f880e165426484a89ebb1c443a24f5b8b2a132c2c185a48d131c4435d82c88d0f192c11443718d1216f4343413b844208940a3864d0c9e15c2098c13b0a2604c21b7c3710ade0dba7acc1110292059a7abc5e50c513d560a681609ea70af41854f518a7a0ce437d4f4f8d261a347804f4d943228fc2a5c16d134d13f626a84fd0a9613aa7a5c14102c13d2604a80990ae13d1e018802b19593d162e485b51e8701040c64f4181c20b1a79fc1710305) (ReplayFast.packedGroup 6 0x45be2c58f7102ad1af616086bca21f1b8c887506da1b620cc836516d88b212ba8b5c10b02c945a62928138a2cf042c09c51658aae11ba8b1c10d2205458620384cea2bf0f8c35f84f2a2bb1484257515b868a1bea8acd0b309d5455e3348732a2ab00fc1fe51538d763d028a8c8170e41453e04980aea29b22147b584eaa29714940b051498b0a15142d346378c6e1df28a3c655228b11bc2ab8720a28715f407686c909d545063768748a27f0144040513d8ebe1c14899c6db226544ee3888742a27314dc0768f6ca26f19c439b51358e0a1cca283c5070df544ce337873287ff122401f83fea263155c399512f843a0dd2896cf49015d44ae38286db0e6544a682090811ea1449e01a8080a24b1c442b851238bca3d5c2df86caa24300cc05780130101129632384a508c5447e0538024a23b00e41fd506d8d861874836511b8bd6197a089c11902254466403846ea22f202c40d51158f9e3d4a7b6c5751ed9444e0888024a2231b6c887c7050e6944362f883fca2174254273510988b2129a36ac67309291b3e36a85b70d9d43962c285a6a187175c79f50c18aea1d847b6c6c30b3e3db427550ab8c1e06c2417c6470d091df63be882ea12f1c2c39a50258dda1d0a7f9c5e707f93ebe0cd8322833f067c7d74fc39f861bda7ebc7610d863d427e1c50508493ede229848e9eff010c1fe4f758ce20eb439c4c978e0a414a441c035007213d243bc11910e3015c293486f8ca21c82089c1130049219e2bc902490cb1d54860485f8eaa425a09dc17b0275217637190c290b71d54855445f8b2e117a42bc03d1ee9213617890e4830717840c1484b82f63f0a422c17b1fad210e0b98ff2908306fc7bf483f838e325a3f8c1751f6d06460b98190832b05cc0ca419982e606620c9c1730325084e0ba8212841f05d4107421182ea084210ac17504290fae1eb83ea87db0f5c1f643ef87ae0fba276c4d509d912462c7849089d7135427544e789aa139a2cfc58d0b3d1cd62c8873482bf164c0af47378b221cda399c5910e6512562c78494891f163c24744938b1e124a3f0c7f10fc11f363f887cc905720fc4154823907e208a401c83f1005001e42f8006905b21c441647f590e21fd23d1c8710f45202e42b880a904b219c412483390ce21923e4c8670f9120c643b8830904f21dc413480790ee201a3e3c8770f8d1ac644186b09053220c41447d991061f623f3c7e710951fee3f387fa8f2720cc3c9478790661e1a3f2c84d0fc91f5e42687d68b6321bc2d8478b90de1e2a358c85b0d6120c642e86b08b6321042d8482f908a16c2416c8430b6115664178558905720c42ac482990561562413c82d0ab114264138508904b20942844823905214223bcc8230a11001e3bc8006a20f17ec0cbc173032d41ce2c6907281c71adc0718311058d441608581608e73164439c4f518dbe3d4280dc4db203540060bc90009ff705d47fd4fe582f63f927ddc1791f753e2e0bd8f8a9f2705f47c94f7d82f63df27aec5991eb93d9e2cb8f668d1305f4344468782f61a1a1ffc3dd07fd1af626f86bc81cf1384073418982ee06220d7c179035d06c60bc81b0844305ec11045ab8b2a16aa2d3c5950b4d16962ca85a4835b05e40d641ab82f206aa0d4c179035113ee26d84fa89eb136c27a44f989b613e2231c3e108c50fee1ee83fa87fb0f741fe44a98b2e12a2207c3df081d08a60bd8228844705ec111422782f6089a112c17b044912ae2cb84aa894f165c25344ad8b2e12b2257c597095d1d262cc87488e8316643a047458b321d12164c17d05910b2e0be82ca858f05f416342c582fa0b127a0c17d1e8105962cd816482c3166c0b047438b321d0a3a3c5990e8d432e2a290ca9fa305ec7e84ff982f23fe27c6c17b1f193e6e1208f9a9eb715147ad4f598b363d62881c0252072042409951018b0a16a62ca85450b5143fe028807f0016034287ec141022e059e2cd81669e97166c7a550fb8abe055a204c4090a4d43e600a80fea1ef05340b1c59b02c543d684086faa1db166487650f3806601fa878c5bf0c5543be2bc87050db64092876c1171e9543ae32a8ec2a1d3165c2038526a1cb0bac1798db6a197165487247ffa1961ffa873c87d101b20fc4064817903a21f23ccc8170a0e21dc3cc8122a1cb160c26585a6a04b14d43b09024a1c70cdc36f86faa1c321d439250df8b0643762638488a04b429c3924fc7a04a0f22407cfc7101d436e43387fea1b31bfc4308881910616444408734a1af1c2c2c883a30dc61cd286ac3370dbe1bfa809c59b202513a626a84e8a1a716542d450d1880a109a867c6ad219b2194865c86710a51df600388330ef940562cc9014a19304c4099810f06ad42f685e8868903b20fc40e50c78b2a151c2d450c59106203a860c5910db64302825c17b2095430e1d690b8a18319c43558739217f4124427501989b6406285ec6ab10ab215c42a501d8b32407285dc59b203942e60c7830ca14f1bec43ad0a710e942de85290b5a06a1faa859d0950df542c622c8570a15f187421250ad88a215c2855c57d212d404680886faa15316543b79014a14f21dc431431f84f60c7618e8525063d425e38286db09aa14bc3619096a14b1c2436290a387021c92836d06d0ded428607c810f0a8604d284fc55f0ac20dca84ec4d50d8613aa84dc40d0105)) (q (ReplayFast.packedGroup 6 0x473644686c50f021dbc1aa858521a614a455880e9064e26244bf857d23a1471636f91e2a3631c3c3a44c0189d6473c17b4af597a60af45df488d869e27ec5588a0b057a1b3c1a78ab11fea28ec1c086c91d4d1e5e3c0835523b241923c0cab106aa0d3c3c08ff501d20c9c4468797147529368198bd68f2f1b248e44781956203a41a783270f021e5c362874d239a27f43a685850e96434c294857d09d6207c3e6903314191e5e55880e906aa0d3c19391d30db6478c3cb8a4d0a7a29fc36291d4949b0c9c07491d30db6478c38286c50df6475443090490e6a0ea48ed8af4902b1b148e24797864e03a436d91e30e0a2ac41aa834f17562a3452686c5028244a45814781869e2ac41aa80e9064e1bf43c081410f2e20548d886df23a64784526c7051562293240ac34f06aa03a455887970dfa0c9c8e988150d8a0e048774a4d8d8a477240ac6db102a435c443883320f5205640a91df177d1e5e19387968f031e043cbc7970e9a1d845ec47978f2e1d343b08bc48f2f1bf43a6876118022adc3629033239e450a3c0c7970f021b7c8fc47818f021b1452651f98f2e1bf491191d323fe0e8c90347978dfa474c3cb91f90af215f49065223820e0e848fc85512446221c39a91d2a4471f4c7a947978db61e5c8d8521f845a08ec11c8e44a42b08cc11a8e78a1f3002487c52138082482e2f98fa4a3ef2b7c56ecadd07620e9c5764add95ba0ea45bb4adf96120e8c1d78ade96130eac1cf83ad1611476e0a091daa3632ebc36d91b0949b14d436f91f323ee29349118a8c949b435c1d18887244a1f4c5268107239547de90a8b26902b1b1c5df479787521e5a3c0d1f7243e2eb45478bd3160a2f64363921322511bf629a921e89db13542768815103e3dac410878110c6048c20b86fc8f2f2bdc57a879715f546c65d68bab175e1e5e363920a8087010c20044fda1021bfa276c4d509fa13b491381230f2e1e04410886d2361489e20a84211042218437e5225820a05ac7a98b270fa6221c86b522382d62c0a910c107020a294290fc52f0a7a2aba90ec57b09d5486e21e842f0a4d181e30386050a4d48662ba84eaa42f17cc36851178af611bc88b84eaa42715448ac521182d62a0a907c16b14d9482e3ab91f282eb05d41168182a0d708cc11c8e289d733ae4905906b1d51482e16c82dd1ba13ae66f38eb91e252206440859ea41317bc1298fa4a4031b6c90751f38aea45628f5c52f0d8e15ec8ac4ab186aa00ec07f80dd1eaa03848f991eb028e03a41a7832706e60dbc2b187032422085c55851ff8afa482a274c3e509d1453640b901e956347fc52189a7156215f451d4ab18d9e45345588a8314da1b241d783891dd9453651d8f83229a27ea8ffd20923fe4804909521582d62aca909ca4d164e2bd456b86c507123d4443a901ea41315f49045211807603fc270801b02aa03a409d904b015a48445fb857d0afe480458d4bf78afa15fc5fb5211a422290c36789e9145e3e0c4fd83ad0caa3c82908d20923ff14bc8ff852f23ea483e36f89fca417482c36d86df15f5482e29791f4a413268c900ca3d13ee482c4c4514d8a62453484651f9a3f248049068535241148365578c01177e2c8c382920b8d8a44a2904d20702d648145595207964e481636290f58e0a43d439a520394fe05ac57a52018db61b7c5e051f98a5e48048fa86db0dbe47e40b58afaa40314bc8fb91f4a3ff1b1c36d9158a3fb20f42cf51fb8df6409e813859ea3f31b6c36f8a84a3ef1b6c36f8bc4a3eb1b0c8ac51f386aa46a407091d6a3e326344d3816b147d47be35c8f40a3db1adc7a051eb8e960d540a383d105620abc01d80ff003603848f4c3731efa0dba8f3c3890cb63c2a825c24b20953ae616a8eb8a3cb085c1ba51c384361742446c6cf15621b248e147d58faa22328f1c52f23c31b0c8efc57d22b147760748355064e475454691291606476e0b091d98222475e01d80fea3ab40cc86b90490f89474e8e98ab317822f543628f5120661f3443651d38a5e1b0c2be915909d61b7c8188baf10f242928e8d03309d6473e40e87caa39b1d3451e51cb87463d4a8e4c5312286207c3e689fb141640ce1c09032a1f715bc87d51c78a2605828e1ca910702470a8e2d0a7214941a63719069110d470e54191c1857a3a9a8dac07d06a6043c7b751a9828e46a21fac3f501fa406a222d1b5088922064408834a37f0b0436951bd8ce21ce2425c09d109516c62d887f2a3770b441b451b9812e08928dbc05521e546d601c8400a3670f842b8515b8d8a456a8d8c4130df946be36490a2a35b0e9c89b51ab8db61bea851c7092145467e376867b233d46a63888372a34f1c1436d87210dee1a2c39951a585061a128d1c34b0c3e1c028d0c58b0ae1467e8318742a33b1fec3d4519b8a8e465a33bc67b0cee17428ccc40f0a4d465e2c290d2a32b21cc390519389ce445c238488b901a222a8c8d0950ded20a63848828a30320cc86d88250dfe109c08083272301208e411886aa31f041c84686e3231b2094443518b8d8a3c4a8c4c5e5200e3d5a3f0c3690fc221fa8c3c6b50d9946160868082a3070cbc37d518180ca04e28bfc407094d45f60878138a2f701cc0868132a2f3187c1a18700a2ef20cc86d8fc2a2eb01f4098517388a620a28b8c5110a4a04ca063c03f07f5030606080c70049) (ReplayFast.packedGroup 6 0x181630286f0a12f1b6c84b52278aee167a912c5bb0b9a1b32911c5b90b961b328e3c5770982167a061c0c90186009227cc561238e13e2022c041008a13d2910c5b50d0948360d886eb0c1e1d22904c58909e5446688c8836a40f1624558508582223d2c0a080fd022a42140b151f98afe47e2901c557091d47fe0b2856d0a4612ba8fcc7050caa14fc2c090d30e96199c2588453227a2214403903508d6457c390488b88a619bc237888b0e65479e35b8fdca0df04448a38f4b0282058c07e811520dd477e36685f109e947762af856106e9476e3a6870521031bec8408732a3b3118401250198a8240628eac5bd0c51474e01d803f09e9454e1ba915306dd113e088816502c6045422751d1a0fe1d1a8a3c5891e9604440a08513022a058c27a8093007e009289cc03d2411307638487249557024c0694881a0c619e63a186790e8916c6237847108aa16c41f647cd8282162c0ab47818e162202332c14d06e505262898523089503be1aa80ef02921bf433287cd15561e0436786c701da0c9c2ba84eb1ed6218c3b091390e0235e41e586a31aad2aae3e6866502920d5407786fd069e0c9c8a38c1d079615d436386cf23a225fc2ba874b155547463a58a770702428c73e887d10f220f4419859f0d461c0260ec7cd02921d841a783550f9a052407786fd0cca451c36391d10dbe30728e8c575064e0d5440a897ea28f451c3c0834f028e0f4455882b1055e157c2c5909f06ea025c11280af0b8a003416351478f9a19942ba81490d8e0d5407786fd0f020d3c1938ab10b16473c3a5859f106e20e4403903510661bec36f914714f5473e2608984983b307453b46d18b8a1b4260ec6cf0ec20e047894b73a1ae1f548e546658f9a15e40a487610d8a1b3c1aa80ef0dfa1e041a783270cca480c36f86fb10d620f42cf8b731562162c60e84c1154d30760b589a296e7480c36f85790ec21bf48e7816b16e519962bc876102823d2c088816302ae149408a8665140e205436f89f696e729fc5468aab8dbe2052332c0930abe0504362909f06ea05f416385c50b96009401980a9044a0a2c83089d10712338c6b590ef023a2aca0a4c665147504460a4811102c123c63a583d08ccb0d543c080ef16e6307436486cf1562157c2c591f1155623b447881471eaa2ff4822811502c616dc2e28093004a02a43328a6c983b1e045b986cf01de0d541a780ed028e1b246b5838923e23d545fe8ab1022a058c84f82c7012605f42e58025015227525b9c78106aa1b24367898d01da47545054a4d85b20c2a40fc2bd160d1f36077878106aa0d3c60e832717862ad48f88bff0a6203b44b7897102821b3c3649143103e1f345268f5517fa35ac08a81630712024c5b980a90049199633291e6983b03bc60e8a388cb7196c5ce51c9a33a0faa60ec34f01de27e460e80ed0d9e1b1c3c08d6b064e1b7c1c491e301de274c8a5c74b22270ac41e85067827e0e0438487d0983b0d54077898a97fb04447aa4b9d8df621d43954aff8e2214743a14a9d8942133a545c453092523be163837291d715ac3a2482b9eaa208e08a91128fa30af41d087d10dc91f7e297853915391e5e3b787968f3f2ff43398b9c8f2f1b8486985110a26419a394c8230dfd1b862b0855f22961d0a31bc7090caa1c9a276c0cd02c503be1a783550f021e5c077863709da1b3c37046e5820e474a370c2bd0d8e161455883810dc113b68c9858515620c9c367852f09aa1b7c36384ed1492164c083875f0df62184431904910423dac8468a930ede16ac2d48a870dca10142638a8a89db1b1c29786df01da041460e91e309da1d2c2d491d115fd1b962be914309ce2a1c1f28a888c6f1e048c9863713451b860ab8ea702860b0a31bc7970f021614558834f02ae050c1618a0706130af41d083811d390bd62b7874281df28ec1aa834f0f021e5c3648585064e2ac48c980ef01da47220afc2c30286055a077c4d5244223bc4758a9114a20af409f83a10b2615f4364870907020da43ee87df0fb21f243e9879f105621cc81982f506120c2c0af872901de03ac37086e5011a01342ed8636a3ab0e046b54797869e27ec3cb834f13ed47062bf8814a327161457ac14102ad1e5e3c085850f2e2ac60a38156911b15ec1f291928f2f1e04367834f13da1e5c1aa834f12f91e5e1c086c701da35aa3c0c7810f2e22345588355069e1bf457a91c123aa2bb45238af70afa1d848a18817214947561a78355156222343cb8af523821bf407489f90aea1b1c275903110f215d43b090a502d629da8e0d203177d2bd61aa888d0dfa1e5c367834f15623fd407483270dbe47048ea8af50ec215e440a816b15192bd65e98af50d8a0e0475351d5864e1b7c361857d09d6207c3e691e30ec240cc50451d387423d4a8e0c6df0dfa47048e7cb23160647363b085791029470636f857d0d86478c2758761103e2c143e690328f9720ac43e4781911a1e043b783550b0a434c2948797069e2ac407491c1132e1b144cc832720661f2c40e89a3228625d28e0c5850f021dbc2d4888d0d8a434c29486cf069e2ac47fa80e9064e47348e791d3070247028e9ca0723a31b7c08185930d8a13b450051cf93ee27b486985290afa473c8a151cd911a1b143c0876f06aa16148698529156203a41a791cd14fe29dc2be84eb239f40c443c875f2149))) (q (q (ReplayFast.packedGroup 6 0x450e2989142830705c40c152ad8b22216a629c53f18a5476638583910e693a5e1a8810f1d2d1cde33792030e6d1cd636d8734895b12b4255840d23b14aae83984c310764aa642a86ac9f9f136c7e750b38d8642cc27352a7896e101424744a589b6162404fc571013e1292853c6db214e407a952c057085a103a946c3dd0b9616e42c4928ca5471da43b08952a5430df431b529fa53e4a8417282ef1b7d4a867618f0b05d2372a94fcedf1bc60b8478548198d9220628fed1fd10f94a6e295857d0d861d8440cc81909d54a5e2bf9144a52b195432b8914a2a3217c92a8ccb252e454447092950cae195445280ad118d4a561ee8961119e236c36192950a9237f494d529591b617042dc862925294a6e45885cb00460b1c83391a9116d256e314895b1e69454694b885f1996495439683dd12c2171c2e785cb0b8216e44b388d5119e15e4295929b22a231ac41a88371072412481a8833253e469c46d529f87ba258494ec6c9119d4a6e1ee8961119e171c2e785cb0b8216e44b3858b118e1dc446d86550d863cf294bc85f07ba332c4b085cb0b721b4a86fc8851e7740d43904df58caa222e25a888a92c316246fa485f8b9616e4366885f24aa171c2e0858512c24a5c32a85a90ede1a0446d88cb11c21b1479d496191b6258486ed0cb118d25862dc85c10c52495436288c7015a229432b929490bf49542e085b9253218a44b0929b0d8a217a4b0d299252d257e1ee83e121bd217e3af83dd25260044011801f0032164c2c290dd12c2255c2be852f0c3a3ce4792876f12be1b6c42f86f701d221845589049127a0ea444650dd87ba0f8486e529b87ba0f8486f8964a52f0f7494992550caa4a5c4ae896b07ca1b2479352978d8a4a5a94cc5450992439294bc5b90b8218a432a9255252b3cd430e88c2a52714fc2c084f29e7719bc79d529187ba172c2dc853f0b024a32947c3dd0b9616e42a1928d8d9a13ca945c7170ae149562dc85c70cbe48fe056865ca3ef1b0c62c515187ba0f8425884c10912231a860c6c7245a497c16b8ec6a0971a0c2574d8383e20622665c8d502d6225265bc4ef0a4d32ce2bb923e908332cc66588411b06072465b4ea587ba0f7c2a4844a9bfb166426e83df1b9b1bb46e64df58a8637f2665ccb3199636840dc8df49d3307cc7ce49678eca259a6e6c10f0a4d36c66d88dcd1b820b547624dcd859e0b346e64db19b623a641708ea492db3e941588fbe92cf17443af897092bf259c4af83e512d9211604b88448fff12e486887ff0d59411e888865d0c821d02635c52b0b3d31662be915109d5314e2c084f48e571d4c82347238e4615443954c4d8cae1aa2622c535218130fe04e864b24a930ae0b58978984f0ebc1d48b649847309c6158c450472308a615c22f1855309e6268c27046630fa628c009002602ba61bd28b186e08e411f8c58986f309c11e8c36985b30b4635823918a130be6298c2e975f0e0c91d4b7f941a0e844fe4b098b32166c8fb8b7f20962c241d28baea09716642cd8b7f161247dc57d4c6d812e412a1bbc17d02f60dda41fc173107d302602a807e980f301c6044c5398a608e46364c2b845a30aa945cc73189a08ec6155289812e0882943c60903554a162f481f9006e0622940c1ed250131563d3878700d130ce3c387a6981b07fc15c45638aca158c8f24c07980e30340e48c32980f072c60341a58b8206940124c09984e30240e88c54852701540288292a5072c3c1f28b0aa503182493fc055035d49f631c8212980f075c6034b8d8c1e06aa5bfc5990b3647dc5758b8d16fd49ee3a68b9ea4f300d40414c3d80aa06b261dc0550351307e61d9279183e072c61e5279838206d46194c3b984e31540dd8c3aa4ef49dc56783ab168549de1d883ad15792cc6598867116b949d6025926aa4e7183c0d641978096065a938c63b042549be026827724d52e361d08b8ca4db0484034526b8bfa06528fbc5990b3647da934c09301a1499e02880d0a4cb2644931c9bd02d625da930c60f1f75497e17182e71b9d49766e18edd039639ba6e9cdd305d23c7292dc09d050e089292cc0291e7d495e030805b095149561458224a4a701ac6acc7fb0f11258e4b18d5905da36aa4b1c2d705aa350a4b0c96312c20092928c6db0eaa1cca74bc5470269366e17382d11b3536be74b82e705a236ba74bcdbf05b63a5a888c63f0cb922363a6911081bf14b4446409b81be026c012524f8af2167a8d6c70b235908a604b8228a49b00e42f3843b07f92d4e30f861d16a5295e1a1832f068a295a925d24b156a0cb45e1524b865e0d1454050818db64202924c2ad0d0548c613f82249bfb03e427a4cab9bfa36f46c181c3195537f66fe81b7039a32da6feccd5037237f2659ccb3039607040eb8c9e996748c40e881bb196548c69188ca29c4338847218dc9045a39da710ce21045e08e46c94e219b4208cc71052478c9646e2922c15d0c6548fe29a84c1247d490e0dd81c11b39256e4b8861d12b5490630b801900220f74487807f08961874483523f8ed647ea91ec61d1e0d48ee504897f02d6266291cc0ef06b548de13f92358c96088a919c07900e60092918c1c71af92be60f88f90903f207c57c522f97ae0af45e1522da45a48bc6d982eb1a8148be17482e71ab948b674d8d5905e636aa915c5ef030d48a62c0853f21a5) (ReplayFast.packedGroup 6 0x2d22598c87d10f6203442a846f0d52114c5984c9d823e048464e53739d9a05746955371849e198a931c345068629726bbc6551b5e15fc2328d77064e03bc36786c524c63cf47ca866304964db2931c6c50d9e03bc19383cb26e23a2c7ca926326da0a8c14f89d3042e279a9b8c6c501de198c125936d26df0c9c7ca536da3ba2ac29b5c6c51f224af66ba8f0b1dc30bb46f14d778caa36bc23292bd0d9e0f549ae8ee11aee3cf408f86c3155d4af6232877126d62ac48d491dd079a025c12180af2462003495e536b88ca36bc32a936726d2262c36293651dbd4da69ae83cca6cf36bc367536582b248ec08f870923ee28e29b1c2431fd54ca69a993369b5f36bc29f92290cce3fc462992070ede12c435f83e30caa439c38487051419439e2bf847121ce1c826d7c589156219546d7846526523c340ac838124754ca62c4935526a61b347cb9328a6c31bb43a351958e124b2c8ca535fa1be22329aec2510cc54d6e28685709f2b056491d92630e12187c97c87209b5f16246d792070ee219542bf84651f2a4d6c7cb84fb09a645542f38ce914454d6e19381590d7e48ec384872110f220cc27f861f24c60d3c9acd06713f136be6d78770a6af16647c680970ae21c3c1134f958b124d5432e870f1f294d562f585ed09f53e569a986cd22223e542888748a6a716dc2e2865c9b5f262c9038daf015216240ab85990caa4d4c9a88f9720360fcc1ee86cd0b9a1acc7b8840b1f9e0464029924b1ac7358c08e8cd6a6a709441e64daf8b12055c0a281430caa119433180af007a00fc1fa84fb26a23e4c5358daf1ad14d4623284d3068a3b5c9a7c4bf144529ae5358383151d4d36852934b8c3a4be29a4c2ed1bcd4b2e2c992caa68f1b7c1978814a68b19141115343868a20529a0c4b3244d4cfe2f78fa4a67b4b9437d421984320dd2986c57f26194cee2f98fbea6731b141a281030a7a42941c0887d10f21e6c3e4883302460bec27f89f903a20d3c4de52058db648125b4c38116d13e862c48f971f414cde2f586ca9c53392c71482391b314cd620684aea667419c91d53318b1215c25b4c38916d14cbe2c491dfa3be3e52311c6230af60f94755532d819600928c1c6df0a6a460a2aec55d0ada055a995c255015d4ca68aa84faa64f044c874530d8d8a4c348515325a1462a4a991d14314794c860bd82549f3314447cc50978752425a98fc16b12f9497e0a08f4b02c6024c92f516188964584224531d8a2244ea98dc6ed021e0d4409881350a924c5298bc0f9262d4c6636f9182a62f25842c48543257e4a3c821803f0be2458c36692c30b9a3dc298ac033079a0c8c989c1e5260f0154041406fa06a3dac2bf852f0d86139c983806ea62312ac257840709a546c688891b10cb94c3e388814709b616642c485710c9e118c057813b23a619fc2889060a61b21cc1d4904911194c2e0c08dcaa61316643888c9306e94c1e2338720a60b0eac1855303a30e1b3416083729f433e8427d53018a864afa3c0c3a90f014bfe07c916325fb220c09952fb870a1b1497492f990ea13fa97bc61d0c3e26d297ac3850d8a1c92545c3c9216a1c8a339c67315154bce004800b019d4bc62a284c9206d4bbe86786fea5db0a9c15289aaa2cb15448b252eb81ea03f401252e98d8a195439152e78db615fc38286c50caa1bdc972c8750e414b8e0bd809700494b8625f8a0ea3af475c0ab4e239b462b7c71151e59cbe3c2c1198de29d5b1c4468cc14723c934266978d0904663462716ce2d1ca63ab41b28eea9c5b4b8472283611c594b861b383631d45442e1ef84dd0a4d3aae297910a9adf3aac6b782df1e39458e4b08543221a4afa740c51322c539ce13d832281cf04240734e6b8a16146409a41a5834a06ba6a8c5bb0b86010c315814889cb39ac1e083bd1ce639f42728d509cd739ac1e28e851aa613947404e6b9ace3b942728eec9cd339a41e183bf078e39c2734ce691cd60f1475d4e6987820ef473452df8816018a96ec5890a864b0296dc05125b300cc04152d78eee44ea96ac549026604d403e8356a5a727e40b68996885b10b47e752d1934605b451c50938a5e424a51ac54912c203e421b8132885b15244b080f9085a04ca413c4c1096a28d237cc8850fb60da2038c77321a501be26a857b104d0006037800100e113fe37c84ff0e01408636d857f0d8a0e1481052cd8af614bc96652cf8dbe0ccc95c50bd8d8e14bc153861f217a45e25dacbb520ce2f2a966c61d07ca442e8858700a59704fc41452c9a0ce27c28fbc52f23ed3ebe376810f06a63eba963c0c51ecd1f2e2c989ed13ea4a84384813f08a61f2a962c38f072a27b2961c10d00ea04ca960c961257e17c48e983fc843b087410b80aea57f03e47ca46d18b6a1b4295ed06125771bb437382c6a57341f48f152b78a8a13242d352b58afe0f9485952b38a1e169a566c4f718a61afc1f18701159a1092958c66f096a1aa2274c57b09d1497e08a80dd0049485630f861d14b1476e4ba816d1315476636d91da8c6f15fc31b47d1827e1f428d1c53d23453db629a8f6c834b05e40d24f758dc63dd264bc2eb24bd2b7e116921495bb2b743968ade8d631d3c64b44d989b21ac2418c4d910611d663ac91d898d715d4635472b8e0a1caa8dbc1e5236d4abe301900ea463192c9184af9806e2be23efc53d0fbd)) (q (ReplayFast.packedGroup 6 0x195407486cf14de3cf43b78319028e3c2c0778edf23ae03841668eb4863303bc32a857f0dfa4d7c1d48319155f0abc1e64a6f88ca03bc9c446fd8caa1bf2535c52f21391bf6506870923ee28f218cc59310b64d7c1d88b868453021c52f865501d215fc18c822914d61c2437e814714de3cf43b891a901c205548eb4a6f8afe297c07480870632195453587090dfa051c3818465261e198a37ec6fd17a62a3c5a3909d212a468a535d1f70e422abc5af890b90f220cc8d149058e1247da379c5e32706403a2d8c14709b31c441ba449b8ee20f3a18cc0870caa119411482490ee20c643318f0b01de3b7c0ac83cd1e420abc0ae8d3f0936051c3888375013a48c4067874900b61bb470d82ff13f1126e9b28a6a863303bc9a8424981de492a114c0870d9d038e716923a810f297c32a857f01fa021c914876f04920c9c1e58ed901c608a49498e8b1e4217d40ae8de31a7e4c8c67b81c912ee270429e937e84530d6c1938667096214fc946859501ea03f42c484db08ca401499d8229028e4c0c2dd8319014a0954089821d09361c0c1b985710626118c24b8f80893719542bf872110fa21e4406883308de13fc229861d0c3e270436d935f07624cf429e8a6e86330c9c32a857f08ca4c94381872110f220cc27f861f13563fac057836f1c46024c187829d051e26b2114d33b200a16542328d7726ce029412a817b0452054c01281a10ae2118c24d8499052d038e1248ed92452162433384b10ede165407e84db0caa0564232834f01c64a4c7858f2107c60e040ae8d3f0632051c8a990e7043a1c0c06a849b0ae10c661f18a0d0e0a439a071c249069e3b64914853f0cce1dbc94680f501fa136c2328f77200a3fa418c80a501c6051c1b7837302f6085c2b58713230e00942d985e50d061bc403b84cd081a3e0402c84ae81c70c9c32a857f01c61b6c382935f07520ebc99e853d14ed038e5bf80e31dd50c66232937b26cd092632a82491db20c6494985f5253d0c6676c84db0b1248a43b786670962092432a857f079a0a6c794814706320ab412183750e061c8443d88550d521ab430e861f16624adc597867116ad0c660a3829b01fa4cec33384b109b6138c32a857f08ca4c941598feb015e1c0c8c3836f22a6004c049872121ce174c15d807f26e621cc43e887b07ae3d1c406885508de1aa435684530cd217e430e861f0de60a6426c8319063616c47c08905080e242a794c29b096219542bf8d771b5e201c405885110f61ab4390861f16913b6626d85890b2a119485692930bda29cc32e86411a5b054c2b84ce99da2057469642498cce12c42ca80fd0b12136c32a846504924a4c1f190e70e063d249a880ae94e717b4321865c84931624914876f0cce03f426d8465215a12c432a857f079a0a6c15882af015e4c94049870326e61c8443e887b101a215423786ad08a61874124935f07620d14537ca6f256e29ca124c345131d038e1c08a0c810f297c07e84e30caa15fc2328ce9010e038c1ad936f028e092475bcf3d1a774d741e842499eee42b499d93031e523c346f285e51e6e187430f934e81c703d4074834f24c6038c0a391531a763cf4331935304920b1c75c4d3ba15a3fa47868eb706e60b548c385f31bc9021e674832714be03f42c484db0caa15fc23287710b32021c69d835b0dda3e540a3871106ea4c2483084a5015e092c69f815d1e4134ee2cc80fd0b12136c074834f24c6038c0a391a90e220dd49848f41015e092c35c8f2120c205742528d3e81c70564999408794be1dc42cc8ce9064e03d407e858909b61954074857f08ca42b4277928d26720d6c3768d3b1f2a051c8d48ed901c6021a99cc159069e3fa48d4926326674ccc5d65263869e419c99c8a809a77166432a857f08ca2d4c31884ff1e36218c434815d206a215469d87210e061c243a48669094a1a940a384bf1799492e79e866322c30ac41ea4ce999d20f3a76cd1a9261205f40124ce994be03f42c4865508ca3b649318ce922c2150427983f3079a0ac44b68663253d458623284d3270e187425f8f33270a3cba674ca5f1db2498c3b8924b0dda03f42c484db0caa11947bb84ef251a33a41e69161063a0c8c0be8fb90d6e3e149848112a2c307940f3916099d3119485684d3270e46246745387868a2a7a987c24b06e93b6652f86551db24e1c3b8858909b615fc2328f95028e1c441ba9309079a090c9875387882211949c38edf27134d4433153878366138c2328f77215a3b4c761934f1b7e484c9a8c2b107994d3e01885e107da1fe43d3838903053b6623284d326a242b49a78ed8a6a3119426993511dae12fc54f50098bca40229c2c5e30c524e0e2de865ca7030ab41e6537b9fd60dba03bc40b00ee112a9b3cd7708ca4c962c28595225940162da9004a15b4d4c7ee4daf8b0a16540a990ad08dd35de35a87170b6a461a52fcdaf1aee4d9c52f4b7f96fe0ea41d789ec94bf4dec07783270b0a055c2b78ab106b6409452f532380a201fa52fc6c50caa15fc9918a5f0db61c14986933d0a5e2a3252fcab314be4c94297887522f14c8e29e932326ff1b6c382933ca64714f44e0932326fb42548bc537b8caa1b14232936926f54d7e382935ea6f73b7c6ba82e31e1540963b79024a6f31dbc1e753779d8e0bb46e1537584a6198a5a1c6df0db62d0a5a4c7090e0a) (ReplayFast.packedGroup 6 0x34a66ee8edb036e3862637d3530de216cc9c14b5184161b3c5a881771f7e00942d985b700ae1bc42938c6f19060b9462f4291a3361dbc03c80d701f203dc31886cf06363fd407485850a8e169c2c9815908ca04e40868bcb014a216c5f88d29055a033c2668b6908e240e40bd86c7052134a62c9885b0d9e2d425f8c1771f7e16e48814b5196a23acc78282d51bbd2f2e36784650cc63e445af40d7863616142a385a723361dbc2ca8465026a04c47358109021a0b0c06b92b7086e110403d89610d9e41342b7912d10be4b8c7b885bb0b8605dc2e4865d0d0209549258b9b0d8e36c45e5868b1ae52f2e8608b9a8c4f1b1c5cd40d780f2151c09a810d25b204c203cc31b0a8e466c3b7859500f2035c092807d00e6082c31380a50562081481c462788ca3fcc3678663079a07c45af420b8b82172c378910a81af0c6c03c80f708ca3fcc2c2854723361dbc2ca81590272035c105862726a22f2a5eac5cb0b8e0f849454bcb8d9e3e94232866316bf195494f420b821a146407b8f651d4a052481c80438086029476c912c81af151c09c810d01ee466c3b785850b4e165410586fd12da40e426680a501ad25b62dd85c30c51035e2918519225a02bc76c809301ae3d9a37ec5b90b8218a2105d3510a8e04e428c80f723361dbc4b6820b1f4a3d1437e496d9eca151c09c810d0a4603dc8cd876f0b0a169c2ca82af099a2f2c5e98b5f015e25b40498209215612ba5e9c3e108c240e2124cbb514de18741244b9b94de19543628f2094df29bc5e0906717a92d7e08685190b723b6481c84610ae101e623285850a8e16540988e6b22f601e403e904d0ade44b4158820510be3dc218dd19b0ede16142a385a70b2a11941a8810f21423a5c09c86cf01ee2d7c0a383cd26ba4d8c1b7837502fa159c2b5871517362f4c95b80750862149c377831b1ef62fc49b182ad229e0a625f8c2b3014a217c81c4bd3a5b649e426693150026015c37780af249212ba5cdc351079a4d8c1b7817d028e0dd4850810f236a0ac40f881ff018e4c5405785f70dde007c7bc4b5f9d2e03dc07980e906a24284367810f0a8e04e42c285a723361dbc5cd90e700aa020c220836496930d441e6436586ca14bc363921d1ed6218c8bc8655169231621b2cb610c3e0d0c3628edc85230a445b0853906862d7c7608e3706ca3a525cdc5471d2e03cc087835102722e6c1e64bcb828a3dc40678b68973707948734b698b820f7c2e383e120952d865b0930d16892d4636382910a722d441a186c524b92d469738b6090b7187430f8b5110b62d5a5afd2e717a90a465e5930d17e109266e98eca840b16ec2e1817902ee18a410240e7a022039c04386cf08ca1b1432a82491e7a4d4c148835116be03dc7a08fc11d712d7e7898d7922724d22148cf3d1e260f54771937105212d4e2979158968f0024057429185c2379a122c0932219039e808808708ca09141aa835107961b3c36280e7028e1dc432a871123520dd414880f702563d042db93531f7e3a2c67b8de3039226f2148c6c50d9e0a44125824725790a4636286cf0cc64dac6ba8f0b007a3b82073d011010e091436283cb06a20d542bf84650ee2195407380e9168e2f4a073c35506a21b3c3628b69014a02a46eb8b53025e0a440a18d7101cd0a4636786c51bae0b0c8a88b5f173634fc7e88d29258600940d285bb22220a42694d2db010601541474b9b8d8a05648868b9b168e057469982d71a51375e9ba8fbf1aea3c2c2db82d7058a3ad25a9cb531ae30b149a992bc96a745445a98d3f9aea3c2c16b8eb496a745c48d885bb0bc63a04099854916a63c146b982d71d652d7e6b88dd705b63aba037c593027e1c240374245a022021c23286cf0d8a1dc432a8b5f028e0f343888375048a3c840ae8d3f048a492c94f82411e8a3f92122c2450cc52d7e32a90110afe021c2328b5e97a72f4c8338bbe96bf0f3436286cf249603a45b482b1055a2d1c5af8b9b06863b425a3c52f18b229ac3848f6b168e498e431917897372f4c1d28b9a96d3198c5b48f0aa49704c49ae929f22c3093457c510d80a2033a873c323063a1ba41645011810e119498b4ff381f225841aa813100fa00e48b14fcf81de45827cac0e91561156641285589eef1b6c38583a921b13d1e2da85bd0c553cde22086309e53010499f4ed98b6a16dc38b4eb781c20b226bbc6db0e6a187c27e4d63881a149a559c53d20222aca69ec6b30d9a16cc3784c9d835206ac02f86129757181490d4b879e163a2c11c8de2966314fc7f8910d18a50ff621b888307f92cbe2f89154956714f40818122951b102c7e744719e3a057469e41a782fa0afc0d3446d88da153c2384a75993a358a539c76f263a434a537c3a9075e2eaa043c6c5010d297e53985ed0ae21c5432e46fd8b6e1c5c9924435886a3fca18cc1a1064908a63448570810f297c32a857f08ca021c11483190d9e1bf4537876f1d6d29be19380e90b2629bc36d870510b64cf429e898894df28f4297909d1ed627044c7886323451bf636783190caa03a42bf859308ca2a3479e8edf0ede1bf401d8a6f10b64d7c1d8815d079a34fc0499323015e33dc156812114e929be2c2814701d229bc8fb91d70e0603841b946fd8caa15fc2c986fc951b11949b44a6f96c20d2c55946fd8dfa216c9af83a9151a0d2c5a243198b0a)))) (q (q (q (ReplayFast.packedGroup 6 0x169c258852f0caa196c8da92b710fe36ba32dc2a70c3e196a6d7c9b11b5e26e243fc6550dda051c83086690fc2187c4dc838510174ae4391850510e643147db47358af60f9430e8dde8e0304d407484eb1036202c32a916523ed196e86787008c4736c42b844098dde10221a3c2471fd50c36376906080df010c50b87350afe374c51c852f0d86188c4de834700de27e436f8395020e438c43f886114121f3c186818f13ce3ab44e983870cb501be0218623137a374c39a8a3900de28243bb901480df1b0c297806f24c5188e6e98a390d8614bc26a857f00ee188c2a48043142e164c03e91b513f21b7c19981070df642cc43083e31042100c225861725f521fe36f834706fa415c439887910fe1f3c41987ef061a13fc0e083c89ba7010c50b8dd3137a0d1c03b86230a924afc4b085f101f21cd423286cd0bea1adc752835701ad3a9607c859901cd374e03b862301f2374c4fc804300fa152495f89610be20fd42c484db11aa234439a859920ce461c504814725aa38662b880991d01377e29c8dde8c47288c0218a1700ee38644de83471d4a28e436186229c33288c29c8043142e1cd403b8eaf14723acc70c89f89d6728e43618faf06a6279c3678399067e3b42757c0771d4b119496e4e95821e0d4c09b4e6ba16a0f226e9c10f00fa0d4c7b9485b8a86162408792fe8e6b216c6e98a408c171b6c09f83a90e163ddc39a8885110e1f6c41986f705ca0b4c1b44077808601dc30545a58a8a13242d24ddf89ce206c7b5880110c63f0a6ebc61f09fd36c63889309101b0dd43e4c64f08c501de6d8850300ee262429786c31cd6261c2bf86551bbe263c6d7897f0e2212d419f83850e462e7443985050dbe43147db897d0cd2450203bcdd71b62140c73589870d8a161426d84531b5e25fc0a385950caa374c4c787110ae212d444a88910a8a15fc19f838525f61c8c30b861f10fa21e44bb880d0f9211ac1f18c5300ee03a497582f701460aec1bc4daf896a1954229857f1b5e415a735d2991bad386636f83332569141e41985069bbf0e749af4dd79b62140c4c1861d067e4bea6e9c39d204136c628189809b5f21f4406846e9af314fc7f84d718a8a101c26484469aa30f7c7ea46738d8626ea281c1690a0635c43398d509013201c81a91448ce716143888545028e165423292b702ae169c50980e9007612c42bf865508a611bc4028809218a40c43398a6b13ba285475684db225911b61f1846c9aeb00fc2234d519aa235c210ec21d06dd35c61a285031ae21c446ba86c51a7d35d62328d7309b64b84507857f0d8a195430e84ff10c6201c6d74d738b0a35ba6b8c53d1436283c30e92e69adf14fc8e98b309aa315142c28070888b13242038545088a4bc269fca15259a283a649c1fd06b931be41990db0e02457c212450382d2140a5f8c61d25f5118637685850b2a43a420384c90232044c2d28f7108c215c439e84a697971a3c2474b6187c61afc94945038afe14f42c289ff068a1b14852881510e621e428192cb1066114c5b08700976b03b440c4b9b845a37425b0ca13256e18745074b5f992604ea5a1c6df06661bea537c5e30c51081e3618724833b067410346eb8dd61d224b1c7770e8523be2c486ce90b7010c50b4673896a02d433947e189fe433435246f18a264a32313c5b3200d182e0218a1706cb05640b491da81cf150480d8f9707e64a3480286cd230e173435983f501ce051418dcf710493044c54640e787ea15042c484db0ae23d24993846281af258c6db8e9105b63582043c7e1214501e694691d31ee1010e04380e723361dbc2c285470b2a0564232831b00860d5498b8079028e2ac48a980e901e603dc093812b02f6025c105910301ae4adc10e80d525be327426f856711dd035e2c9885b0c621b3c232821d18da19543628f3480f311948cd8043262e1b3c1aa832706361dbc03c80e908ca09245cd86f301ad0926297857b0d8e47ac275937d1685035e5b08a6f0c3e1b1478e407988ca466c02193170d9e0f2c1aa8327063616142a385a709621dbc06b80790c2e1bcc31384ff10c6201c81a8655252d01e62a392c3209a05140a1856f0ad201e4019803f049101e62c2859510be44b401292e30b7605dc03c4249829204ca06bd19b0ede0c6c0218465262e0d54318904d02860b0c36782490d8e035c054803d0cc60d9206bd19b0ede0c6c0218465262e1b3c826814305860d5431882490d8e16142a385a7099a15bc2b685690796165442f912d01ae04a404192db00ae12bc293860b18de1bc42db8fbf06cb195495e4249976a29bc30e8d6e81af41340a281430a8e04cc0868e8117e24b8c2dd80798b92197412a404388ca010c2c28ab101ee051c18d83cd26c6454a021c5850a8e169c8cd876f00f2035c07480f90492010c22086cf06c90a4630981ae8087161412480d701ee03e403c919b0ede151c2ca846502723544086804316a2440c0528f9105212d462dc85c10c550a46232919b00f216542c285470ede035c124813901f2354402186f30d9e2d7a021c10d0a3203dc07c8ea50292010c881424981ae03e4367831b01ee03a403c919b0ede164c0ac863105222f2c052885b16a20ab48868471049a1b3c363824896a3164c8cd876f01ae03e4074807906360a4407b85471fea2f2c052885b0b2a049431880f316a1) (ReplayFast.packedGroup 6 0x21a48628f6b206a20045358e190e464bd486880eb0922123c3298707009202cc336877c8fd7101426a87288fd316140a38a2b259e27ca372c0e920991556216854701ce1b1419f86670b0212c42aa87e92196131c38085390c3a03e427f8acd10c210143e78a050dca27d23f4c0770c3327cc8338a028aab16042a6c0f9156110b607383850d8a0cfc21686cf076e0d64763442d82d201dc4c286670962160429f833f02d2164c86584c712fa260c4c386df020e14e430e840507e61ca443c85550a9a4bd21ddd019014e0922073c0e7070a1b141db877707760fe63678f12877701dc07383bb0dda166426d8365021e150c29390a101f225842168b4f06a604cc1fc909a877705b451640e78776241436780e70b06432c1c286c5067e18642a385a70962131c4ed839905423b2c54587e90fd61fb486290351066386427f861d0d16287c05a849293b71b1419f8aa713b6279453889de954f043c37686c5067e16647d7863125ee13fc78e8c8310c2218c1c7815d0a4e431481a8a0508063864248485b8afa415a30cc3bb120a039c86586c5067e05a44c4898314e225fa1ddc9050d9e039c2c190cb0d8a0cfc2cc83b702b20eec2a3810f0b4e12c4263861904ae0e6406a8ed118fe34dc1a98fef056e383c1308e848c331bb438887490cd20cfc0ac861913ca035485e8ce906a626b230ccfaf0c624bdc78e83c110b50eee36782fd02d20edc1dd83991da20d740d982a11d0a07f40fd81e31e3a33ac707861d0c3200043d5819687771bb438887490cd2432c0b483bb12f619fc637490581ce160c86586ed067e05a4333853f0962131c4828aa7021e2d3c7c04b598c623ba25a7d30101f2258431392a502652a9e1c286c5067e05a44c1897f130e0fcc1c784050fda204443c83c91c322f2c39149058cce12c429f86ed0d8a1c443a48669120a260c4c383bb07e602d420288110929241637687110e9214fc26d8599021e3e04306840f10ee03e409943bb92f6346448240e7870a1b1419f816900ee039c1dd8b4f154e2e148da8a031d961fac3f690351066415c32d857d16b12e161c286c5067e3b2c3f6883309fe187450e4aa7870a0cfc5538a890afa42dc7654b4f867e1b141c280e707761b3c37681690b3201dc5a78545130a043c8da8a03071e31fc2c285a7136e486c30f8f1c969f05a419f8b4f0d8a3b745c28b9517261c242be861d25f24bd276ecfaf0c623b745528f1c9dbb0e3c5014b4f8d8a2a9c54d8a8914e315f49a643bb8d9e0eec1cc8eec87771c44367816900ee0edc1dd8985236a27845388d1925da0ae47424a7182d226141db83c1236a346433182b9139a195c74543bb82d20eec7688b4f14e22e4c1a9861d0c623c725a7c6ed0e221d244c28b4f06a63ab497643bb82d21bb4388874907820eec4f08b4f9f5e18c442d8aa58c3e18745a7485b88e20a1474443bb8cd229c454d867f0c3a0eec55240e782d2166403b80e710b62612765c39905420f22073c0e713093ace2c184c72566442223cc1470ae211e44b04eaf898e169a2abc5470b4d153e1fb9292877713fc25c840510c2218c43490c5206a215424786ab0aae153c1dd872484930fd412492ea9d4b1b3c2b5855f230e0fdc2f584889c33155c2a792f49ba715e46b7c53523f534fe0fe863086331bb418c4c6f930612e44c340e781f2039a482c98312f2187432b87e08f970a94626449d8b321bb40879061093a149a283c5010a0d0fce30e8539106631bc282907680ef05b41f9406f897e1cd2021c07700de010c07c84650b0a35bc2a380f908ca25842c285a71fe217c41fe83dd09b60fd42a38133021a16142ca8d3e8cb70d0c6eb404387e6010c32d8a1487e70cfc037858500ee151c23283f3258224121f9c7cb00ee01bc2a385850b4e165403e890509b60fd44b080f91fe228d494783f322f634fe8c386cd0b9a3dc470c4905920a196c69f865b120a01bc03b804323361dcc6d789f7072a19543628385151536be15082a513ca3ab44e847cb920a01dc021846506ae36bc3e58db192c2458c07c8039026136be021890506ae01dc03785470b0a169c3e5896101f210dc0984d3f93ee419c5034bf1856e3ab415c4905867e1194037858500ee151c087890525fe196c5f88a20920b0cfc03b806f0a8e16142d3810f146a46d43e5c65b1376187c97d4701a592280232dc65b00ee01bc8cd80430ee5196e32d806f00ee151c2c285a70962010c3e5870110ff0cbc4f74701864e1b142bd852f021e1c023e5c04300de196c2c287cb0af614bc4f793470dbe27fc405c14725711f2e021806f00ee196c36285850dda15ec27184d50a8e169c25886551a7e46d495b89b31426187c22987e1232a19a483089fe8cb71b1c19f806f00ee151c2c285a709621cd432d87cb259227c443f8a008f97195432d806f00ee15ec29784d50a8e16142d384b1256e202c3e586df070a2e72405c655028e4b3c95c89f50dae0e14405866920c121fe0a392ce8cb71b1c0378077021e14bc2a385850b4e12c432a865b064e04d407491f70aae445a32dc07700de151c2c285a709621cd432a810f0a5e196c43f8daf136a0d4c09a8a0101d224126d7c87f00ee01bc2c284e30d9e1bb42a385a70b2a11940a3871120c219a46d7835318ce027c6744daf8962195497b87e090ff01dc03785470b0a)) (q (ReplayFast.packedGroup 6 0x4b9e8438358810f1c2404350e58e120af41c080868fa3151c872460b8e16182c3e8861f0c3a27dc51091b513754b8608680751edd4b7e7868dd1046a392a96ec16f13114a8e382874f0e6545ce259922722e620d27e6cb4f0e221bb41ba819f029d3f167e2884289ef4d5427d84f7090a15048aa4db3931226ec0338a209abb486c31849e38a260c5402fcfcd035e017c2934951a54625443b189708e6f10ec39b42ed891a278a16fc76300e10b5e16b82ed25ba0bbc16a8d5c85af4b7c16b8dcf05be36b216bc2d705e236ca96fcd411a8a0b646a352dd85da356c16e8d6a85db0bcc17682db1d4d4b4e3b0874d148103469918051210e0342967c12f08860212966c43d0c6130ce0158c3300d54b260458ffb01721e4c3de52c3832a001410952bf8ea642c239bc5e70c5d111e2a48d51004a01d42234495a0924314337849502ba1cda95ec0cd21f9461609a918502614ae698089610be203e42c4854302620ff433352b58b321bb443b51db80e226fa6dac97902d2264a6afd1db1301352695a8d5f1a920b5c6da4d5f85da0b546af52b59ba235b416d8ea8a56733942108ef6a557007c00880aea54b007400780aea54300c43d187f5030619641f552998e221dc294bce7d05ae399a566c75f159942de1c090b68c871954562451b8ea22caa225c62b0cba112c32186410a3615c2945c76125154a3e4a1892f12e2419c47f4c339866060a7dfcc9d0356182460345f58bea3efc2f4844a959b1b14566528b8d8a374a6acc5d5084200046ac83ea9be70a7c6f9526390fa20f4635409b827204d4028803501351c1e0bb87071f7d497601b818aa497027411040fb8a8603ec97e42c58d6e0b12924c5d5107e49061f592398fea1eb290cc14d0e22418461f83749d3719341134dc39b8636cc75382e11d35370e6e18dcf059e3b1a6e1c2cd05aa370a808c131027203dc28c851f021a40428fdc59b0282407a24ad0c5209212528fac76f245147ce1a890a0a3d7161484244ab894e12ac20680cea39b01341308194a37b0d041a18a6c9a87350c16f8dc2a36705040b151998c264662111c64d044545ce2c7857722e5469e1cd91bca3231b7c19b8aa6a10b05045fe8ab1210a475a24ac49509261414898518f8bca189c317518188420faa107c08b041d35966b08d6505de350a8bbc6551dd545c63278224a2d314d48e651658d8e438a8afc139079a01540f281aca2bb051c05380ad23d1032e065909c8aab418c2aa5159802e007406751578af21d944365151a4720d6286cc76721b1451629592189ee714ac7b946bd8dd21af2274c52d09d144be2a492c2a24f14e48c051178e9a469a885c3df248141b6296906ca1c714bc8f950db8a7245da2c8c591231d41165a79044a1b315fc95050d5a2ba1d1a867c08519f54336201850522ae12ba860c3750646027430c50bd8c424aaa85cc6c90ca542de2bc852b10311b9690586e51f4942d639082e50e4d069e16081a6a1631c14393473989c2137c16347378e72141439b50a39ec60a14707509d88b24cd284dc019003e0f7c06784a89f2f14d47cb413780fa15240a48136a0e3144c19250578e22051c2cc837516be491c28b9060a09742945e3502b87622232810c5792149407e26e91b2a0233dc42b850078986283a306c60d0d093fc630e86a49c933c2c72482311cf93fbe2bc901e9fab21dc0414fc388b212aa7e0c6c726313e5e2ba909c9ef73da43934f738aea139a073c45901ce12ba436c7090cae21b27b2c33f20f53c7605689c89dc3165c8584edd890611ec25340c5818a4cb2765c4770ae13aae92983ea9c331b0c37b4e158cfe383e22c84c522fd33be6778dd90372385269bd19109d533ae28c810d20e133a607c813098df14448b44bcb829e44bc0124bb58c3e43525cac96d1ec92e4e0a3837696b7010c5ad4b858db643625b0c0411f212a6e0218a9a863306fc93a411982320c625a7c17d02f60dba566c65b10c640d49744aa7820e0eac85c4a6b8bda17ac2794a1f8d8a4c624fac53d06721ca636f872893b716f432f4963910e20cc37b4905911a40ac03b48ab8b92197a36ac4050da9194e1c4865290db0e0c39347ef8afa2ed2037c6c300dd1fb63348eb28fd709c410a47e988fe031a3bec6c320ad1c1e2dc80248e031bb44b146e587ee13ea336c6690619194e32b87228c33016c067446b88d62d843904555a0b2450223cc19b07cf1bb41914365854225ea059c147208501de2be8a6a80e30d94038807702b205b405983e70a5e14e49688a2d14460fc44b040b382da02cc0388a4086cb01c41b243e9a1f2449a038c0b3076e0fa42c18071076e11e486587df07ce05a44c744798ee648a21f4c0b300ee0edc2c283e900e3151c038442d8a7248121f4c16913090f9e19f839d2409039e28a8570816702cc1c286c5076e1ddc1fc80b301ce05a40b6859900ee056426d8a2d0b0e476c96989612602419c1fb8a09230e11e21e4c3f1089102ce073833f00ee164c21685470aaa0f2430c90cb0b061c042d385390c3a12c426380b30dbe041c8338a070fd628121e4c547070a0cfc3f490cb0b06169c25884c7028e02cc36f839507ce14e483b886d0fde0f246d7857d0dca47d21f3c147259e2882059c3850d8a0cfc4fb89f5115e22ac4f8852f0afa18742028eab09fe0fa41f3886110c6) (ReplayFast.packedGroup 6 0x3ec1a98fd502651a1e58883a5179118368cd876f0a8e1614691916b1a420ef4510860d01e603e416186cf1a3a0b64693460d9a4630540ab856f012a1834686826704ea343c3438d2494432e0457083a116f118362cc920d22f63272182c36704ce0c145bb449d8b32043c376830d093a149c323860c942b042467542058c8e1264231407d81e603dc095807d00e608140128bd308ba1332503c2df13251d0680a8223246a1d024f2c9e513ef3d3c77c868b1df5279677e8f030d3a3c224e8c9d1243e2b7c70e49d19b3a372c1188d8c93773b246e881b71c19268e0218b96931307340e18d80919f38140db8dc6909b35944269376919b0bbc6d5486585b2370a16ec2dd05a60ba46d642dd9b6e0b747484219804a053c10c47438dda408c3448742889b04ac226479b8052065c399cfe11e7d113601a81fb264510b686290491f6e1414399431f87960c7a20bc58507f3055c10ec03b24bd048e3058a3b013e026c51e901513ee1b3c19786c5043a3c8c771812322a20e2485d89d113463ab41d589e4843b1d7c51d412394761b1404f83f88137048c04d85851471048e0918a39013728ec29a9077013e182c04d8a150d9e1b14789838913a208744c490bb13463f3c4dd8343240a3b8c1d7835113ed087651d86c520ee027c08d83451dc6281c8a841239476027c8638989068a14f483b860b0e0a1b1484086710cde051c0ab91d713ca28cc2d5803b01c2131c10e409f8136285430581232176268c24989f70e9628ec04f8a390ede28f41d78db314420cbc216432b8b063aba04fc32b013e28ec20b861f1375105e1958a3b0a6a124c4fb86df0e96026c50a80ef082e218483d44178f9e412420b432b9476124c19789f6813f28ec29a809b142a182c09190bb1346124c4fb86df0e961bfc43088630f9e412481a841701de26ec19589e5211a1b1451e8ead013d105e30581232176268c24989f70e96105c8468a3c882f182c24989f7024642ec4d1810714761b7c8d4886505764c144f241239476124c4fb86df0e96182c46788cd131214f419c81230dfe2acc4358a39107a05ac2bc859f134642142c584c11455048e5538a3b092627dc4c48339020a14f436f874b0c16185c8a886cf0d8a456c6348c6510c221ac410879b0806051c0918065082e28846d98a3902d6374c4d184b102c2144c2264db3813628543b78a3d0e0a28ec24989f70dbe1d2c2c292b7219628cc5158b858afe37d2559c09b142a1dbc51e87051476124c4fb83390a7a1b7c3a5860b0dfe2e1443083af075a41244d189e5227a05342768a32954f03a430588cf119a051c55389a323662ff428e81611562024c08a8585004a02a490c8770954f182c07489891562161496844938c16026c50a8aa7205e268c0778a3b092626241a2874b02d628e48548585008628f45588a2b0db61b1407490cb1b662aca553c4930136285483a89a30c1628ec4c4834510ca279436786c51da205ac1d88a39215228f2432c09b142a28ec9c089d10d8a0e243678ec6892728ec04d8a1506a21b3c362849316924e0415789d113760e241a18ec6892728ec36286cf0136285430590bb1346043c1a889e5028e0f342498a3d0e220c3437690c10646183c8af85491442187423881e70c61124e249872d0ee1124e04d8a1506a2182c3a583cd053642ec4d18a3b0b3a42a43e88043147a12c451583b110ca432c249432b86562a9a816d02d0c6d3da628890d29ea73da49134a0782d641d44d1460b94761d7c51d913713463d4c503860b219e28f484b8885239740d481050cf8136285451d860b02d626241a8813f20460aec1c085790d8a42940438879074a20cc4f28faf0cb626ea305ca3b1472182c4c483450a7a433c51e83a92409433e51d8989068a026c50a876f204a1b3c2af86c51dc603bc2d48db3219d182e51c809b142a182c51e876f204a157c863460b94720e040218a2b2196288429c860aa26f41d47a9cf53226e421c4d1513793ee44dc5034f53940e3d4c8e589a2a5a305ac51c51cb93ee44de8338a3a9ea727dc4c48105065a281c15e8f53147a0e8c371830b0fa6221c86b90778e9a28ea7a9ca0713ee262404d8a15065a1e5c9788a388df30af437c90d69b5f1c1489b409b80e24b4404d807114721da40b78989021641d47aa91cb140d203e809856f209d026e04d89a300e228e40a0904f25f6281c80e92dc89271874510409f8ca62742038c0711346026e16f8a3a80e328ec83a89f70dbe0ccc3b68071144241dc407809a80e3161483a8595219616a451d876d02820edc0388773140e3d5438885190a4a46cc04f8748813728ec3b681410b0a41d44fb86df0666165483b88612092026c51e8daf00e2281c7aa87110a26146429291b30e923b842b885a7016219a451984510962124a6d7ca3b20ea27dc3b683330dbe41dc4309049013628f443190350a72187451584bf0eda436432a8a071b5e4bba04dc76d072e443a030c061035901c64fb8a3b25f60e2c1db809b14564364038887281374bfc97d8a3b13ee0e2c1db886100e31f3c03889a3013626240828f528137233c4668547021645ac0b092e701354bfe4fb8a3b0dbe0ccc97d9077219628828e5d2fb076e28f48e5898925fb1dcc8cd51cb93ee0e2c51d910f110e1f4c08291caa5f727dc51c832925e328ec974c6df22d1))) (q (q (ReplayFast.packedGroup 6 0x19b45f1861f0a5e01dc5a58f6b236a218c98c8bb08cdb010c4cd81230caa40748fb870913fd037e07d829b09621d2c8438a1901f203a4225852f01be487440d86552551037e297857d00ee34dc7b586df10c62ec48bc91b5169501f62a3919b0ede03ec013829b0fa212c43a585850b3a01f484380df0dae187435a853901d203e422587350afa01dc69b881b20621b7c42a887917621aac336904a8d6b151c2c2919b0e961dbc3e884b101be167436b861d01f6009c35a86cf089613542978735161a15f42c98ddf0e761ca4032906d10f22ac4825472999e604c409990c91d2a105419381010e522ec239dc63103fa07fc09846d797ba010c58546b58b3201d206fc0fb17ce2f8432a80df25822faa03ed19b0ede01f450c4507826604d40fd842881f71afc980860c80fb466c3b780270b3201f407d85070aa702b415a45079f5e10a605682b88813043c1918139026a015493c40fb8d8a1d2c21489ee80fb14bc29c807517bd009e01380fb0fa2466c3b7874b0b3a432c03e81458812286203ec1410216413c96a8a3501d228644f786df065e478c091402781f6009c8cd876f0e9601f40a24429a632218c81a86531e390ef6347872280fb28641de8f1d053a01f47d789dc877b1b1405689c9141e21fc9a58652828b03ec8cd876f210e28648cd80fb0ede28442ce919b0ede03ec3a58043133503ee8438027077a466c3b7874b01f6051450389d4828b0a8421486b51d5a3ebc2a98507028a266235ac2df1329154e16f89968a0f0e2c20544298542269c4f483851d5a3ebc50592c513f61c2409f82bd06d21f6443990d9015a28ba205c7090d8a0e1419f82bd0dbe102c2a992f5102a21cc280911488171b7c1b4908f0a0e1f721dec2a5004d03c60788ac081f70a9c4c8919b0e96476a078cb4d00862d2a06dd2ed139201f615189b2804f166403a8687004d01d62c287d10a8e258494680f92602474c997847f165e173435a80f11469009e2a386cf00ea009c0a990290851009e2a386cf00ea466c2c2876f081639f462d80270fa2166482680f701e603ec2b880db00fa04e207dce6f0d1203ea03ad19b0ede009c367858506a610a41938c5b0fa2167473e904d01d2049c7a58e85077a1d2c1c48381139202b403a86d716222f245d983ab1d5a2e4236bc44b23c61b5c36f90611749112e5f18043161d10a60a3814302a60b0c225440b8046172c6fe82c7081639bc214815308974a5c6ab442987c20f7c62d873b024e055a205c40b078639f2205c953065e249a204c99b06af010c5084229867e0ca44fd42058d8a1b24592414585be27fc83389ee80eb166439e8f49040a15c2013c02723361dbc2a385850fa2166486480f701e603e4367807506ae04e40a980db0d1239a43068e6f1cfa03ee1668e6681b7146480f8a150ae216ec0bb817b0b9211dc32e8255225901d62a3919b0ede009c86480f301ee01d40bb8f9101b617d40528d5081b7466c3b78547004e432407b80751f2203e436780f30fa2029438380ad099a103407d8a2080eb466c03a8547004e1dbc86480f901e61f4436780db0c621d2c2c2859d0b32054c82786871d1239f46d38ccf0c6607444df804305aa125c73384770451036e62d8c4b05de309203ac54723361dbc01390c901f21b3c07b85850fa2432c0a980fb1bfa1bb408785991442102490d8429081601d400e80a51e92198c2fb906280eb440c05785bb02f6112c12a4027804e03a48268547004e03a43e880db086e406c367807b00ea10c48cd876f0ad205140a381430e0e28841ab82c301d248b46cd82db1a8528862cc8dcc8f2b1884512467d97d60f945f04497954a26fc3108bec81b700cc041802701d2151c8c2919b0ede036c1ab86cf256a03ee3438c5a804f1f448cd8f370ede1e5401380fb01b61b3c33e80330c1a020c0868165092e04ac7344497892e355233ec0fb0f2a009c3e88f371d12355c09281650c66057474240fb8fa210dc4b0867d01f5276e43f8a188cfb1b3c0a986871aad03ee2a387d1086e25842188795004e466c3b78585209a1b3c092812b0cfa03ec734860c81f7166462d8e6f0e76149c2b586ed0e7e3a1407d8e8d02ba0efc13c8ae08f2b1f4496d807b0992184233ec1251e95184604980d0892f18cc0ae8d52881f16cc4ed43fd8da2446a07dc749052e184493f402781f6466c2a385850b32009c692867d0cfe1cfc39e83fd092e4a3407c813323a6103a24bd19b0ede348c3678d27092e1832343c6c51f05183636286c917d50ff660a87d10a8e0ff429381291a3e049467e80db0d9e0bac693440f8212043407892e302f20a3a1fec43100ae103a078c5851429036e2c287d10a8e2584441843708fe458a013c0fb04ae466c3b785470b0a1f441cc8d270d9e138c4b080f9265e17c435b8d1d004e11fc1fe402799fa036c08d8c8f219204c401381b301e21e5442392751a1a077416d8d0087331b141cc4497877a34821ccc6bf26023e0a07dcc150a8e16143e8859901f6051c388849d0ae23484821815706ee407c04c84770d9e03dc0798ceb1a4e0b6468e8f4125761714293849708c503ee8cd876f0a8e16143e885990c1a1bb40878165182a348c07d86cf1a4e0e6434386c517211a1e3628b8b071e2ba21ccc68707320e3458386c316051a1e362868681f7043c51a90a101f2) (ReplayFast.packedGroup 6 0x35840908c9a95fb047c08e8cd295eb47a411285c5058d1f561d186e30faa435a536c331066629b243bc877110601fa577c405097219bc901925095d32e4c5e54ae18ae211dc89647d58faa2b824fac4d513e92b8608282bd20a12b7e36386df065e438a56dc35122f92b5e893888695a7162c7ca491d8b0a29ca48dc2850569244e4e5891321962afc00e8585256e27544e689d715ae273a48cd2e11555244e48989ca922f033487b491392f2244c2a285850b4e12c495b90cb13922afc4e68655139e15fc48b89d70e0a19bc216884f10e64ac41e292be922f27246da857f0caa2afc87689d5138a0d2429e86df070a1b145ce49159fc24962489c9cb15a6432c48b89151226105a48bcad30b0a4adc2bf90750f2e2afc32a891716ea2d9c5b787050dc6222a48bc797122e247448d8416922f2afc56b89171232105a56bc6db0e0a2e1256ac57f11152b4e2a290cb157e2b7c5698585232e15fc95b8ad90caa1dbc56a8adb23f244f43828ad7110a1b0c79d4adfa19627342ce8abf158b010c4ea4ac18b06431a55fc75f13a90116022920a95673ef48cc4aa784fa492a2dfc44109a504360868138864316fc37782c906412a96615899286ef00ac1bb4a71931232d251ac18f146928f627084db0ad2475a51cc03501fd0bd60b281630a4a0bd251ac39f1bf128ce2df862e94570e2c82a4a218b0a16aa503d22901dd25b6134804d1f0e249e05b88f98f261eca255c4ab01a910d623f843491e70a0c93948eb8a4e0c5c148487f807e3f6489648498a8613ca068c03301264b6c14280d11c1e02ba40dc84710921e240cb8625067201b240cc42100561964924402f805e3f4a405c053025201fa404c4370e6a02023eec1e70c591f663fd878900d91f1601b8d828e771aec1644735a2c60fea30cc2810c311ca62f083ed0dd746740c146d78eda010a35ac8230a4d19b61a883e68c93162407c8af48c170df438486df06660e64433420b8b3641d410545538d861b6c87a450798ae312c38f8c5a89b344c4953449d8e9648a2249c8eb21a911e62c092b688c719242314475a4521b3c7714473a33600743b9445da3ea1dbc8a883d288b708748a344178282105a225ce81027110a62508370880727041d383b1075a2afc83a8b3887e305f40bc831c86ef17548c04353829a136219dc5fd0c7609ac96142f7908e1edc7c385af108508a60d58b8d0dd504ce2c383f1091104967888e4b04d63832073c5970b16039a07bc0cd0e9215ac2b784af0a46059a050ca430ea228fa03dc7391e821aec2b840758d8e0d145a940279f1a19140508226803b421c06f89a700f60e6406f802723361dbc2a387d10b32007407b84cb00ea4c041c2874b14162894305838f027e1c24296857d21ca20644fd80e9021e141a07bc3850536466c3a58a0b145e03dc1c78655137e0cec54540f7870a1d2c5058a2f21b20e3c09f86550afe21f40438a8b103a0c9c11482d12142124c8da84e91449007603d83850732037c0138585003a2ac407c86cf26ba3c2c32a8a2e803b16142cc81470e22407c013919b0ede2fc403d83850732037c3e884b10a8e132c2638075015a055c15a80e901ee3ebc00e837702661274228845b08e611d422e9039024a01cc09c832703de17dc83f90610a4e19a413f840306f20aec17b87c5218a123c51b41338b321c4424e8570803b10a43184017802e007406940df8b3218441a9814100ea4c0410280de80eb01d436740df86a6050c0a087d101be132c308807b004e466c3b78547015a02ac0a982b922f61cec225861d02650d4e8cd87d10b0a1dbc013807b0c22037c0ab80f90d9e0d4c39e9087040a02b424182b9067e0e1476381fd1e163c3c3458f0486a7151c8cd87d10b0a1dbc01380df02ae01ec30884cb08f20d4c2a9442992da07f40ff81392022117474043538852421c2cc901f01f21b3c1558faf1fea081419f8483014e11dc092857106a6317463a81ef05aa30e223cc147015a2fc415a8faf08f2127638885170e72418413f837888f3051c38885991d950d4e76f813900e640e432b88f2824b03dc0938125172a3a0206fc61101be009c8cd876f0e96151c2c287d10b321ad43368bf100ea407436281470d9e2c6c1a98af10dbe202a1a9c10f06a611e4633849c8cdb1ad42cc80750cd91ad619f807a8cdb19b430880df210e2c02336c61101be466c3a5866d210e1b1458d8a71162519b6362861101be466c3a59087163614bc2be91af102a21e436f883315e2196c8da8ac48c230b7c03d444b91f623e488f40df8b3201d406f4133870a3c1207dc13303f604d2078c4df0591037e03d80710d861954013807b08ca1b3c1c2935d1e1501f62bd865521261b0c404886280f7009c3e8919b0ede1d2c2c2859d0b3203ec03e90cb0992037c03a807b17ce2fa45f58bf70caa114c26a8ab11792465458881410216413c96a407b8b3a151c8cd87d10b0a1dbc013807d2196037c07d874b0d9e01ec02180f125aa042c577844b0a5e15fc36f832f102a2ac457e40f18e96166408786ed236a04cc79b8431210e149c078861f190501ee2a386cf00fa16748cd87d10b0a1dbc01390cb0992037c07d874b17c614bc2be866d1762043c8da81331e6e2d2c03d90870c3e18442388b0c8cdb1b7c197881515622f1a06fc0fb0e9603a407c80df1432)) (q (ReplayFast.packedGroup 6 0x2f8622092d897bf01240354bdd809a09cc0c84bd597aa30d411b8c2097ab08fc1198c4697a7142c9ad4bcba4de1ecc3c980b8979316cc2da86829767136c9984bb18032007c0674ba5943a1304511486584a209342fb484d909a2e9464b8d4505d235aa16ec86505ba370a466c0150036033a432c86511992e964268c9705c20b946a3481183ca20425cac2a113cd2e3645e82a111510fb621083ec96f319544e64b698126128402d8b9493c714944f14b4784e24b22205c76308150bb613282ec968700ac9244ad78056356251ac5e1254124ae2be892a90bf00c442f49f58eaa44ca394c0310e5119b6087866c8e831bb43a049738ec2408244ac32f25d11d763ae91a68f03178444a423184621e024b4c63f20bd177610092ce805f1774017495f8e9a44aa359c6b31fb5232e1f088ca92b32da403847c9849a3a62129c2532455028e05187c89287028c8b8492f92be01c2230c54508c124ae29790b29247467c9b046e58b0e1b923e5c7670f95241e29e915a91d31d8c7b2415182a24c220d4c74d26bd06960d281a891cb1d8c97a48e18a5e3f02465d09b00e122c63a88fee91431bbc81e489580620fba1dec6970779068e0d183228d7b1c4c35e486f8b161624200485f8bc247240c1481180aa23ca146c28d24c11f362ed8f3e8f03096c045927c84eb09ac13a8e3082c3166c2b8851902c116b68e7898a82c705ec005801f013a113a0a5d24b0442052c0b144dd8bb6496226ac1b505521f0c3d2877b1e7e16b48e644b3822e439a0a4c141008205dc088859b02c2441428980ff24be16242dc83dd203e461c27940f78b6e43c206fc767073636ba058c67f01ed026e12b81ab146901c606f80710162332c04d80b111b6232c46a88c70ec215e429a84b308a64d0441b88070caa11ba04dc8db120e02cc05887430b1602b455880e911aa2294470809b07121c1494d40b1920e01c45bc8711029202c48cd414989aa241a06fc8bd00e20b7c46d40b190be1dc2038c8db01be01c43c088e50a7a02c44a1889d028216140a489370692413c94889230ec624fc36f907d23c1052644e807101621e044a185850282166c26e81488f03037c058889d11b61e0447490751eaa24bc28986df06724a344b487cd01d2478c3a5874d15fe25ca3e6c89d0b962ac42af90448f03037c26ad29109a9042e07f8ab081bf227485d889d0162236c038894301be042a308c811110e2bba058c89d0f02421c03880b1116d124636f8105104102c67aa8513251a43dc81780b1003e006406980110102167446d88cb0b8216e424882af05020ab431788a10c22134425d818919dd12468a883cc8163236c3628ba5112a048c48388db21ee41d443788cb0aea14d405884eb1ed6218c7a888b0816315d405880e9023e1f342598c6b1ade20d428286df218a24ac24844b38966231a483c071116d1e0644e8071120e24dc3c09087113924a62898f54920f22f40b790bb112923fe361895891cf1474830486f8ec2236a42dc57d070a2e323c0c16f11c91366371866f09b11dae31090d08e871c442cc83e109ba051c8d044d5828e161401191d680e301c446d409f8d8625a2038c071013e13546654071813e217c03846118c3a187c48344d587ba258404f80711196184442f84d511c118461ee896106be18443a1815906be4a3c25d81230ebe2d1a3a1c5cb00460d4416490228daf0d443a144d58db61c2c09f83dd07c2235404d85350aea1d5c26a878122e6425c25888c7110a162c24490350d8621ba2c7ce471c4a08e46cb43619c82387c11c8d9082931e5c5ea409f80e20d7c26e809f0b2a161444e87970b1d027e465809f11fe12ec3b585350af2167c8e58836813f01c400f8019210e01f494691b3029203bc04f83cc829316e42e0862b0dae4954832807d06be008c2e5907505960f74008801900fe05242688b8b198a216c78b8eb106c23be242dc61f22151db6056865e8daf41d436b835b093601c236bc07d251a01c43b880ef003e00648d983d3013f0abc069407d8a263d2a038c8bd013e236c42d86d70eda23542a2858511ce432c2d388b1118e12c436f8333252201f403848e7a0ea227236bc6d721ba2352080c1010ef9216e45e885b11cd23ee2a0920891cf05bc44a485b917a421c5d8410190ea424a04fcbb30b2a0d7c26e8585013e04042c7c14117a9040646d889d117a027c46181691196225430e84b9080a1db42c783dd0a8e258447080710eb21b6c26a8ad6813f22f404f895d0eda0074473895d0a7a4a444ac81690d86216c47d887921da20cc5a18928813f22f44658405003a163c5e4907525223d2c2898101232e22543a588db013e22c430e89f49793007444a816911392ece45e88d502de2ec48438894976305b444e4ba58a824a325d1c6c3129d2e76629921325252e5614680d2919b370c5c888cd05b92e466e182e505b924ae229892a971b1b2481d4b8b87ba0f842c5848897031c445bcc5950b0a051c80f420b8a620e143f7410b8a8e042c10544f58a8613d25bbc1f924b92dd6322925a96df2e841c68bd8969b3ecc82f4b4b88fe1cd25a3c57924c646ba592c24f1d312c6e074919296271d7c0374b118a5a187470c4b0f81262d1c5554b0b8e9a4812583c6c922892c0e3b0875117452c0608f89048eff1d342a9417382e617f43bf4afd95fa) (q (ReplayFast.packedGroup 6 0x4a446aa44ad894e12b21f6c5d507d91df62be877c947b0c9c5c8455b8ab628f23bfc52f0efd278e28c89e286f31c441bc4c678052319a21ac03f0869357e14290988eb7029433144d98eb61362080c7630201285628f8a148df30e8c37c4d558c9247aa248c53d09212dbe6aa8b6e96231d7c588477d8ec61df24b6c08b12d9117600e845c8fdf14c43f7407581da01d2205c38b08152e7616f897495671654865832b1565201642b8b9c8daf1b5c314470f87be0f8440246798e1e19e243bc4db10ed356626d8a6b1f69349e32a8d269aaf3ecc32f4d5587360e445c443ff8b060ffa309c4c722110186293861300c113ae8a684ea9aa70a844f446d589721b526a5c5251a953546058811100e20302058c0b1019a14940b24d4b8eee1d1a1bcc14d06f1120623b84810ae1351e68782549a870ca45404d378cfe01c482c46778cee0352153c2a713791dae25c876a9a4f13043544d258abe3da2691c847107d2e6633886a895ab1b6c32a87050e9e2b523cfc79f0cde19c45cc4d21a622133a68fc56b0ada0dca618c4b91fe12abe2bc8709070230c236ac0b50da9293617182f12355201625780708e4f03bc557446b875204fc38583810df1114e38286e3020e0ebc8208885110e40d43e987210e4e42d4526442d8cde1c142bf865508a610b4402887308d51dae29d80670ed532062dd9225190134765a790848dd71bac3c04d0f807a062a686c17d02ee0b5a680c1bb1bf533f66728dd103a23c1a677c389261533ae0388597203d0d861b08cef046633aa677ccef1b8d28ce2db8a328c2b143c288861499df0d841178d9e99d739041168e74973738a46758b9b1cfd33ae835822f1b51129e1ef83e1094e01c24e8c9d119d633bc117823d1b2933be6d182371b1133ae4e8921f047e388a667c097044d33166bd8d7d045e360264ccc991bda08b46f84c99847208cc6f447e38ef61f8a060c0c1089d323e647811d023e32ea647cc990242352a602c04509e518be303862e968b00dc7c84b3980460f3259bc02313552b3e3048c3d159d2cd68668426959f043c7b786309577090c8ee49ad8ace4502491c6131879190e88084cc8807048c95689c085ab48a48cd80fe8047248c16a84030e96008c15682b1015a26444d689b70966190c93289bd01660c8409186c918d620d441b90491ed640d435891450e46270407482e3137e4c6c60246438afe1d2c2ce9379137e010c3628abb0c862b3c382867121be4942599c043137d248e16a8111029a40bc1218368896719544db436986de3f9c1ba4321898226da16ac24d05620ab401182d513620da419089ad073e26ba1b4c9ad074a264216ac40300460ab415884b30aa626fc1b4811106420b0c4918b39065e36e416a8e9292470e042a9436980460ac415683691359154e75d8dc50aa60ba41738eed1f72359a1b4c991136204fc358870b0702221475d8dc50fb60b3c1b444b3937e1b142598c8f02220b0c2a983811361154e75d8dc5059e3a72259c32113821dbc4d883811dda49943678627021e19b42a1915e8807008c1e743218222045c0b284b306423eea011c3cb080648a42a98327055a0ac48cd91510046248c4e083a707622ccc564902f16892cce36489bf0a5e295633891d89247295459a8b37166603b49564023a4520ac481286cf0abe15bc2d485ab23ae02b431880c7099a0084011824d04a217dc49144038aa60f2c15682b1135a100c1ad908713220eac4d7440386a24994817904f080615bc80945538562333c1a8855320ea49922a9c2b10796333c1a89075064e26fc2a990250abe1d7c2d48cc48aa726fc4e087550aa5333e1e582b106b6466c4df8327137a30164d786df015a1b1465989b68aa7499491489c112ee048c29e8552965b49dc6028b2c998b18c497b8f1e992f1dcc2d54c8f936226bc4df9067132132161aa923302611a9695190bf0d49320e2638b678b0616aa536c57d0e0a1d4c1a486db0d8643848494a6394c629b45b34c81a5263dfc6bc4c7f9abe31fc0b78169134931fe50b816b133531d61458051094202740694c69894213323d5c0690f5649d2633c5d703a23cfa440c5990b2e0dc2215c5e7085521be01f886e8d0b17a40f9862a8d0301c434288810d0131063b28c4098cb2aa45668a5c8e1f1c34387905923a1317688d865f0bde0b72573c39f15cd316e36291f0989317ec7e24c47909a3adc16e471999c6339438c8cde98873bbc75483671c9531062608f530c6d30e6856918a87a70f4c9b04c319ef6167a196c32d181530ae3b790c68daf179c2f284f287a70d4433686d720460f4c070881102613086006808298370e2c7774c158a7e477a5f3ce011ce206d40e081bf1b8a3ba466c803717cd03c627080f087ff131c22c83fe98170af47484c05966e0ebc55d4be9a1961dc25aec26317d12cf621b911c958f2cf45ae83af158d2fde60d815d18fd2fc65f88c8094c70d245368a6297e3321437a8c6097db2fb40e581c918152fb660281d718612fae31f911a97d317f40c947bf84ba49c226fc31904c606fc3df42d98ad2159c1ba82d885df1464285813885b3137c27082c91882310c1778c2109b60b625f3c1f703150b6616c921718910c66131831885df2f9c1778c42947304ac51c4b4388422d0a5f3cc4909b61b3a5b8c6c90d8a2dc25f1c63f0d09) (ReplayFast.packedGroup 6 0xa426e87a70f0e10042f387c58d3a3c1a200c03f19ca455420084110a8201ac0238049009634d47068ff9050240dc555475d9ba2339420d846910be06cc67e81b9039a3834764868d0c123c441419287061e403475c46e18456215a316c5ef049e1f12311ca9d102234d470681bb05ee1e840c1450388320faa259c4c10965135611586628967130c50e433d8cc219145cd43299a6a3fe470642b999ca374467e81b90bc61f7470642a785fe2f72063c2ff220d01be153806f018e0ca43318f0d067a0ae406d8e7e867b466c6cd432986520cf488084b31cfe466c0428ce509aa07240df81d71ba2383478385ef0c591356259919b010a16140a38c7918fa3ecc7f18a5f1e0e4acc4da44b39cfe085c259433d8652085c12b835f04a2392c115919b1e1a1fc43dd87a5220208ac0428ce5049a374426e863119f90ca68cd8329056639fc33180db1b363c32194d19b0b0a051c1948e7f067a44040428ce518f231f47d98fe314be3c1c95981d713690cf619e83291cfe12ce8cd8f0d2202021467284b303ae351c783433d84960ca473f919b1e1a440419e82471ba10cf60428ce5039212ca194d19b056e44046c48022818f0a9c03780c706520abc1e84329867a0ca426a43578e22188a063c2a7018e0d5c50383d486af031c73f806f054e0ca48cd88e51336354c54b85031421031e03782a7065216143ae88e50dc2239403782a70eba0ca491480c706ae3bda472c06f067a0a9a03ec1f103e601f23aec2b10cc62de478646e18b4a03545fd8d34867b0ca419e46019536292a19ed10115310ca6494919685eb21d447242a78dc201bc817806f0dc22ccc17a82a7028e033410b8f5906d10a9e3008b3304560a9c3ae8b951cfe0cf408d89e71d920ca419f8bc293cf06cc0fd81ef03fa078c6728dd11e0e3834025802918aa319a19ec33d16a91d763008a16854f0adc1538e7e8c032ccc83a83cf07a20ac485d835a867b0cf46a1404f8c02013c0ca42a7854e285a370cc3913490696121837482cf08ac05740c984560ae203ed2b31e0d01be03780c900fa465a064c2f500de069495e81671dfe203c0d280c9142e1b845ca8e7f056e46d42d689e7147e0d2452086db0eb9203e51684bf1749069637080c9101e06920b3c167101f03348d941678dc203240a081a5022e059c60189e6834b3bbc5b781a51aca2e3a370d08701921b844078eff0b5a285c5b68a3e8dc303248d98f4b153a352a064c0c905eb133c77f882714590326064814109da41d45208eef1aca2e241d18b7c834b2f645e2839f1741032683a81410dc20bd459980a502ae03241e883cf0222008c158803b049a11340d28dd119ca06e47064c03953a3c443388a4095372a6c5504bfb9336277405a8a1297f32fec0218c0286af0d5c6bc4a99a452031c77b919b17f22a625adcb5b137d30e61448a3e91f323e405f4bf982d22f1a1abc35714312a664cf812307ca267254bca9700862a625e3c98d008626125cec99d0c3a269a5b6c34916ab0d6476440e581ca15c2144c043145901be037828916a90f4e14d8b6c85130a240378b9d23360f4c0218a3e87a70f4c5e78bf920ce2eea5cec28900de466c516804318062f5c1d486370caa21cc786904926ba443c1ea835117850a26037828916ab466c6cb8f0d18722ca2144c06f23360a2224bc6c91e250a2651680431e9901be144806f16aa125c4d24b6d8d5a187c0114b5580de0a2424b8b0c9667198c5b68f0c961b28b402191f0892f48a488091970a22366c7868663270a411c24b8fcf0bde2c3224bc663270a3f3c24b44e58d864be2037cc7f245213945999101133e269c091806f13392cce0b4867d973a2632272cc7f09ab48a42729101018e1352272ca11245244040638ef7008619f226acd791ded0e6e2bf90b0851334ec1cd92292202031c77b828926523c4c09186c3145e0f9451242898b0a434c9149101018e16ac7868b7904563c342668ef71cfe1a7c3478f071e22180c891862918d2126476c85e9179234d45e98dd104aa095c0a980310512048c27284d4873734ec5aa839b26ba3c32586cf07010a18cc67e8b328737161486985130a2244042d58b790caa28c46cf82ab1dde2f1c586839b15c52f1e1ce83a9178d367e63c8c7d1aba125e24b8f0696ab34ec6cd8f0d1b3e39fc33192291f9e44040639385010a3c1c6728633092e4acc0eb804316a9367e33192291f9e4dc40119101270a021467e4d9ba45244045bc8fcf1b3602143188e7f19ca3c1c0eb84b296f3195c5bc4d9b804648a47e791011b130214318824d19f934ee63f8d3b1b11135626a8e0c9b13362478649bb9d9237444dd81cd102233926cbc6551639362632a8a2c96db195c32a8b6c860b397c75a8f21060a386a23ed29308fa199a6c1c5b7200535f632687169af34a0c5864d579a3e3e325a2ca6b1aad150e5a28f91008204c2022c54310ae011442441a38dde068a6b5cdcb059e3a8a40bc817217135567bc8d5490bb221c3e9885c9acb0e9c1d68bac97b71c143848bda885b12d42164d6189da03348ff42a185422652355c07302610ffe5e483fe897312e430e86aa95df0c4c293475d85421d741cd8fc68d5719bc355884f218a41245774d55a3860dd25a5c03f169504062be81009aa7354c50c479b83721e6a37cc70b0df1347685d8d1c9723)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x8940fe82b2844b09f41e782b484433c346e88f110fba02341158f0d046a392c04b804f04f608942de85b51ff902367888f0d011a1f72101c2432371023604687c9009d02367868f11009e0234672808f811e062e3468efe811f07fc79b408d9ba2176c788804f00de0234725808f1c1a049402581b90bfa24540ca408f8052176c2328ff903ce34d47fd87bb0fee1a3477f847f1dee1e041f586c90822463c789408d8bb6013c121808d1c1a06e492c89ab0f4207f44238ec91fda3bba046c097009e090c03781e704f626ac1109287039a3b24187915c809f062c77f804f1e0e1a8c73f404f811e062c77f8e7f080237440278203011a084e1158968811b01bc046804f040639fc1098e0d036a180c23284851dee217c2088a6e8427180c2f1863f02f207b482e828d1ec61a02108c64520bd080e0c58eff063239fa0c5c0cf009f013c3ae417584563e42027c04f011f2ddc046404f9e1a39fc1948f0d1cfe0234037846508fe3bdc34f8dd100623c3473f823b18ee31ec30b80911c1a06d43e6885f0dd61e8429688470f6e1a3c78881751c96095412c89ab24fa013c1008005011e3b220bac4b100ca31dc63d8c751a6a098402691cd009e06442ff84270ffa20841838eee812301540f68be0811b024489c808c819f120c03740919e1a023473f80cf1f461a7a047c5d90f421e9c42387b70ff2064493e87f107de0c0c180808f012215f43848558811b3394037808d1cfe37440e4802908ca120c2428eff1dee178420d885f07d608ac5cd87fb0f122f7c0358d3500962dd4706408d9cfe3c34194806f08ca39fc7868dd10bb608ec672802903921f343478f110f461f043d387f90f421e2c3db884718ee31ec258847f1dee0fac3c0841f082a138c06781751a6a01241188e4b1f16491c7068257239a06441548eef0bfe0c1c1ca8509016e02f4409808d091d05d66e88e7f047633940e489ab00521f343d087b7108e30fc5b48e4b1c1a080c31c804b04b203bc108819118362722067c0ad00df01bc0678175031600cc19e4175a272062c0ba8eff0066084c7f58b9b04b713044e64213831605d477f8dd11cfe100411586991e22084c0d992ae842712cc208924d1dee130442f41759ba239fc331859d0b7e3c1c0e584b10ca208ac1258e4b08623c4454e84d31a6a104421b825b01163bdc0ba872910be1e842ba8c6b0f6e20dc10988070c7a11ba218c5bf0d2a3c1a19ec2510eb602ba0c5d35d227239fc0c58eff067a10063518f06867b39fc2f191111dfe0c6634c8f108317339473f8dd10b3a062c78384d308220c64633822b17363fac322803b1ada0bcc78985eb0cc10c660e480290f4e1e1c5ef86951a6a2a74788418b9ba239fc2f1818b04560cf20c5c4351dee17842ce84d3082212c40e480290ca24964394885f0f421e9c2ba8c6b108e1edc3c3883717be201c69a846f153a115c78887bf0632392c706828718d9033e03780cf031645840198f0d18f231f46e88401036610c478381cf03763b24706880b236e0154095812f05220c3c6a444318b3a37442188eff036600cc63c924d1dee11a425984430d1a3c4425d89bb1452202c87486b31e2623ec3434431836600cc63c8c7d0b7e3c1c0e781bb1d92383440591b700aa04bc0418291086210be18b852688033c3401993631c9608d42ce84011dfe1f149268ef7085e1044259440180664d8c72582350b7e3c1c26984371dee188c2f341ab9016020c218843f11d5062e7868e7f019e01bc0c581ab080110be234885e8357110434f418b8c0a12cc77f40cf819e00f40c5824d03560d1e0d98f908357339478687c91e0e093401e9363015e392c04986391a6a06ac7d68e0d04d2206442b8ef6835726ac0ed8c491c19062e067803d19ca01bc73f81ab0366075c0c58f06835739fc786869f1cfe3c341948e7f007a33942ce84351dee00ac2698411068e34d45ef87830f6e08c40d543478b3a3394269843d085e104421a8ef7005600f454e8f1104ba38340f085f484bb012c80b831883570d1c72540cf99ca3c340378dd1035639fc350869f065200a411d81c909ba1e9c3c3841117be34d404987a10f6e167463b8c7b096210d477b885f0e5215dc2338c6b106a2a7478880cf1c961efc12e808f10521fc2067c0290476072426e87a70f0e10445ef8d350f42211c18c8e0d00b60a1c067907520011a8603781ab0d411d7673f8f0d0d3f1a7c78346a180de1814200ce7f1e1a0ca63508efe835737446728f0d18f231f4194822b046a392c04b8401036633f40dc81cd1c1a3b24304827b251204ec0d5830f213d10067868dd1065208d47258097045648c478884010eba1f763458f068ebb4d8c01f8ef70822025c9188f110eba0acc15a81fd079d1d7613e827b1a6a38349378a350f5910062ce840109a63bfa200c09724621002249c03f26c51006788868d1e190ca66e88ce5005216742008eff0926137419487a7086a1e1c783875d08221a2c7888a9d17be34d23aeceff0c0b167426944939ba2339463c8c7d036633f40dc81cd1c1a3b2426784d31ff2182496689e3080e149c18b80f7193a1814141849286533bdc77f859d19ca134c20883291e0e30cc0248d35153a179e3458f10865330cc024804b065110066e88ce50eba3bdc20081b319fa06e42f38e0d0c1218aa200c4b119ca) (ReplayFast.packedGroup 6 0x3842296c8e70bc60d4a0f4c3450c7d04a61aa8128819f07a4067403980722022275c74d0a5912e63a684ea8607090c181439585c20e5222bc755097110660f2845684b30a0420c41df83be096204dc1b301351d6e56792868d4b1d3c352442d8e9e10b2394cc9919890dee1bd8a2a8d83160460a46b58eca349a359c74b008d1a9e7188121197d1a7e32b829d0d4d1a363b2869e8cf319e434680708d43162c770882e8d3f15e48ab84bb23f90c0e04b83028d371d7c4c6468f957e1772346c67f26c11a163af804287371d3c1cd46818d8615f48498875183918fe29e857d0c7d0eee2ca83ba8cc3220c80c805380a6020231fc0ed22861e6403a463d90b6048a029c05300ae3e02302c605130118e65298043155918d6091862381d24ab2303c54722f918161a28a1889cb151c8b3420789ca081a2ffc8231e9517d62da91d488a715fc22945d98bb2286a2f3c4db168917662ec899a877b218c81a83bc8bc730fc87b40c1822203021e4c4cb079117764e68ac513250bee3e382fa892b19bc24a884f18990e6e32a839a8bb740bc1ac432f875e0cbc58545d9875227fa17ac7050db60bd447445bf9462010c4d444eb8a5e1b0c2be84ea8b7b0ec458545778b0a3d2c28985a6840f15f4103455d944a019c4c64559978e25d2296c57d0d8614bc853452789822842217c315085d0fb601583ec8a13162c5584225812e422a01ac0350449062e053818a825301540948351025e0a42047c08f1b3a33240e88e7683c307842208037260d140e2ee880b0c0d1376268909d09a51286304868486070494181446f8d6e3e140ab43039eba0c0a233c6910d363c2222bc033260d10fe4678ebe887b106c5d2443b80761572218ce2f1d8608d46db4047808e109e3af84238eca28fa20fc2691fed0cee19d8a711bf50cee19d81b9131236da19dcca7036e334a183c30706763b040db8dc88833016c5554415882a3bc42118cda882b106420d8cdc86530ca47804401994e337c11a8cbc85a30e546d682d11a890e5616782e71ab50cee19d830686030c0477d4347868e372465381d91b6d0d1e1a381cd039e33721a3cec103a2334a19ece3d1b8a08d4775433b838a06ec6db43299b9208d472143199a0608d468943079c0e36040e78dfa86073a6c3a243019c8208d46e342f78ebe286215cc67f0c862882134c59b0d6906b64118164835706b40d5402f8fee00ba118c231143509868cd8585109a0b740a980e12452475a12cc0371811093e8cb853f0d9d08c63a68a18844b43e403f40a1a5a60282108d19b220202120e5cb0324f62e820d8c7b7067506b63b18769147d06ae50c8761142d062e81c916e81d708ec78040cf80aa00cc0d5408f811e329c0eb8dc8811f072c0e48cdc811b098c935407d8bf217f4703406f8b1604ea027c17b1ef23a6a023c04f011a011c047862d049e17bc6728e991e0e01bc0d981c70312383400488f280df013c023808f00de18b46728465090a1f241298ef71e0e076c0f7807d0baa00ac1bb8e0d1d921fcc3fc87fb009617ec40d408f811a013c023806f1ba2023c0d980cf19ca204470681bb255e3c1a067cdd10c7e01940dc8cfd057238343018ff91ec64692047c047011a013c037808f19ca03ac72588111c1a374412880cf1a6a25a478385fb031648e47c340cf84a20a1448d82b303f60f3a047cdd1008e01bc0678e0d011e3bfc025802908ca121477b85e108363aaa075c047011a013c13f8c6c819f374404680470c7e013c03782830c1e2f8c3418459011e495c0d681b103c6405476482e905ce0b3c7898d6d1f723aa2047c0cf008f0234027806f1e1a023c78380eb1ba200f4126834701d63744126804715f23392023c0eb1ba2093423280471c1a08440928e4b08ca11fc77b8b4304d234d4110c2850942357c2148aab022a4192023c0650506183c0ed81ad1f1e011c77b92b306ee00ac92940eb824a392c11a80eb19ca204470681bb102238342fd81251c9608d431c8fc51a6a0a140288aab0942084634e8efe81d7119463387a70ff20ddc77b869d08fe3bfa047c08d009e01bc0478e0d0c063c3423287c91ba204947258639046a08440d989bb037233941108d35009a022c42187bb01d61cdc77b40eb806203aa110c033050a014496d824526462f84555843b220a11642b0848884231f246e881251c9608d42ed8603042234d417b87a109ba060c6728ef703fe1cda108c7c91ba20a141108ec903ce33940ff821083cf00a492c87a70f0e079a110c1fd04232cdc15b41e7809649b2092c27f0c96080a047c08d009e01bc14181e7015a0aca046c06f1e220234092804f011a2c940474125824a3c1a0c5c5d708ca120c2428eff1dee00c4281408f9e22023c783808d00de049624186931dfd023e6e8808f011a3c44027806f08ca3ffc706818b024a120c2428eff1dee088467281ff042108862f080310372012c20d924124d5084615980d10531062e046808f042103ae3fb817107ae1e0400384e301b203ac51c8d6c811f0234128804e811b3c44027808d1e1a023c3ee408d9e223c34027808d0f921f72046cce51e223c346e882211c1a1f7478885fd03723c3404682351c9608ac03782251a6a49bc3d682311dee11fc0c542318fea3c342ed81710c6a11941eb8781105a138c36086af191a3c4a112c04f04fa)) (q (ReplayFast.packedGroup 6 0x4392093c427112a049c4d744bd80161d94505800b13da002c0568535143e21ac41e91c7140512969128d0c893b0e043f7449782d62a42228c45115ee0e945be445187422b9a1b9c373069e0d54540437394ba0d4459f435792ee0d444d742bf931a1d7c30f8206855b0e0424b429f87462dcc2808b0a843739f48048e76831f1c7467b412792e61b14051c8751bad004e50493591349002e009821706de47741568b4f001611440a38157015a346407080a90ace454c1a8831106260c3c28d91d7051e01747c040138016114419380a3205e42ec0a68797169e14747aa85130a32105c5c88585024e02b40ab85b90b8200440a4862b0026243c4888909121a15fc32a88128147002c22880ad024e028c2c28a73138226442ce89bf0e9a010c4db41278b0a051c05481570796090c1b780e105a9028e0058585028e29cc05680a3024e0f443a5821b057e269c4f483b10b2a28bc091829f0caa063a15fc59d064e14f412589950d8a2952125c53d0453010c2de89e084371f14521418f8a7e356474140a3801616140a3815701d229cc056859d064e138c093811b0a62028c1e891d70e960afc1b98703031e072c10cc4e30d0e28bc32a8c5883971b6c3a691e2831f290c3af85be824f002c056859d01460d441e8874b0ab103de31c8ab88147002c2c28a73014a051c0ab80ad0b2a11441ad87d10a8e03cc093812b0f7e0da45a782472072028c1b985670e2632744208bab0c61002e10c818f00160ab407b8351015a086c1e8874b06ae269207bc4bd0017063c4d280f7039640540c7800b0b160d442b1821b956a092c09641cb81ee0d44005858b031e1d2c09684a5134904b655a8a4f00862aa207bc00b0b16063c22880f7025a008c47840f7831e002c84f82bb01ee072c10d83d083970c9c3a589a50b1616240e58bf9076220445e1877f177d03de005858b0abe063c228822901ee12741e840f78e961fec4d280430a6e178c5cb400b831e2694283811b01ee002c0c78563815a02841ab44a5831e1d2c251c0ad06af046c586400b969e051c22885990e2246a4376830d001633ac18882bf061e475c0568ab10ab609245d984a525d60d5c04284a300c5072e5cf81cb134514de5e186851775004e0098841183e202c438807e8a0f063c07b8351149e2ad43e4824b8e961d3480a8ab681ef063c0a38451015a2ac48a982430496091c1e8835b0e9603dc096cb5b159503de05986cf025a04ac07b928700262fb428340f78256210407b8770814704b409387391e8201ec35c8d63014503de8d480f71e81146e10b828f012647742b180250e0e16e47da8254831f063c1568ead0ee20f4225ec21723ba0dbc68c87131e822ac20c7c18f043341d485d87f8831f08640c7863f0fc2146c1a891f1015a15e429b8b4f064e26a44ca889d133e1c1436d86c500ea420494581230cd219d425884bd09b626844ce8597080e10e48bf83f50a82024c68f811315dd1f8631f818f06a21144193830d0cd202b4932876523e2267c30f84c10d8a19543f0463f82d608660c7835112ea063c1a883270c7e263c4c6821912f518fe056818f06a2114480a830d0e9619a493285ad131a25ec4c285350c7e489a3fcc45106b51f3e0b58996831f086c0c747cd8af21d848138bb48437051c3e6821b22a51f3655d8ab0893b051c38883750437086c101418f831e1cb4228832706b602cc056849d165a1f3c3e68b408f9f1d448878887106626fc29a8a1e893b0c9c24e89fb0f9b1d4429a86c523562184824888d0de727641d88996893b1d44193849d13d220244d3449d8dc61d442bc81230d0e1dfc49588131ade0ebc1d6846915c5063e228832706b602cc056818f0af226fc29a87610642167c41c8833143e26ba0c7c18f13fa02844d48a4313d6048c8c8908311c1063e05681470e2208a41e883750e96063c3e686cf13f6276434389f30ff219543798e8a831f1b3c0918687031e27a424e89a6831f14ac36f909310c221ac3e7883d0496063c8e389e0831f063c8c88e1b0caa267a409c6db0e0a1d3436192e52125204608383af20d24232404c10710ba423210cc5350b79004e61d8fbe8017007c009800b003608623fdcb6316522f0c2f18b9e8ff3187c14f8e888bc70eac0c785e309391fde98f89f88f9b0a7c4ec449d8756063c6f9445188a203bc24e80ef08a214fc1aa928d169e0ac41a78147082e117490380ad22a6085c3e68a4313f6114e4d38453145d1f362ce87cd0fe3265c02189f28f9b0c9c3e2859d0ab214f41978995075a2c2a3e2c59d0b7d11468a5845101de1bc62c48f550de23472229c65508a51146228877122251146388859906aa03bc3e287cd165229442bc8537028e2ecc05684510fe22c7a3e6c7c5134a03bc1a785990e22051c5d984510a6a0c9c05687cd15e215e43f8c655098244648e347cd8dbe1b14659899e8f8b0d548f887111a320d541a783270f8a1f34081853d008646a415d80ad172e2eec3eec6df143e0eac84447cd86aa1f2602180ad15511f160b580ad0b5a4c7c36f928a8f7f2ec44ac4061821e166437680610cd91ede16382dc84332d3c10c47a78c3a436c41c4799802a30823cac6df16211e2e3619116866f0cdc849451b8ec2146a09bc617026d1e2633892a28ebb4bdc3ca46b595ea0da231fc83b053e215435a45e38796) (ReplayFast.packedGroup 6 0xdcc5ed8a43145e28dc3718b84867316140a0815701d202a405680a50dbe0ce48f1846b0246030e9488667190203d406184cc88d716143cb80ad256e0dcc29e83390dbe11ac2368ad50faa2812236c7d5140511ae51891c1141911461038451210e2632228c013040e1b7c1de80ad001611ac228908712f626144c186710caa187425f86a488d7161495b845108a6261456a898688a724648b544518f2e421c4c743738b0a4adc0388b4f082d086e3a583ce840f004c2ce821b015a081c1258451057e167420f83730e0a002c19c853d2702002c1e68add1aee008a228c00b26f1081e00593810026167400e80ad23361d2c20f87d10962002c95c812304360f3456e829b0046443c1038889145e27a442a86551731092e34d85588437002c00985850b3a4de49c080ad15620afc074841f043611442ac910f110a40d47b588070e0a1b8c2c2824b0afe195444587210d7e114c09186c309d228dc95b8a2488a714fc33384f3096211b2125c59d145e267c19c824a88a32ac407480b302462414229441f8b7e290a19ac46b1411021e0439042834b002c59c409b8016008c1ea4013834a004c19a86f101360c5a1b9ca430faa282a04dc5890282055c7fa80a9014a0ef42cd84db001641948d983cd0a26148c2928023251a107c2e18945123e24c415e809a866b0dcc009c1a500260c5c05486f1014a0ef42cd84db001641948d983cd0a26148c292824d251a107c912810c8027004c18bc00b0935004e19a89f9084e0cd44d28317066a1144082853d0672004c02191a91d5a0aec05687dd172d1146056812c866b0cd43e78335062e25f219ac33502d60ce436f928b098202b44cf4335862e14d419a442d96021dfa1dec00b27010dce18b91f0866b02b414485ad0f9a008a0d2c00b03490c5e00580ad062e069614481a50d9e09340864317a60236c482192252446021a0d2c00b0512126c0a387110349043616e8ff5109901ce039810c8437086c4ca83ad0de50c561a5833513f50c262288b0508a22e241d58bac853f269c4ca86db069614f430f8671053d0afe3af874f14850a7e27e895e8513002c1e640618cda4b842a49273135a0182103c52f0c3e081a10dc3af0de5081e36d86c312c62232061c0c3035905265068a0b14061d5402140a181420a244d241278a7a16fc36d8b0b102a0ea42bf899e8027004c51f408781f20fd4093400b8016021c8438023001641d48a88589015205040ab80a50ab602b42cd8f4b0292144c2918525251a35649908268810f06cc0059075210e0d6a005c21b010e0d3c4df82bf0436021c1a783510016081c3a5922922020844367855d14161a1c14f420786a226341038a0b07020d442ad8585134e48a41e591f50a7e16541a7835114860ea45f38315062e2acc43b842d19b211e42ae42079416081c51d42bf8436021c1a891f084371d7c10d429f8702338a10dc2bf0a7a0a7c043834f06a2002c193830923ea48a41e58373043626444e083a91615086e29e849d13521b141c0861f0cb647641de821a893b187c1c0853d0b3a3ddc2df90cb010a18c4513806719b90dce29f853d0b3a266450680430d8a4764501866f06562812184c00b010e0d3c15f830906af081c09143099362048c34391a3212a450a15fc75f010e0d444ba829f010e0d3c1a882fd00160afc8fa830912fd086e362838104350c262ce83570ab2263c1c0861f21960ea45ac42bf810e002c1a7835105fa0c9c091835712fe0e0438482be853f021c14f875f00160d441a7830906e62c145658381159a02b458e437380160d441a784a3061348ec3b086c512e6242c932429f810e0d3c1a8800b053e2a3c1c080ad18c90a7e193800b010e0d441a7923b0ec21b144b980a324c9081e384849c810f0a7c4fd829f040e021c0058373097a002c8fa92290e96282c18487d516550c262c4800b02be0c22216ca2f148610b451b44bda4521d2c8fa8a9114a211ac55c4373853e021c8f8429f840e021c0058327053e0dcc8fa92290cce1d2c25884bd0a7a14045768afb0db61b1440a91d90afe19a43378af11d662bca280c3270a7a2dfc58589fc897b48a43a5853f0b3a162453b8a47150a010c84b8a7b110e432c1f98a7886e70a7c4cb80870fee0a7e1038589010e002c1b9829f097a057c08292290e9647d429f86df064e241c36288630f8e40d44cc82bd07022dcc81990a51d4e03a408e857f1a7a33443308b20897b47d4005853d20ce0cbc506429f840e48a43a591f5010e002c19384bd14920a7c52944bd840e48a43a591f50b3a021c005804320ce2a2454990cb065e14e4543437386e6002c0094373810e002c19383728847471c4cf43738dbe45a491d4207a2a2021e043930112c2410c07c9225244617c405680a922aa049e8978f70810f002c19380870b3a161400e919b0e96057c367812706e6081c4fd415f9fea057a1b9c3730d8a0e047768b7f132d0dce36f838120ce0a7c3408b26824f282c4f689990086048c297832f015a2f42043c127010d081e15e86cf07020c241028ea6810f002c2118207178648bc5948bff070204fc1d0857d0d921acc04342078236081c1c086b2840f0c9c25e8373177e187c3848381040d12f636f838120ce1a045914423960a2f5c34280ad179d049e1aa8327097a049c4fd84230af2269c09f83a10d0e))) (q (q (ReplayFast.packedGroup 6 0x4d40918589157e264c4528141209e347419689c4804725e409a8123056227248f989c50562272409a8123016647cc14f8c27020e271c09f8abf138e435c44387d30dc604d409180f92602162402282c5057a1be4011830a856307a40b7816d12f20a7e4c981350c92048a09ac135053e0ac456c4135865e40bc09a89c910b62712197c9d5065e04d44e48759110a40d43be432f96d60ac609a89c903d214ac2ba82f4853f04d44e4816d03d1096e0d1903e826b0ac412d81e9157e0a7c1a8810f236a152409a89ab01d2275436d834322c90a7e14f81e902d60cbc36d829f03d215d42718abf066e29941a0902b13861c9c4d591bd1026072c495928b08d203a42848a6686831c14363852b0aea22144438f6b206a20cc7cb8a4d0e490cde36d852b0e1604fc1d49097110a221c3ed8f6b10663e5c8498a4d23750cbe197829f86e6096e12d88352092271455f908d053e096c41c8833106a41244e286e309c62afc7ba8ad10e4e26ac19b8ad8853f0a7c85d825b106a41244e286e3157e3dd489a8669068229846b0866f14d10d064e2825b107220cc0f48fd713a90ac61a089ca84b70a7c0f482b102d6096c05580a711462294415899284b707a455f825b18d50ac614f897921760ac44c94395957e07a429591c703d22afc4e6858b156203a456f89d4869720e44198837206a20d4824878a853f27144e38abf053d0d061a5834103d215d455f9073106a41244e290d7138d0d2e1a081e90aea2afc8398835209243140a3834b13860e5484684d9132613b44e74395868227121a5cabf1eea27121a0c37303d215d455f907306960a6c5a48341065d0d2e1ca89ab03d215d455f9073106e3dac1a590bd0caa27345698b06872b0dcc0f48575157e41cc41a84e301de0f3415789c320921ac21b9d07513250d2e83a899303d215d455f9073106a41244e3909713a90d0636d883910660f34193909286732a940f4432fa41e07a2158c9c513aa07a4295832e853f435c443883311c227520f4c1e913a6161455f88a3114a0ac42ee41e993a6244c0f489d713aa1b6c382829f1622218441990490c2249443f689ce865b1f544e341e993a607a44e4832d003a36d2196c01d0b0a14b40a090ed02ae298c07489d5157e0a7c03b91c520622d9443c877c83d3274c00e858523ea1dbc539812312262afc5b886cf055a29945b581e9068a019c23a8a0713550c8e2d88770863719b43b84317836e381a14fc123053e160445188a5056305041fc429f82460a7c29f8581157e244c914866709620ac4195899312f2273c16f834513920fcc3b7861113ad0ac62ce868e853f03e44898289082235ca146c0f91ae60a26333847f18a5092e96f824b1bca08dc6cc424b846608fc7304249846e33fa114c27d0565086e6478a75046e2bf210cd28913a1081e04e89431efa15c20d3c8571809052613f827d0e1d049e2c3884881370e0419640618966203a02bc0d700470e5417182cd1a81004e8ac8bb10ced002e005806126f20afc005801300c24de49c0907500ae026c1448023053e26a2061c53d08a1026e02b801320ea02b4144809b12e9015e0308289004602b402b800b00264e0483a93790f7e02942ce80c3083e051c054824306ea0dbc38a81a71792049c4f48341076219c476741278a7a0d2c11440c38292107c09389e9018628ba093c345024d028636280a081370ac403080a50026002c9c090751d2e043c2a3801d0fa247cc30380f30f7e1b3c59e8f3707e240e497080550812439c37786e9028e21946aa405780c21614052801300164e042ca859d20ea0a2415880ad04964ae474b810f0a8e00743e886070d0e1b3c07987bf221a3cdc59e8bf707e2248c81c832321ce4b8402b86ef0dd2051c266845f10ca1742030c0610136004c83a89a6834b051c1ba406180c2026c51f40c38e0a0e04816905280c30c5c0b5809b00261bb4005898d23e64c6c336902316924e040d286cf01e61a1c34482b10e9201843ad828d0eba11c204dc09b0016086a050c34507023b1a04dc0ad002641d4005820709a6030c3b883d501360ac430f86311e6212cc05040c3815a081c269800b079a0694158861f0c62086404280c306963b5466a806717490866318801309a602a439a91f30cda1b3c98386c51e5e3c9421e8cf2840f0c5c056801300164e0483a85990dda0fc41e681a5056201840618219040e1504052928d04910866005801327020f341588061018606941f886ed0b3202b483a80a9014a081c2c4901b02ae0f7418d42078a7a048c36191a310d620f410389a50d0a28b2103c16b0845030e009800b079a02b483a812d0b5a14d4927883b10aa0f4c32a89848027081c4fd80130b0a02941038219015a05040ab80a9018644043a58338818703a43cb80c306e64ab4091437397722ef45898bc08673002c0098585014a081c10c80ad077a05040ab80a906724adc1b9853d0f2e27f436d83a70afe2b549a18ba8874f14f45d38b7b074e11461a28b0a86730ce48438a8286730ce48438a79018629ec5898a7e86731e5c2c292b708a629f453d8ad51509086610382190ebe27ea10cc20713f6004c103859d015a1fc2103c20700261e5c15f80130b0a029410380ad0282055c054845108d6030c19c80e90f2e290c51281230e0a14ec10c446b867216143cb80ad256e) (ReplayFast.packedGroup 6 0x8ac91786c5199e39221f8ce651d3a3a7c6688df71d420fb412f8d230fe50f9611588050712011a1f0c03b02a63f7c89643df8aba26fa1eecf1b1ca208dc77441b1908e06c21eac09700de31421e9c1c324e90f1e3598f0c84b7055469640118022096a1e2c01108b5021e0088086818b004406240c1802203021e1c0110aa90eee00883ba831700440c5404f8022013a134c01104d106b600881ac877b004464243b18022112a1d4c011082d0e9e00888228747004450a439d80223f321cac01115d10e3e0088d1c86ff0044223437b8022118210ec01104390de60088e8086e7004497541138022044a1b3c011089d0d4e008916e8683004481c4339802240fa19bc0111ee10cb60088f78864b00442e8402580220092022c6db0e0a0e240224317994235ec0e18d8a861708fc1858cd7036e32e2185c1cd037237fa17ac2f51bba08cc72c42f5847e08dc6c942db85b6073c68042db9b0207146db42d59d820c5c6e442d19e5a385c0e28ed6859f002c33142c5a4863602075c2c51b9203ac73b42c5858a08e411f8e86858b377411e8da0853f002c7d5428b9b9e378c11e8da68433002c10c8022829f004428f851900b2053c561802484ab401c50b40f1814e02ac00885fe81cb03c40724251839a330a087c5fb021d07a61d987e50f2102be07880af225a006c39d413f8cf21d0208bc827022e12ec5164117904e28a2007c019001e22e2052c5790a6a0bd2007c13f1166003c05284a5022e052607c80e90e1242dc091413f8032003c052809f028e16742e681770b7605f408b90430da61dd475c4117822e003a056c0ad0045045e0b78890814b1da4007c17b02fa003c01080a5027e23f41bc8117128224b4205896e827f0b7c4b741178dda05e40be811706490296007801d004200640bb817d244a0b741ac801d027e05a4052413fa1da226204fc7111725003e00c800f1171008600c88b8801f234404f88dd001e0064010813f25fa238a09fc0c3120100860b48020814b0b7c476402191a200642398890801f0084007919305aa00643b9409f803205ec0be836f013e25544a4837b071e24cc83a8902813f05ec0be836f0032027c49a83a30752249483a88f6813f05ec0be836f073a0e5c1c888f520ea248202bc05705a1020612a89d100450066005802302f605f41c485c902ee16ec052809f010200646d682350cbe38b209ec5bb1155029600580230b9205ec0bb85bb0cbe274204fc17b02fa0dbc45940198102002c011837f02f605f41b781770042003c1b385531b8a0f2c16d801905aa359a040c00b00460dfc0bd81770042003c0be8e2b1b1a0b3c16d8e2f1a9a0f2c62182d50d6501c60528022803f16cc91040198d663bba009c00b0046004c09e910480270dfc37c40118026004494888d48027004c00883dd12c2167414f401380224a3428985890b8e172c37890650e2e47ea008c0130ece4a74038809f003e466c00880190b0a169404085b90b8218a42e586cb07ba3ce467d8f2b0842230a00fc01f027e16e42e3923e803f027c038892f02921bf4264801f0aee232a0a4c013076e1dcc04f892f0b9616e43658071088a05240f4895d0caa23fc5c08f0b06fa24ea0f4c09f125e004c1db877302922e0400983dd03d20df432a90791de60f944b541e9928e2c4c49f41498b72027c03884450026172c36581e912ca255c30e8f0506fa2e0449e413fa556027c2e385b90cbe24ba009c013013e002c2e385b90cbe24bc955401380262e8c4a940138292004c09f832d129904fe04f80710b8e16e42c1892f098e197c0058c968027027c2e585b90d9601c42e383df0516004c4978f61019a1e5c32f8c6d027e09441a98e7d1d0a389c1b1893685170a2c0a4809f0b9616e436585c7129a1974005876f252a3cf2145c1490e960a2c3af896485170b1404f414988ca0c2c00f832d0291007e2dc85c70cba027c03883dd00220f8400f8d7109923d7c22284a7050a0a2c5a881f926550c2e2dc84650b8e197404f85cb0d9601c41ee832d029219546b88445171a2d440ff8e8a8293254c4a78b131295027e04f87770b7205242e3865d12a2172c365929d1e7a195446341e98d8a25920a4c5c70b721db494e809f0eee25442e585b90d963cf400885b9015a008c0f48e8f056a052473182351f4a379a04fc30b065e25c404f800b0b9616e436580710b8e1704196865f171613144ad432f8016195c011430b80160c2c01183370ee2171c2dc865f0b961b2c32b832e866f002c2e385b90cbe0c2c011832d17161d0c25888db0af214d42cf8837206a455c45b432fa53a3cf2196c00b25550c2e2e585b90b8e173c2e08966802701c42e585cf07be16e43098f611a6e004a162cc8300e10ac615883c5078e3b0a158ce79078639b214fcccb113907a615288bc827f22a45c6800b053a008a087c15d12d9008e01189d7021e41d409f81e9138a271c44a89d4827f14b4087c33913aa043c4e380b3024604fc14f89c4827f008c0f4899313ae05b44e4810f138e051c3888375067219b47c5830c821f07a44c989d502da272419c8abf0af2225485289c510fa043c1a891f3107a20740919073027e42444e5429f8d9207a455f918310d620f41ca413f83d203a45834135807a3e9c3728fa0820f0504276807120dd01161a286c510cd008e0f4802302d6)) (q (ReplayFast.packedGroup 6 0x21452b81131ce6145c290856d00c60cda16ec3cb05b90a36005876f05660ca41e590cb047a0c7c16e828d14ad11e6194817b01e20f2c05390cb0ede1d2c2c1800b0b2a11e4157827b0c62183c29f828d0512199c042815308ee11fc0e38bb324121c0c11e86bf063e18ac32b8eda8c5718cc30e9215167644a45ab4479824a080c09d85f508f1183e19481250796432c3b7800b056618c4114827b08f2183c2b6823d05bb1b3c16e460f828e183a2b6c17b014e02ac8658583001616540ab8571094e16e43e885a701c2021428785130b8d11e66308c630d16317a194c00b015e0ca423c83cb09aa0b642348585007e00ec6298ab10c1d11e61e792290652002c07784790c520ae615c82b288f348a4077832900160acc88086310ada09fc23c456d8016288488084cd245203bc31891970a1e0ca41598585258e059c01d81570ada12bc114847989aa002c125847905e918a63a38d250e8911e63aa861f13810ca600584d5010211a404b8585007e00ec2ec8c531562089c2e286d11f0a0b5a057c327079a002c19485850e960c9c23c8537015e055c5588337007e00cc2a08c530c52183e30785548c53184c26a859d04361562057c00b0c2602bc157803b26c6154c1a184d50cae342421e815d1321184e8d991930076154a307c5c50da2311a057c3290ede002c26a80af0b0a4adc1b88537155646cc22786571a1210f40ae860104f22652300ce5d1e1208cc6f04345868a2912227c4fd028e1762137c12119bd02be00580af231209ba21ec5dd1dd509be26a83270cae4a7a057c0af06522d3c2ce800b09aa1d2c2c283a91562051c2ec82f506de187437a865723ca47b436791f3068a1802057c00b06521dbc159859d09aa1d2c193859504de113c11a82f50a6e18742c280af087a0824855860f20ea1a0c300864702a6086a137c00b09fa002c19482b309aa1d2c19382f508f2187405783a904dd02be00585850b2a15047f986cf015e0b72137c5371f96167421e860102421004137838317050ca619383ce85eb0bd419446078a36002a2ffc40f14dd17c68a486308bcf432c26a400d803600340b345e3839e361411b8d7a8bbb177411b82331ba917766c7823f1ca51506019803b0261107e20f85b71e810866005846b04310e3e5fe90750282002c1c791dd02c615022ecc157007611a22e8c6f51dd1173e0d9875c83bb077400540c7838a031a09fc17b027d17362be88128b7314c4005423d8d7608f2281c1790b710c4e18991ee86732d3c19c44b982fa1adc192449591021a821dcc74f092908061008502816b28dc4d380b513d1072e48284b90772072a2e5d1930b93003c10e442d9436176421645c780c600922e1cdff1db62d0c769443199ae08dc65d42d988620b646c5823f1c710b6611982371b7d08f61b68d7c847308e46128c35047a30a211cc2d9047208fc62b42d998e208ec625423597aa0b6463882351851063e38c85c3031e33ea2e1c71b0e3e33e2256c4390f3212b22e0c3731661071e65582db0b820c2c0e381d91afd17061858cab194a071464f45bf8b82170c2df8ca28b8708ec11e8ca68b833334656823919bd16fe11f8cc88b7b18ec04587ea8b73024c02d80248b67144483845ada00a11d2231c49908c51696302833f1319161e2f2862e8aeb16042ba82548b03130450b45758aea158c70785268aeb2f9470785628acf130c4ce4563942e12ec509426984fa46ca02ec0fd09b60dcc0d6805d04d1081635f93010409156e325822687c3120c510422b84560f822aac22b199d0f5611583d48a8708ac7e4413f845604fa09ec22b027904d61158134815f08ac0574229845608a2103c22b040d14b6115852c834f08ac0d340238456150a005c00b0045154e115914e8a8308ac35a440f8456103a29dc22b0bcd14de1158c50844b08ac11245318456355a28ec22b1b0501be115806e809f08ac027451b84562012284cd470045141e1158fa6829708ac0a540278456009a280c22b20bd13f6115928889db08ac55344e984562faa26cc22b18b9036e11580da897f08ac5a644bd84562d82259c22b161d129e1158ae081a308ac06844a5845621fa251c22b12350ff611583fc893b08ac74d42238456088a24dc22b2495125e115894288f308ac95244758456446a238c22b20ad11b61158b5e88d708ac9a2446984563faa230c22b26ad117e115928488b708ac606445384563e72228c22b248d113e1159236889708ac61f4447845648aa222c22b242510f61159120884708ac425441f84561e7220bc22b1fc910261158f8c831b08ac0c643f984563e221f9c22b1ef90fc61158fa4848f091c011424d849a008a054c0a90045090612080228487090c01141878456061a0c4c22b03110ace11582b2856b08ac15a42278456089a09dc22b02750aae1558022842f085c01143e5806600ec66f811d1ad10af60aa8f48831702ac0c54087a602258407c808705122cba116c2d9057a08bc1168c28857b312c1198c2484bf120c07541dd83de07dc0fa81dd064e05dc115835501de0d3c42b8f8909c60f941c483f1078a04d49098f2904be08ac2c481a70a5204d47a28f29242603a43a5880502fe0fcc15e86c507f1097e7828ce31cfa382c7768ef51e16097c40c43f9a422207a15ec2bd05f6125c40f42fb943e1b1417d886287e7) (q (ReplayFast.packedGroup 6 0x62c00a87b6819716b400540898016135404480cb00460abc1e5800b2146084c28086450c820a640d290ff0341022601183cb036e002a02fc05f01a216ec00582af088e062404480230796135407881af24ca06de1c48306835f034402f800b09aa17ac157844703120224328802307960a6c3a5876f017e153c04281af063e32aa0d7c9c1137e1b6c3ef92f70d5a214c41986730ded03460d7805f0016402c32081a50046150c14c84d50a3a0abc22380890796120c06881a10cce0ff462341af8016017c322900a834304f426a80f124ca48ec1c1833a8313017c15780af0015032e157800b081e416a044c2af00be002c1e5801909aa008c24187d1063612144b0818b002a147404493370f6d02fe2f3800a815f103c80740898c5a0624098405f8452017c0d080bf04fa09fc0bd82af07960a6c3a5800b015646cc04480af00ca06bc3188083019613744df89b50a7226e497b89e50ffe08fc6ec41af82724992057c08900be09f48d981a10156025c05f817b00460abc1e580af0046017c0bd827d012e068405581c3017e002c1e582af236602240d7858b066e0d4c0db80c5093a15c20e1c5190a2a13842e341b78156025c0bd85b901c20094057c0af00c7143c2898062835f143405740c5828e4a642b840af87624992044c05f04fa09fc01182af04ae0f2c057808905b60b5479b843e81130f2c12b82af0046017c13f827d015e002c04480c5047e3b5c6ff8f37037634a2062cdbb1b8236fc79b868b018902261e58257055e008c02f827f04fa02bc0058089047e073c0db8d291e6e385a044c3cb055e008c02f827f04fa02fc0d0817b236602240d7834323e106be0c580cb25c213443188dd8815f002c19d81c706163d1c422800b015e195c6df40af86be002c1db80af038632a46578c8b02ba0bfc2fe804d03321f8c1d941a180be008c1e5800b034208941c4833a834302fc02f83cb04fa0abc9b18541068d02fe02f80bf055e00444df40bf80460abc1e5800b017e17c432b82d0817f002c01183cb055e017c2d081a10b461dbc13e829b017e195c69441a18c623d1c86585d9028e2112062cd2905aa08fc6de40bf82f6185c310861f038e025c112803321960cac0d6863317ea0ee45f74089838a073c6c2868b1b0d017e01182af0796002c16c81cd00be022405f8f3705ea07140e780af8cae3612044c3cb00160b6415789bf015e432c318825280bf002c0e68023055e0f2c02f80c501120d1c16c80bf010a110417a82db038a178a044c00b0cae002c1e5802305b207340d0874b055e017c23f80c5021a05940ae916b05360a6433486a910b220f40d7808900ca200c427904908ee258400c818b25c2134433f81e9162e188479b82f483d331ac5938b15217a14cc3108551166906be565896118d62b220d0c3cb0046017c062916b001604340b2815d05b20abc1978dcb1c1206dc17f831b157905962ee833c821b342418c823f0491031600582af0126034405f810d0a8204c4079801906f203147b784d0817f02fc16c410da4ca227c078405f8796002c16c8023055e133c245805f0aa60344066854124ca02fe19d80898616106418b81c3046e361202fc00b0a6e0f2c16c8023055e46cc02f926521e6068419d8237047e0c5a02fc00b07960b6401182570a82059c044805f0cae10f46848dcb1c1205740db82ff009a23e40c8405f8796002c16c82e1001617741e5854102ce022416c802304ae0edc124815d0cae36146ca82ff009a0d8c0f480be80470f2c005827b05060a0402f8165021a06bc011854102ce02649888d2103b3045c0e6c301039a08dc11f8d90839b395c1198dda835f08a40b2805f050209ec15783cb00160b648db91b324ca195c0d0c43d034211241198250821b059402f828104f60abc1e5800b0746008c16c810d236e46cc932828d0cae068620081cd1b950436011828307460f2c0d78c6f20c205e40c58ce903421b3c08640238746059402f827b055e0f2c00584a1004605e40ef81d9007a35420ecd265051a195c0ec41af82f206ba224c24902ba106409089748833328411b8cac8493092468443a382ca1dc21a3d1b324c9059602f827b055e002c0b290cb0c6208a4129c31f05e907667808cdf03b23b0a0b2c05f00160a048d9827b055e061408ac00b0652269c32b843d02ba342202fc00b09aa002c2078fff05060a042418fc3090a0abc12982dd07960a6c08a8165068e112402f92650ede199c4e089bf07462bf4074840280bf120c0b283cb055e094c243827b02f2002c02f813105de14341158153031603cc75281a106d204320b2d1b702ca10620d7d1b700aa062a0c4c5ef008206220b2c3cb02f24d7409cd2e10315017e177813918de2b6c28f805e822b43f40b28115035d0e8e52d845714b10c7e2e792f7137d0b761c4800a851b16c45d74229855e0a7a008c3cb06521dbc2c1800b00223f44241847b0c8a051c2d38bd3047a1362008c3290796029c86585830016165400882af040604ec2da85c50bea1b3432b8bf0802311e4194800b056608a413d828d0022136c14481530ad900461948479051a002c159827b219618c40bd83cb014e02ac2c1859505ba0c7c2a387d107462d2c1d886cf230a11dc3cc85f702a601ec00890e6863f0ca423c828d00160acc13d8229219605ec1e580a70156) (ReplayFast.packedGroup 6 0x2c011805f0566004400d83cb002e049427e8c6d011211c428885250b16055407d80d4802f002c01180172366017c159801100360f2c2d880f305b20594086815d016a03dc05380ff040a032c32b80990d56006204cc00f013203e426886cf1e6503fe0b28017021a05748d98baf068a195c1368e4481ef133c0ec40f3801614742d88fdd188d005e00b84b281ab12cc26781172366073432b844f044a34e478c815514ea035202fc7710023006c011876f00be004206ac15d12e9017e005805f0b0a4adc06a85370652113c30981651f9604340ae89a681ab131c759866707fd017e9ae840f1f623aca008c76f0036008c1e5800b01fe03dc86580172366004463680f3090617fc29f83fd01aa02d41c4837100be043c7628f0f0dea3c0a087c2790f3e1b0c782861d13bd03561b880d5021e08cc6988d330d921e7a087cd0b1a0e1a4c68240d59a36345c3498d14802f035400b80f08023006c3b7802301fe03dc05390cb0b0a0dc42ca829b001646cc0878011027602d460c8c13047e305a087c165021a057405a86570c0209e44ef8aeb08ae2b9207bc00b26ba154c9b180f681ff1614005800901562aac9ae844f01ef184c08a40198032062a079d35d0b06120c2d340c7a47647c48ab853510fa20f49274099a5c20d02044c74920c2088a00dc3cb0016022414f81f12272026400d843119a5006e005802301120a7c0f883cb003644e404c80c7197a0b942838cc6818f119407b800b03e2076c0d980c719be00f47a185070b6e338c17582d3193633443458eb701c20b1c670839d1791031e00580c70bf60edc11b8ce705fe099c1b181930f621f941d9815902ba325406a858b08b21b8417f836304ce17ec0c987b10fca0ecc0ae8c9502b60ed439687b50f5a1fd43dc8c0f18221194676848907ae17542148cf50c7605cc3978731042a000c1f5841d08261de417282cd1061031e65c8cb5046e32c204cc3cb01120a7c00d8465227203dc0ed81f103e606cc00580ff018e08dc08780f30242026456b8e1281e7002c11b846500960264079826716860b942838f2681e703cc08f8f14821f08dc2328dff1d9a099c37085c2818f03fc1e58089053e006c232913901ee076c00580c71d863aec6fd826710323af423f869d1d7d031e89c808907960a7c00d846501ee076c0d98121018e026456b8e02818f0484232800b0096047c370800b076e3b9417f80c70f62141c3eb8ef50dea0d3207fc3cb01120a7c00d8465227203dc0ed800b01fe38bc6f68e3d0096031c3d686e10fea0ddc71f40ff801644e404483cb053e006c23280f703b603fc71c8deb021e1a7471a410f9c6211fc719881904ea09cc71d82211a2103fe89c808907960a7c00d846501ee06cc090810f009603fc729869d1c9e11fc726811f88420ddc01587d8821f022414f81db0016141c1728dee81ff002c2fd82ff032e1eb417182e50fea1b841bb8d4f088a395207bc1db03e207cc0d9800b07ba03dc07f8e431c6e0b942838e5a81ff002c1db80ff1d82381c09082ff0096099c0c8803d0f5a1ec43fa87d70dc20fc4283834d1de2174c782802b0d8e0fba07fc00b046e3b6c17285071e6903de6788cdd046e330204cc6e10015017e77685d11d75006e89c829f03b607c40f981b3011205dc01183cb0016006c10d84450082017c04c82370d4e03dc6f5821d0aa6047c68840f782420b94663409981323aec0908cd8813301040bb80991bf63b046698e2f04ce20643708ebc8133048465a8cbd04ce08742a98c9102ba1964571405f81e6017c1378ec280bf002c02f8099024233da079cecd0242339a04cc00b05ca017e6ff8e391db6154c0878d2a80370a7c0f8808902ee0f2c005801b0262017c9b683f9007a14dc2a9833706ce055c2c280e280bf002c006800b053e076c1e5831d003602249b682c90b6e3d0a00dc29f03b607c41e5800b088a010400d831d1f32038456d86e1241203fa00dc0890016006c20f836e8037002c22280f3053e076c04480231fea006c3b786571c5a0c143628bd68037002c02081770036154c1b3401b8016008c14f80f303e20f2c3a5801b15ba0c24584804102aa054c07b8f430fa20bbc76c84a68037002c14f804103e20f2c2a981670036026402f85951e86146c76c80ff05de0af202fc00b0112008c02f8bc91e85017e02f8d211c9e3c6411b8ee681e7002c01e80f30aa646ca079c59d01120c8c01e800b053e059c00d859d03b607c404480230796141c7a185b70592038c7f981310b3a038c079816281c7195c0714163863a03fc1cc8657060904e627c84fa823f09cc0ae89948113008c044800a81a33d540b183a68113080c2da8f4280bf12c408b843900c1008e044805f0046002c32b91b304d2033408b80f102fa2d3c459813d1c590226011805f096215da011c0d10112017c2588023055e0f2c3a586670246002c08f81390c3e1b0c27f8863206a194a09cc5850b4e15142a386310aba173c0428cd4823f0d0c2c285a70a8e3e6418a898c81a3017c25880890cce1dbc157800b137e27044c884030ce6048c32b857d035203a42e683af023e26bc74b89768113017c15783cb0112499400c80d1027226d426189bc81a30c844de408984520222065c9a109762692044c0890016195c67740898112008c18d800b09aa147409e83cb0196))))) (q (q (q (ReplayFast.packedGroup 6 0x2560058017131e008c448809512ea1e5c08380b11316048c4c3852b0d1a14b44bf4095802e263c005809513161dbc48e93791442465c8808a07131a25fc96689830ebe0e0c91e409580160e242ce8017131e008c00580950e22051c1ba8427131a018432b8327018e048c39386c312ee028c39140c78cae051c00b898f0e2216642c48bb30bb2116423b847b130e12ec77d40958b3a05640058017131e008c4bf898d0a6a1d7c3468c41130e031c4c28e150986260a00bc0951302002c1c480951302002c32b80951302005c011889101be21cc82480e712fe0184193898d212e13ac4ba81070245039e06f80e7130e21cc824898d12be19a4079898b002e008c48b8eb30ab103ce04a80f31301039e06f88732092039a079c6c521de0c9c03040e78e0a27d44c640df802e1c8c362898c812b02544be90750cf90256395888910aa025405f898b0b0a0edc39680df130e19bc64b80ad09621f2a06fc585076e03162638c96812b005c05f8985070a0e6c43990490e5625f483a8558804725ec04a898f002e039c4c080bf131616141b2867101be222442a8023130a195406286a88047039c4c08095131e0d944bd8671015a0e1c15a86571cf6008c73c40e7812a263c00b897b1122002c073898b131a1b6c338878911120ea442a85590d3e432c30e898281cf002c1c4898d012a263c00b897b01ce21cc8248f75205625f483a897481cf1b144584095812a263407389810f2e262c83a897d112a0e3c4bf40e7812a25ec1db83850b4a43b44be835907263aea04ac095001619f44c0409592f60a744ba80e701e62604008809501f244ec288919681f300444bd897f074a0e0c4c6875f1ddd02561c480f3012a2602079c3b70569039e4ba897b01ce25fc1d283831ce1039e4ba897b0e22039c1d5897d228211442d840e78e22166462786571d0613542c5814708da0692071d0ed18fd02fe05f80a5131902fe84380be81ab014401240cb8d9e0ab205fc16d014a269a00bc72d057d004e00980bf002e05b445d4017819622d405f88d90016005c00984d707b615e43b092cb070621cc1cc8c1c819702fc46c800b002e0f5c05981230d0e1d8440b8f72802f004c05f816b1125004e44d8013210e224a009c013019622ea009c89b11b202fc005859d0a6a035400b88b50a5a237c969801281ab02fc83a88af0282163444784d707b2229c88281071126048c24888611fad005e05f8535002e237c3ab8012802f002c1069075115e0e7c12b8017070638f2009c0bf09ae0f6483a88af002603544494013a0ea22bc85d801311690356082858d0dc60eb43a8918d221d032e0b780bf817e2362062c4b1192d02fe469888f017e031416f88ba818b234c46c80c5115e41d444d86850ebe231406588df215200748fa88b506ae224a065c8d92196230429c875f20ea226c2c9888f09ae0f6436d80cb1126040c41288870c2244d43f688c88197021c31a8e96818b234c1eb84d707b2161446c80c5024614bc06588df0f2e30ac3b7889b1126440451085930922230425887fd215d032e46988d9018a048c29784d707b21d5406585911135032e44783a8818b236444784d707b247d404388df057e224c29e8591017f0ea444d40af8d663c4a04cc3f1001502560088046811f0b740234061879e017e00883cc80472f242a1401b8022002c00d805f09aa120c1b084750c82103c01184e9045a308c11583fd20323d5c71086a30d26018202fc01100be0f32030c58f1cf608cc6d2405f8016006c00882cf00be11f405f80ef0bfe018202fc0110016006c611822d059e120c1b0847b0046017c1aa80ef018a47c427b8baf02a612fc71086c50d4639f202fc0110016006c24183610156029c23d8485015e38840078023045a308c062808906a24c040c5815f002a0dfc16b83891472017c20a89b4811347c430f926480c30c7c710405f801638841168c23011e490c094872880b30c9c0778123137e17344e04023890e135200dc0110101005e296814a8023006c01183cb0016004400b8089012a017c02c91b31e96144c2918099039a032c2a98061006635d2065cf4b0a4605042c5845922121cf40b04099a6ba04f407840598b2e016404c935d027a162c22c80ab1f8612a439e8515081a08ac1a9409982ca0734086815d134a13042b38f63133d0166159859701263f2c122861900b214dc20682090b161164884860304261cfc11a842b0911025600887710196002c01182b30962026404480170b2e004400d83cb05361d2c06a80e701e619a424c873f0cf6038c04a80a726ba134c11a8571057a15cc32b86a910a240d48ba886d2475038e00580d5056612c407c858b0156120c11a849502a6050c0078353077a067c0af80e281f34d740b380330a8200ec063821b025903ce3a485211ece45b4257843b02cd039e0058093119a3f2c12286190442127c29b805907ce1d2476e86e718de0b2c07140d5a3663d2c11085250e91032e2af856f02ae17242b580990112005c008801b07961dc439e80cb0126029c98840cb8e1a15bc2af81570076002c0b384831d6e002c16c8a3d01c602d62b790430d9d0266044801106450226011800b09fa0e3c005809700460fcc00b8597092e13f40a38bb3024a00441e58089119a3f2c12292f30a6e0f542c582ef021502260739310802f) (ReplayFast.packedGroup 6 0x3c200dc0272272006a013cfd1004e46a43b880111fa2009c16783cd09063ea475291a90c8a1214328800b2526452428080ef00b20a8c18f86871d11026e04d85b50b162ac42aa409b807a002c03185f31f42031a03dc05b1f95009e89c8015804e025c00a86b70022002c8f38c37047201ec7c280df01c23ee48f6815500760db45a483cd062204ec1ca809b021a0c4c2068cb681bf005435b8f8511de055a03dc0110016005401391e7047230dc06f817d0156002c04b806f0182162c0708fb923da054c012836d16920f34188830f21f21204189834f09de199c546887724ca161c420402782fa0044040801b01e20b3a00ac17d02160b3c00a80f100350056005810b004e01ec167858b002a475c005810b004e0b3c2c580e102ad01ee08582cf0b16002c26d807b0036009c08a84f30a1a3f441b68fde80f70b3c2c5859b028241d423d807b09ed045624282ce802b042c167858b0216045c08a82cf02fa004400584850906049c08f8fd118da025c882836d02523f7c7708599185a30bc5a4818b02ae02ac1e68727002a3d04095837f1466301c4da8ac7096e26f2094c01116921ce208fc117220a006a08bc00b004e050400d40278ade15942b48561004d045608582cf0b0604542418556804f0dac01341158216002c28e82cf0b0611f4086cf8502ae03848eb410382062e1a085c32f001600445c38081012e30dc085801f021a043c072852d0d0e4c0462d410f8e221272086c5890d0d042e0058011170e08e461b808102fa08f434393010b120f14072836b094a4a4c62d40e5881203942aa410585e20bcc6e54103851608fc11d8e7c820340142aa40fd83f6032200fc76f003d038e0fe80c881bf162c23740dda3521182062c05100aa0a3c2ad829681630a9403c40af82ee05ec040409b901a15c2043c48309a901764f780791172031400e858513b60d6400b8087232600ec02e89ff02be026a043ca190dbe1d7c03c8a19003a005c29e86c50b3a1bec058814480f308c4062859d00f2266c043814480f3421c05740098b12002407e8078815f22e406e8141015e048c2c4821d02ad037650c899b008a167404380de815f005c50c80dd015e10b206eca19143601143119192818b011450c40878462286c45c90cb141e286436d80dd0a72031430e812310661bfc043860481bb05642ce80df2196037450740c58b06031450d40dd8b0618742978a1b0db6138c118860d0dee20cc062c611018a284a059c0b318fd02be50d8c7f028e1614311815680bb017406e8f5480bb1c447aa814f236501160d58a17008a27fc02e814900ba01140808a110b1606ac50b8535015e048c980901909ea1afc08140af89c601144ff87770356032a02ec6c5008a27fc50b86050702225487789ef01c6286a022c0af0d9e16242a68589015e051c3bb8157002e285c45c84ef18fe2bfc8178a1b1a7a0114038805c815f02bc0919301020902be3bb81ab0d8a32246438a170af214d408580e9021a02bc2cf410d906e20e41a58f6b1066286c273901507c627bc36f8f51176a1e5437d86f7002e26cc5078327026d02be50b856304aa15d42938f63015a112c2518e631d1e08bc057410b828e285c62292ad0ac6149c50d84590b164492082c6c50eee06ac3028ee30bb631fa081c255141e0f8c3d3924e820319543af89ff020211cc50b85810a6a2aba080c6550ebe27fc00b853d0202285c2c08aae82031954232875f13fe16740a28103024648a4080877282071c2458d91f6820327fc00b919321da03d41618359013627ba07fc0a706e501e603c815681f70a4c03f40f982de288a033c067144d03ce2008419047e08cc66140679382019c00b40df8462051206bc47f092502860b780be81333c045a18ef2803f4de400580d7003e02849bc800b0652037c04c8033007e00ec2df8c5301de039e8cd910107bd037e9bc922901de18a400f82b90015026600f80a1001611a4040401f81324de400f80631eb6160c050879700160c0c314922921a616ac0b28d5f01de4b34086924505e9026600f80630142002c040813f08b9018e01e8098803f2d9c26385bb1eb6160c56080a126f21e5c005859907a20c0c314922921a6357c00f80ef0a16144428982831aba021403180df05ea0594922810c81bf48a4077800b007a12f41a940d78c0e00f4063c0ef02e9028e1ef818e81430f84167405780ae035a04ac017012a05a42e5840b134d025600b8095115a05a41d48996812b005c83a80230e120df404a80a30dda269c3b18349076e1b1410581230a7e031c050920906ba037c4cf86551e1617b48d840df91320eec5ce8f0503fa0f0473e40c78a7e1bb483a88990b0a189c06380df07761b5c5ce8ec081bf267c85690ea818f136c83a89a70d8a1bb400b853d112e226412b801306ba06cc0cd80c7133e42b42bf86370caa382440a887310f2141436e86d9218a20cc0c984ff0f5a186c5ce882d07ea11541bd89a1096a19ac24740c7934e1b1444c83bb173a13fc058c863206a194c05640a38dda269c3b188990b0a1b141058eed0246189c29f80a307761b5c5ce8ee88147267c8569176812b269c3b1837d076e26a41c887731ddd008e0b48017812a26044c68763002e263c01188910cfa43b44be81071e960ccc36f81230a4a15f43618b53020203a44bf919325ad)) (q (ReplayFast.packedGroup 6 0x72413280390f461f0415480671cf100e663381831e0210d47794025819e3b0a003c0051cf2001c00cc6991df5001e0028669000e00640f680268033001c0d98033000a020404b8e791a5e372c3348e09009a02343d687a30026060c7798435004d001e01980051cf234bc6e580071c1201340da808d0f5a1e8c00c81831de610dc5a580848033001404080970cd2004e0b382970031001e00286690122009a002cd2f1b9631c4639800519be00cc00382431c8a3fec3dd87a50ef6004c77d8039004a38240489313019e3c0421b8ec30bae3bcc0e780311e7d00e60d981e50145009693781bb1e6e3c02009c00519be001c12186931e0207fc334800d006631c463982b70026182494093130866110c217900d253d004e3348298800f19a40028cdf001a032400381ff13c9003600880c11e1a07fc0624007800a337c6978dcb02e2116c06480fd1e0206cc0f28ec30bae17e4704926f0f5a1ee40038225001a14dc72280390c7616f4779835f07ae20b435782c91ad5001e0d98d2f1c1249bc3d687f51d8600cc6e58465014e11fc779803107d61e0420884e3253e0b9c6b5800f1ad203847f483e9004a3e64039400580ca02ec66f8dcb1a5e0124063806b01a203240d9800700260ad412b827b1dd60014704401380520124245848d1df6035c26884cf1de610442328012800f06cc6e580291a5e012472280d508ca001c245848d1df611fc2688ef30822004e2f08eaa800f09c404581b30026372c014804902e202ac05c8e090f1e1e340f180070f723b0c06c80dc81ab34bc7228271011606cc024800d01aa02ac05c8e090f1a078c3dc8ec301bb16f46b5929f06be3e4a06ac48b01ed034612180ad1c8a2d1c245848d099e3bea035c74b00921674239801700d6032412180ad1c8a022c1388ffb0f7a1e4c05b815902d20512035c473002e01ac0d9802902423b0c0fe81e31e0238242eb82b50e6649ba035c1b30052012433482570556048476181fd03c63c044f28e09107e1ecc3c3806b08221084779805308fe3914266808b091602aa063cd2f0cd20f1c239801701a2031c06440d1878e012412180ad1c8a2d1c245848d0c863bea063cf0d02423b0c0fe80c588ce3c02060c01104220f1a05ec0c90177004401a83c6816b0124139815d124e20fa055c04d04ee2f2a051d26f1c110016937815d0f661e4c002409b88a6091a044c097021e096a043c5e5097101fe0df804b04c61eaa037c1d703923c042298dca80cf0f047754063841a0a7470e846b1cf1018600a877680bf05bc843801680b3193c12d40578066024c06a405588ee118a029c47f007e11a201ac00b07120054914803500163d0c029805500be0184077805700b1018600580351e860054130405f802a093a02cc00b0652039c10880f280af002c125801f1eb62b04042818f01461d34033405580a6002c01a8f4300820054914800f024a1b3c02b855504061c9c13d806100aa160c7ad8ac121a618c48a886150d7a0c9202bc0610c9a0054914800b00a600d47a180410b2a03bc159821f04f601542c18ac121a603942d9915080ab002c194822501ce195c66f4041802a0f4201ac0410016146c01a818480830104029c2cf002a160c00580870b55010600a80532452161436780410bed014e91485850b521fa42d54041802a48a42d48631006b03bc030401b802a1dd200ccc37047201ba00ac00b0022006c057805900ae014c04b8033044a162c0208015186e08e42dc806f0182006403f8055018a2ac404290cb24ca00d4099818107121104162825e80330f342c5800b0256006455880c4800b02ec00280bc80a7015c00d801100be07d40198059012e002c61b801501de136c05782250b1604ec02991a901ba031419b40538016016402b805f044a00cc077834f06aa1dc4865866700a614fc23f8d3d2411015e0318059003600440208097001608e461b8015015e015c01d846900de05540a985b901ba15c424e87130e4e0dcc0ce8fdb01124a4c3b8408988fe199c3b8405780c6010400a808900ae481c07740898082005402c82d70202002a031c059003600440208097002a02bc0318089018200ec16b801100c6016402080150036025c04480af018200ec87d801100c6016402080150036025c04480af001619942aa81070da10226005821907e61992031c0ab0136016400d80110082025c00580150a62018c24e87130b7e461c36785e501d6002c04486c1007611a41e492f707bd02ae04d805f06b6002c020801b0022040c02c8097002a14c4031810f093a0fcc2b7855f015e1764055811311420cb405a83f70d0d02d62fb8be90c61026e02c801b0022010400580150a62018c05a83990205018e031801b008200440058239186e005412d900505ad018e02c80410016025c00a8fa9044d010602f806300b2004400d80af0016026c077834f03ba1b840688f550082144c09c81a7031a427a031c05f00c6026e00584bd00b2026c0c3406380be0c9c0bf800b0e9603bc1aa834f03ba181c37080630a0e16dc09a920901d23d042948fa9235247c438192010d8a0e2417d886713f1016600883cd0022006c040803d001601640a381dd02e90166008801b01020164005803d02ae162406340598016054c25e80ef069e077407a8368804f39e478086951e11006e167801b001e) (ReplayFast.packedGroup 6 0xe944ff81470c4e1252006c0050006007400b801f0b3a0004784867f000e22e450c8a130ebe3c3439f800b0d7e1c8c43c887b106621547a88c3113de283c83a814507761b3a005c6c51e15001e0028003003e001a001c0051dd6000c01a807880070edc0014005878e005400280079dd6000e1e083bf1cf23b0c00182b5056e06cc0fe81fb03c607bc7808cdf1c12372c2fd804b0052430c2eb87a10f36211c1c9819480070f0473c80011e12095c142828304fe34bc7048e4502ba01340458003016e1e3c3c6877b0f72210c10785af07160662002c3c700023c2403c873d0e020172001c0011e12128c69782b504fe391404582831c12013412b80c9036625b405b85fb0f1e3c043bd80e3054e3b0a000c0031df6000402c4003800e000473c800b00a612c40008003000e003400286b319be3b0c1588121142e005c0988ce901d2048c7b68a18801b000c66f8007001a3b0c0908473002d0036003800b001a26cc239801702d2172c4c8400d80020016002866903ee009a003c0010081000e00280010cd2000c0fc80268007000c02880010cd22f840134003800200340028e79000e38240f08002800f34bc73c8e450c76002c00285fd000e3f12006c005048e00140008e79000f117c001c6951e01000600280010482000c66f81f101820322001c0bb000a00047cd8e090096090400580c903de07cc7618f010242001c12b827d07a634bc77587b3016a1e1c0018068800f0ad412040019c8a00140088005000e337c00581ef03e6076c761807d1c120484025826b032a1ecc3c3801700d20004674802b08223e7c7794007800a07c4003400b801606cc0088004801706cc0028e790016337c0eb806f1e02091c284400b800a00f473c800b1a5e06cc0bb8669001a077c0428e0903823c0404d844101f63bec25682ec801b00140d987af001a3b0c09781b3000a00f44058e79001619a46388c731c8a004c78081c11c120a544914013801a3b0c0958d69025e06cc002803d10164cec785800b1a5e31c463985e908a608047fd87370c5e1eec7798411005d00360028e79001606cc33481d503a606f47808cdf1c12026c30482951879002e002800b19be06cc0068e79002302f4126400d8366075c6878f00801700140d980071cf2024c0bb8057001a002c780400d836600dc991810900a2020c2a48c7118e607540e08ec31c120a44088842f080e499a005cd0f0009001e06080c9049900166e58005000e002c0068cdf00a206cc6388c7317c23c040dd81cf004a3822006c1d1039206e4024400b800a0044005800d1c12004c05485028027044403d400d801a00440058005015e39e477583c109be337c02b81110489002e008800d010239e4057800504ae0a1c10b8e091dd60f0426f8cdf00ae044473c83c100160aa44cd89ff0f860e843bd8b5c802300140068093010239e405780071b9631c463980131de600c400882871c12006466f807f023a0f9434b8d6902ce3c3423b8015011202c200cc05100ae08940198111031649a4262913e8023372c002800700263bcc0188093010239e46388c7309360fcc1ea8fcb029a40bc24084230aa6089470483e500fe337a006c011001a337c00380051b9619a400c800b0072090c3d087a91c8a1f9c0d88e0902f2016c7fc825900f63c042eb85f9056e078c2338f0d005a18943bb8ec30016337c26484e502420cfc54a402d812610442108ef308fe00fc1fd85c109a5006605d82b48023372c0068cdf000e00140b88257050209f47048e450bfa49d431d80930f5a1e8c01c80131de60f5c2f0882d0d5e003c05d8011253e032476182091ad60b9c2f28d6900763d047dc8f850226068c19c40119b96095c0068cdf000a0a0470492750f5a1e8c003827d0072004c05d87b50fce1ecc3c38e450c7617f40088f0d0d22038c78040119de60f5c3fa804b005205c43a5801101c63c042eb809908420fb42bd882d00da189436c8074802711fc01f8552801b00140098669001a001c0028dcb089a07ec07e8d69005a0adc140827d1c1239140d88f370f42430c7804007800a19a40038cdf003201940fd804f13c9019677d80598d3239e2029c0671365013e2268d6918e231cc0198201201a041478540499cf23c047fc8e08803300140038cdf00273b0c6e58d6b05ce003c6b480e100ad001e0028dcb00ca006473c801313ee3fe40038e091d860cec0f385d30bc2177c7798f0b1ad60b9c35b8d691f723d0427891be800f004c00c8e79000a372c7fc8e09000e090c72240078372002c01480070236324a009cefb003239e44fb801318e6001413e8c7109da19a404e84970956053410384170b6a3fe4704804b1b9606e401483d510de034c779917f083634fc761812100da1e0c4238fed1dd5004e6e580051ff238240dc80291c8a001c0908ec303fa02f2003c26b24ea1ecc3c3804b00d100160028e79003234bc0028e79000e337c6e581c900520124040809718e231cc009811b00fe01a470487850f4600e40398ec30d2a0ba47808f0b1ad60b9c30485e51ad2021c0278058802734bc0028e79000e337c6e581c90052012404080970cd2005c035805302423b0c0398e09011a09743d684110fea024401d801281233bcc6b480ed02461e04629846509a501ce0028e790d2a3c040f5869701b60054786406b9cf2))) (q (q (ReplayFast.packedGroup 5 0x109400c80350ca61bac08c82bb05f100fe914874b0cce00e400b859d005a3d4401d804305be009c26580050c3a00c427f403b8cce136c2c28595003e265c017830d02a2051c38880551765004e01681230d86004c8c980e900ee3dac818886310f200ec1d4809f00421df4459403b8072005c2c2802d006e1d7c001834909fe16a430e80048027048c01c8017005a007c1a48013135229b42e683870caa0102009c039002e00b43af81230afa161401d91a900260b04086403b802e007c1a4875f133202544ca838d007500be011802f001e0e1401f865507520106056899e807f14fc26d85850b2a0004535803f133205040568fb4807f003c01687630072005c1a483a9012a2654150838d0d8a2a2a017c53f004600e42c285950cae0e1c000853b0282266404a8995005e018a01ec0e901da1b04091403b93320a841be8e6b0ef9004e0098996804700e4011402d8076235c01683a9134d00b601d8039002e05a4016403b947e00b402f854a800f001c17b4039800e11ca01bc00700f100d6003805c8067001c0224031800e1812017c007056900b60038a188057001c4f74029800e27fa013c0071421007e003899a803b001c5094019800e2772008c00706b1003600380b2800b00ac00880f9002200141d4800c802300a400c40058022001404f89388023009c002802d1446007400f802b06fa004200fc02b0666007a008c019005a288c8c9800506be009c008802f1fea302a017c007003a0d62016c02b003205bc014d0871305006600c899c804f00444f84019805605b40028a23003a00bc0154005800a289a008c005144e00ac00c82df0056004400cc01921da2c6200cc019003a00b200cc02700550016003872d0ee628940149229003200140a3858502ae03a401581cb024500663a9802a800b0014003802908e600ac00c802f85be00b60168aa0801b00b44ce4005800e00a43968585192e00ac500837d001a02b42418004801b001c015837d117e1cb42c28c97099a287486c865510e6000482484d5235a00344ef4029805200aa016c1690057001c50740298142288a013c16d1445007e1988aa080332c64008c99d00220064843801f17e6009c1cb9075176d009e0618a9e803f006484380a502de2a8a00cd08700220064876801e804b001c3bb8046803f2edc0b78a78803300542058bcd02de2a1a00ac0070eee2bfa009c6df00e900462e5899c801b01c406680a90359002e63f8007806a005404740058cae0002001c0150ee50006003800d000a000c00e8017003e3bac2ce80011e1231c450c89dd0ebe002c78686bf0e7a1c8c43c88331ea227bc83a899b028a) (ReplayFast.packedGroup 4 0xdc01c80170a7a000401491a900620aec16086c50712004401e81230afa3002000c657000e00e400b80350036007c01080370706000428e840f000a0e9400c83c30bda17ac9498356800b195c000840f004200dc01a86ed005a007401280050776048c1fe86c31dd900962088a6f0c3a3ba200ec0270036007c0168685005a1674019401b80360bf401a802500be006c00e83970c7a192400b80c30059000e0019228803b23741d48a408037050400e802b21da00dc01d859d02de1da40508017141a410c091801b019500ee876803f006d00ae01588ad008200ec00b4041805600e44fc80a113fa0094015401da05e00ac00e816f0142005c80e89fc803b40bc456801c807f00240164025801e00b2004c00905be41d44d240098072005c0b48009000648a40094009a1da2264004400f801e00241c28024802b00fc00b816f013e002416f8015134900261d4800905be004a01fc147208600e421386870d9e0e140308f12807705bc00ec3a913f100460ac8009805a1b14333853f09b600e42c28595007e21844318869218a1f1c81a8801003a003c00f803b001200bc17e81470e2216c400884a7048639a200ec667096248a43a584e3005a00e400b853d0b3a010c16f80270042132c2638289000a007407480ff0c3a1dac20286d50062)) (q (ReplayFast.packedGroup 2 0x644d289f9066a290200cc017001e000400d8011817e05b44d4400f805a003c000801b05be004400a89988023001c00d800105be182c4cb400f805a006c01c89a505be0002004c039084d001e000802d0012003c00082df003602844d440058002008c017801280030074056802d006600d4016801b003e) (q (ReplayFast.packedGroup 1 0x160038001003605bc00289a4800f000400d8017001e00440048017001e00e40038001003627e4520885b001a048a004c017001e002401c80070036) (ReplayFast.packedGroup 0 0x1000e05a400280070236006c005800102d200b400980150005)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30013 : (runProg 6 (evenMask 217) (s30013,get4 s30013 0) p30013).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1.H3 := by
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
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
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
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
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z730 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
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
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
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
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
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
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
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
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1153 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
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
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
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
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1524 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1526 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1528 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1537 := (m.upC 29 0 [25, 21, 61] (by decide))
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
  have Z1593 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1594 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1626 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1628 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1631 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1633 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1637 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1639 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1642 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1669 := (m.upC 31 1 [27, 23, 63] (by decide))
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
  have Z1745 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1746 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1847 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1851 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1852 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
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
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1984 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1989 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2028 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2029 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2034 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2038 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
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
  have Z2077 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2086 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2098 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2113 := (m.upC 40 0 [42, 44, 32] (by decide))
  have Z2114 := (m.upC 40 0 [42, 44, 56] (by decide))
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
  have Z2197 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2205 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2211 := (m.upC 42 0 [43, 46] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2217 := (m.upC 42 0 [40, 58] (by decide))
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
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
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
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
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
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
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
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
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
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2849 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2851 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3171 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3238 := (m.upC 62 1 [63, 60, 58] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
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
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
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
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3895 := (m.poolC true [7] [16, 32] 1 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3981 := (m.poolC true [7, 14] [16] 0 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4001 := (m.poolC true [7, 26] [16] 0 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 28] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4011 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4015 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4019 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4023 := (m.poolC true [7, 38] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4109 := (m.poolC true [11, 59] [16] 0 0 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4111 := (m.poolC true [11, 59] [32] 0 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4218 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4277 := (m.poolC true [19, 35] [16] 0 0 (by decide))
  have Z4280 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4285 := (m.poolC true [19, 38] [16] 0 0 (by decide))
  have Z4292 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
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
  have Z4790 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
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
  have Z4817 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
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
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 17] [40] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 51] [40] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6013 := (m.poolC false [3, 53] [40] 0 0 (by decide))
  have Z6015 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6110 := (m.poolC false [6, 17] [40] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [40] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 53] [40] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 57] [40] 1 0 (by decide))
  have Z6227 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [17, 51] [40] 1 0 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [17, 57] [40] 1 0 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 30] [40] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6526 := (m.poolC false [24, 57] [40] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 51] [40] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 54] [40] 1 0 (by decide))
  have Z6561 := (m.poolC false [27, 57] [40] 0 0 (by decide))
  have Z6562 := (m.poolC false [27, 57] [40] 1 0 (by decide))
  have Z6563 := (m.poolC false [27, 57] [46] 0 0 (by decide))
  have Z6572 := (m.poolC false [29, 30] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6597 := (m.poolC false [29, 63] [40] 0 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6599 := (m.poolC false [29, 63] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6622 := (m.poolC false [30, 57] [40] 1 0 (by decide))
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6682 := (m.poolC false [51, 57] [40] 1 0 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6710 := (m.poolC false [57, 63] [40] 1 0 (by decide))
  have Z6712 := (m.poolC false [57, 63] [46] 0 1 (by decide))
  have Z6733 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 30] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 30, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 30, 57] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 20, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 20, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 24] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 27, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 29, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 30, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 30, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [17, 30, 57] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [18, 24, 30] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [18, 30, 57] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [20, 30, 39] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 30, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 54, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 27, 30] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 27, 54] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 29, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 30, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 30, 57] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 53, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 30, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 30, 57] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [29, 30, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [29, 54, 57] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [30, 33, 53] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [30, 39, 53] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [30, 51, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [30, 51, 57] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [30, 53, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [30, 57, 63] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [53, 54, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  intro h8 h16 h26 h56 h62 h70 h72 h78 h90 h94 h95 h124 h126
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := (R u70 Z247 70)
  have u14 := (R u78 Z671 78)
  have u80 := (R u16 Z777 16)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u120 := (R u56 Z2840 56)
  have good : Claims4 f s30013 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3656,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1035,(R (R Z4850 u8 8) u72 72),Z1035,Z1035⟩,⟨Z1782,Z5856,Z1782,Z1782⟩,⟨(R u49 Z2591 49),(R (R Z7531 u94 94) u95 95),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R Z189 u72 72),Z3880,(R Z189 u72 72),(R Z189 u72 72)⟩,⟨Z1180,Z4997,Z1180,Z1180⟩,⟨(R u70 Z1984 70),Z6674,(R u70 Z1984 70),(R u70 Z1984 70)⟩,⟨(R Z2834 u120 120),(R Z7660 u95 95),(R Z2834 u120 120),(R Z2834 u120 120)⟩⟩,⟨⟨Z512,(R Z4242 u124 124),Z512,Z512⟩,⟨Z1368,Z5260,Z1368,Z1368⟩,⟨(R u43 Z2214 43),Z7070,(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨Z3078,(R Z7787 u94 94),Z3078,Z3078⟩⟩,⟨⟨(R u26 Z894 26),(R (R Z4741 u8 8) u72 72),(R u26 Z894 26),(R u26 Z894 26)⟩,⟨(R u62 (R u26 Z1526 26) 62),Z5532,(R u62 (R u26 Z1526 26) 62),(R u62 (R u26 Z1526 26) 62)⟩,⟨(R u109 Z2356 109),(R Z7402 u94 94),(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3339⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3716,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1089,(R (R Z4870 u8 8) u72 72),Z1089,Z1089⟩,⟨Z1853,Z6298,Z1853,Z1853⟩,⟨(R u56 Z2647 56),Z7573,(R u56 Z2647 56),(R u56 Z2647 56)⟩⟩,⟨⟨(R u65 Z237 65),(R (R Z3988 u8 8) u72 72),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u56 Z1210 56),(R Z5026 u124 124),(R u56 Z1210 56),(R u56 Z1210 56)⟩,⟨Z2032,Z6780,Z2032,Z2032⟩,⟨(R u56 Z2856 56),(R Z7700 u94 94),(R u56 Z2856 56),(R u56 Z2856 56)⟩⟩,⟨⟨(R u16 Z582 16),Z4470,(R u16 Z582 16),(R u16 Z582 16)⟩,⟨(R Z1409 u95 95),Z5291,(R Z1409 u95 95),(R Z1409 u95 95)⟩,⟨(R u107 Z2238 107),(R Z7109 u94 94),(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R u62 Z3179 62),(R Z7813 u95 95),(R u62 Z3179 62),(R u62 Z3179 62)⟩⟩,⟨⟨Z979,(R (R Z4777 u8 8) u72 72),Z979,Z979⟩,⟨Z1584,Z5580,Z1584,Z1584⟩,⟨Z2475,Z7429,Z2475,Z2475⟩,Z3488⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3765,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1122,(R (R Z4897 u8 8) u72 72),Z1122,Z1122⟩,⟨Z1882,Z6406,Z1882,Z1882⟩,⟨(R u113 Z2712 113),(R Z7599 u94 94),(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨Z340,(R (R Z4015 u8 8) u72 72),Z340,Z340⟩,⟨Z1293,Z5198,Z1293,Z1293⟩,⟨(R u56 Z2063 56),Z6813,(R u56 Z2063 56),(R u56 Z2063 56)⟩,⟨(R u26 Z2956 26),(R Z7736 u94 94),(R u26 Z2956 26),(R u26 Z2956 26)⟩⟩,⟨⟨(R u109 (R u78 Z648 78) 109),Z4534,(R u109 (R u78 Z648 78) 109),(R u109 (R u78 Z648 78) 109)⟩,⟨(R u26 Z1427 26),(R Z5360 u124 124),(R u26 Z1427 26),(R u26 Z1427 26)⟩,⟨(R u107 Z2270 107),Z7191,(R u107 Z2270 107),(R u107 Z2270 107)⟩,Z3258⟩,⟨⟨Z996,(R (R Z4798 u8 8) u72 72),Z996,Z996⟩,⟨(R u16 Z1633 16),Z5697,(R u16 Z1633 16),(R u16 Z1633 16)⟩,⟨(R u113 Z2513 113),Z7450,(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3546⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3858,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1154,Z4952,Z1154,Z1154⟩,⟨(R u109 Z1931 109),Z6554,(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R Z2783 u120 120),Z7629,(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z4048 u8 8) u72 72),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u26 Z1318 26),Z5225,(R u26 Z1318 26),(R u26 Z1318 26)⟩,⟨(R u109 (R u107 Z2141 107) 109),(R Z6853 u94 94),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨(R u43 Z3015 43),Z7765,(R u43 Z3015 43),(R u43 Z3015 43)⟩⟩,⟨⟨(R (R Z773 u80 80) u95 95),Z4626,(R (R Z773 u80 80) u95 95),(R (R Z773 u80 80) u95 95)⟩,⟨Z1467,Z5407,Z1467,Z1467⟩,⟨(R u109 Z2317 109),(R Z7248 u94 94),(R u109 Z2317 109),(R u109 Z2317 109)⟩,(R u62 Z3276 62)⟩,⟨⟨Z1019,(R (R Z4818 u8 8) u72 72),Z1019,Z1019⟩,⟨(R u113 (R u65 Z1723 65) 113),(R Z5758 u124 124),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u49 Z2532 49),Z7483,(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3596⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3674,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1039,(R (R Z4854 u8 8) u72 72),Z1039,Z1039⟩,⟨(R u107 Z1818 107),Z5984,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u113 Z2605 113),(R Z7535 u94 94),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z194,Z3884,Z194,Z194⟩,⟨Z1187,Z5004,Z1187,Z1187⟩,⟨Z1990,Z6712,Z1990,Z1990⟩,⟨(R Z2838 u120 120),Z7680,(R Z2838 u120 120),(R Z2838 u120 120)⟩⟩,⟨⟨(R u107 Z542 107),Z4284,(R u107 Z542 107),(R u107 Z542 107)⟩,⟨Z1381,Z5267,Z1381,Z1381⟩,⟨(R u43 Z2225 43),Z7078,(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨(R u62 (R u45 Z3115 45) 62),(R Z7791 u94 94),(R u62 (R u45 Z3115 45) 62),(R u62 (R u45 Z3115 45) 62)⟩⟩,⟨⟨Z932,(R (R Z4745 u8 8) u72 72),Z932,Z932⟩,⟨(R u62 (R u26 Z1537 26) 62),Z5537,(R u62 (R u26 Z1537 26) 62),(R u62 (R u26 Z1537 26) 62)⟩,⟨(R u109 (R u78 Z2362 78) 109),Z7411,(R u109 (R u78 Z2362 78) 109),(R u109 (R u78 Z2362 78) 109)⟩,Z3359⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3722,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1094,(R (R Z4876 u8 8) u72 72),Z1094,Z1094⟩,⟨Z1864,(R Z6314 u94 94),Z1864,Z1864⟩,⟨(R (R Z2675 u120 120) u124 124),Z7577,(R (R Z2675 u120 120) u124 124),(R (R Z2675 u120 120) u124 124)⟩⟩,⟨⟨(R u78 (R u70 Z290 70) 78),(R (R Z3996 u8 8) u72 72),(R u78 (R u70 Z290 70) 78),(R u78 (R u70 Z290 70) 78)⟩,⟨(R Z1222 u8 8),Z5031,(R Z1222 u8 8),(R Z1222 u8 8)⟩,⟨Z2044,(R Z6785 u95 95),Z2044,Z2044⟩,⟨(R u56 Z2864 56),(R Z7704 u94 94),(R u56 Z2864 56),(R u56 Z2864 56)⟩⟩,⟨⟨Z599,Z4480,Z599,Z599⟩,⟨(R u26 Z1414 26),(R Z5304 u124 124),(R u26 Z1414 26),(R u26 Z1414 26)⟩,⟨Z2242,Z7126,Z2242,Z2242⟩,⟨(R u62 Z3183 62),Z7829,(R u62 Z3183 62),(R u62 Z3183 62)⟩⟩,⟨⟨Z983,(R (R Z4783 u8 8) u72 72),Z983,Z983⟩,⟨Z1588,Z5656,Z1588,Z1588⟩,⟨(R Z2484 u80 80),Z7433,(R Z2484 u80 80),(R Z2484 u80 80)⟩,Z3496⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3799,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1128,Z4926,Z1128,Z1128⟩,⟨Z1886,Z6442,Z1886,Z1886⟩,⟨(R u113 Z2719 113),(R Z7603 u94 94),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z344,(R (R Z4023 u8 8) u72 72),Z344,Z344⟩,⟨(R Z1305 u90 90),Z5202,(R Z1305 u90 90),(R Z1305 u90 90)⟩,⟨Z2080,(R Z6820 u94 94),Z2080,Z2080⟩,⟨(R u62 (R u26 Z2965 26) 62),(R Z7740 u94 94),(R u62 (R u26 Z2965 26) 62),(R u62 (R u26 Z2965 26) 62)⟩⟩,⟨⟨(R u109 Z657 109),Z4550,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1432,Z5372,Z1432,Z1432⟩,⟨(R u107 Z2277 107),Z7201,(R u107 Z2277 107),(R u107 Z2277 107)⟩,(R Z3263 u95 95)⟩,⟨⟨Z1001,(R (R Z4803 u8 8) u72 72),Z1001,Z1001⟩,⟨Z1647,(R Z5714 u124 124),Z1647,Z1647⟩,⟨(R u113 Z2517 113),(R Z7456 u94 94),(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3566⟩⟩,⟨⟨⟨(R Z162 u8 8),Z3862,(R Z162 u8 8),(R Z162 u8 8)⟩,⟨Z1160,Z4959,Z1160,Z1160⟩,⟨Z1955,Z6563,Z1955,Z1955⟩,⟨Z2787,(R Z7643 u94 94),Z2787,Z2787⟩⟩,⟨⟨Z459,Z4104,Z459,Z459⟩,⟨(R u26 Z1322 26),(R Z5232 u124 124),(R u26 Z1322 26),(R u26 Z1322 26)⟩,⟨Z2177,(R Z6860 u95 95),Z2177,Z2177⟩,⟨(R u107 Z3041 107),(R (R Z7771 u94 94) u95 95),(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨(R u16 Z783 16),Z4676,(R u16 Z783 16),(R u16 Z783 16)⟩,⟨Z1489,Z5459,Z1489,Z1489⟩,⟨(R u109 Z2324 109),(R Z7261 u94 94),(R u109 Z2324 109),(R u109 Z2324 109)⟩,(R u62 Z3280 62)⟩,⟨⟨Z1023,(R (R (R Z4823 u8 8) u72 72) u124 124),Z1023,Z1023⟩,⟨Z1746,(R Z5771 u124 124),Z1746,Z1746⟩,⟨(R u113 Z2552 113),Z7489,(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3614⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3683,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1064,(R (R Z4860 u8 8) u72 72),Z1064,Z1064⟩,⟨Z1837,Z6015,Z1837,Z1837⟩,⟨(R u113 Z2616 113),(R Z7545 u95 95),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u1 Z213 1),(R (R Z3974 u8 8) u72 72),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R Z1196 u95 95),(R Z5009 u124 124),(R Z1196 u95 95),(R Z1196 u95 95)⟩,⟨Z2018,(R Z6739 u94 94),Z2018,Z2018⟩,⟨(R u56 Z2845 56),(R Z7688 u94 94),(R u56 Z2845 56),(R u56 Z2845 56)⟩⟩,⟨⟨(R u107 Z551 107),Z4312,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1389,(R Z5274 u124 124),Z1389,Z1389⟩,⟨(R u107 Z2229 107),Z7097,(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨(R u109 Z3147 109),(R Z7795 u94 94),(R u109 Z3147 109),(R u109 Z3147 109)⟩⟩,⟨⟨Z957,(R (R Z4768 u8 8) u72 72),Z957,Z957⟩,⟨Z1576,(R Z5548 u124 124),Z1576,Z1576⟩,⟨(R u45 (R u43 Z2394 43) 45),Z7417,(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,Z3386⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3739,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1099,(R (R Z4882 u8 8) u72 72),Z1099,Z1099⟩,⟨Z1870,Z6330,Z1870,Z1870⟩,⟨(R (R Z2679 u120 120) u124 124),(R Z7589 u95 95),(R (R Z2679 u120 120) u124 124),(R (R Z2679 u120 120) u124 124)⟩⟩,⟨⟨Z300,(R (R Z4004 u8 8) u72 72),Z300,Z300⟩,⟨Z1238,(R Z5044 u124 124),Z1238,Z1238⟩,⟨Z2049,Z6793,Z2049,Z2049⟩,⟨Z2916,Z7718,Z2916,Z2916⟩⟩,⟨⟨(R Z612 u80 80),(R Z4502 u124 124),(R Z612 u80 80),(R Z612 u80 80)⟩,⟨Z1419,Z5333,Z1419,Z1419⟩,⟨(R u43 Z2246 43),(R Z7142 u94 94),(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨Z3229,Z7836,Z3229,Z3229⟩⟩,⟨⟨Z988,(R (R Z4788 u8 8) u72 72),Z988,Z988⟩,⟨Z1592,Z5664,Z1592,Z1592⟩,⟨(R u49 Z2505 49),Z7441,(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3503⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3827,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u70 Z1137 70),(R Z4934 u124 124),(R u70 Z1137 70),(R u70 Z1137 70)⟩,⟨Z1890,(R Z6464 u95 95),Z1890,Z1890⟩,⟨Z2734,(R Z7607 u95 95),Z2734,Z2734⟩⟩,⟨⟨(R Z348 u72 72),(R (R Z4030 u8 8) u72 72),(R Z348 u72 72),(R Z348 u72 72)⟩,⟨(R u26 Z1310 26),Z5208,(R u26 Z1310 26),(R u26 Z1310 26)⟩,⟨(R (R Z2100 u72 72) u120 120),(R Z6830 u94 94),(R (R Z2100 u72 72) u120 120),(R (R Z2100 u72 72) u120 120)⟩,⟨(R (R Z2996 u90 90) u124 124),(R Z7746 u95 95),(R (R Z2996 u90 90) u124 124),(R (R Z2996 u90 90) u124 124)⟩⟩,⟨⟨(R u109 Z664 109),Z4572,(R u109 Z664 109),(R u109 Z664 109)⟩,⟨Z1445,Z5384,Z1445,Z1445⟩,⟨(R u45 Z2300 45),(R Z7229 u94 94),(R u45 Z2300 45),(R u45 Z2300 45)⟩,(R u62 Z3267 62)⟩,⟨⟨Z1005,(R (R Z4807 u8 8) u72 72),Z1005,Z1005⟩,⟨(R (R (R Z1675 u80 80) u94 94) u95 95),Z5731,(R (R (R Z1675 u80 80) u94 94) u95 95),(R (R (R Z1675 u80 80) u94 94) u95 95)⟩,⟨(R u113 Z2521 113),(R Z7460 u94 94),(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3574⟩⟩,⟨⟨⟨(R Z167 u8 8),Z3868,(R Z167 u8 8),(R Z167 u8 8)⟩,⟨Z1164,Z4971,Z1164,Z1164⟩,⟨(R Z1969 u6 6),(R Z6586 u94 94),(R Z1969 u6 6),(R Z1969 u6 6)⟩,⟨(R u56 Z2796 56),(R (R Z7652 u94 94) u95 95),(R u56 Z2796 56),(R u56 Z2796 56)⟩⟩,⟨⟨(R Z481 u14 14),(R Z4112 u124 124),(R Z481 u14 14),(R Z481 u14 14)⟩,⟨(R u26 Z1326 26),Z5250,(R u26 Z1326 26),(R u26 Z1326 26)⟩,⟨Z2201,Z6874,Z2201,Z2201⟩,⟨(R Z3047 u124 124),(R Z7777 u94 94),(R Z3047 u124 124),(R Z3047 u124 124)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z4700 u124 124),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R (R Z1514 u94 94) u95 95),(R Z5496 u124 124),(R (R Z1514 u94 94) u95 95),(R (R Z1514 u94 94) u95 95)⟩,⟨(R u109 Z2328 109),(R Z7270 u95 95),(R u109 Z2328 109),(R u109 Z2328 109)⟩,(R (R (R Z3311 u120 120) u124 124) u126 126)⟩,⟨⟨Z1027,(R (R Z4840 u8 8) u72 72),Z1027,Z1027⟩,⟨Z1768,Z5806,Z1768,Z1768⟩,⟨(R u113 Z2556 113),(R Z7503 u94 94),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3620⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3710,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1076,(R (R (R Z4865 u8 8) u72 72) u124 124),Z1076,Z1076⟩,⟨Z1849,Z6154,Z1849,Z1849⟩,⟨(R u56 Z2633 56),Z7557,(R u56 Z2633 56),(R u56 Z2633 56)⟩⟩,⟨⟨(R u70 (R u65 Z227 65) 70),(R (R Z3982 u8 8) u72 72),(R u70 (R u65 Z227 65) 70),(R u70 (R u65 Z227 65) 70)⟩,⟨(R Z1200 u95 95),(R Z5018 u124 124),(R Z1200 u95 95),(R Z1200 u95 95)⟩,⟨Z2025,Z6751,Z2025,Z2025⟩,⟨(R u56 Z2850 56),Z7694,(R u56 Z2850 56),(R u56 Z2850 56)⟩⟩,⟨⟨(R u107 Z558 107),Z4344,(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1400,(R Z5282 u124 124),Z1400,Z1400⟩,⟨(R u107 Z2234 107),Z7103,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R u62 Z3169 62),(R Z7804 u95 95),(R u62 Z3169 62),(R u62 Z3169 62)⟩⟩,⟨⟨Z962,(R (R Z4773 u8 8) u72 72),Z962,Z962⟩,⟨Z1580,Z5566,Z1580,Z1580⟩,⟨(R u109 (R u107 Z2420 107) 109),Z7422,(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,Z3433⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3760,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1106,(R (R Z4889 u8 8) u72 72),Z1106,Z1106⟩,⟨Z1877,Z6342,Z1877,Z1877⟩,⟨(R u49 Z2688 49),Z7593,(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨(R Z323 u8 8),(R (R Z4010 u8 8) u72 72),(R Z323 u8 8),(R Z323 u8 8)⟩,⟨(R (R Z1253 u72 72) u120 120),(R Z5055 u124 124),(R (R Z1253 u72 72) u120 120),(R (R Z1253 u72 72) u120 120)⟩,⟨(R u56 Z2055 56),Z6802,(R u56 Z2055 56),(R u56 Z2055 56)⟩,⟨(R u113 Z2934 113),Z7732,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R Z616 u80 80),Z4518,(R Z616 u80 80),(R Z616 u80 80)⟩,⟨Z1423,Z5352,Z1423,Z1423⟩,⟨(R u43 Z2250 43),Z7159,(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨Z3236,Z7848,Z3236,Z3236⟩⟩,⟨⟨Z992,(R (R Z4792 u8 8) u72 72),Z992,Z992⟩,⟨Z1626,Z5679,Z1626,Z1626⟩,⟨(R u113 Z2509 113),(R Z7445 u95 95),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3519⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3831,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1149,Z4943,Z1149,Z1149⟩,⟨(R u109 Z1918 109),Z6480,(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R u56 Z2750 56),Z7623,(R u56 Z2750 56),(R u56 Z2750 56)⟩⟩,⟨⟨Z406,(R (R (R Z4039 u8 8) u72 72) u124 124),Z406,Z406⟩,⟨(R u26 Z1314 26),(R Z5219 u124 124),(R u26 Z1314 26),(R u26 Z1314 26)⟩,⟨(R u45 (R u43 Z2114 43) 45),(R (R Z6848 u94 94) u95 95),(R u45 (R u43 Z2114 43) 45),(R u45 (R u43 Z2114 43) 45)⟩,⟨(R u43 Z3002 43),Z7757,(R u43 Z3002 43),(R u43 Z3002 43)⟩⟩,⟨⟨Z724,Z4600,Z724,Z724⟩,⟨(R (R Z1462 u90 90) u124 124),Z5391,(R (R Z1462 u90 90) u124 124),(R (R Z1462 u90 90) u124 124)⟩,⟨(R u45 Z2312 45),Z7238,(R u45 Z2312 45),(R u45 Z2312 45)⟩,Z3271⟩,⟨⟨Z1009,(R (R Z4814 u8 8) u72 72),Z1009,Z1009⟩,⟨(R u49 (R u1 Z1694 1) 49),Z5746,(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨(R u49 Z2528 49),Z7474,(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3589⟩⟩,⟨⟨⟨Z181,Z3876,Z181,Z181⟩,⟨Z1168,Z4993,Z1168,Z1168⟩,⟨(R u70 Z1976 70),(R Z6598 u94 94),(R u70 Z1976 70),(R u70 Z1976 70)⟩,⟨Z2828,(R Z7656 u94 94),Z2828,Z2828⟩⟩,⟨⟨(R u78 Z498 78),Z4218,(R u78 Z498 78),(R u78 Z498 78)⟩,⟨(R u26 Z1331 26),(R Z5255 u124 124),(R u26 Z1331 26),(R u26 Z1331 26)⟩,⟨Z2205,Z6880,Z2205,Z2205⟩,⟨Z3074,(R Z7782 u94 94),Z3074,Z3074⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z4736 u8 8) u72 72),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R Z1518 u95 95),Z5522,(R Z1518 u95 95),(R Z1518 u95 95)⟩,⟨(R u62 (R u45 Z2332 45) 62),Z7292,(R u62 (R u45 Z2332 45) 62),(R u62 (R u45 Z2332 45) 62)⟩,Z3321⟩,⟨⟨Z1031,(R (R Z4844 u8 8) u72 72),Z1031,Z1031⟩,⟨Z1775,(R Z5829 u124 124),Z1775,Z1775⟩,⟨(R u49 Z2576 49),(R Z7514 u95 95),(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3639⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3658,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1036,(R (R Z4851 u8 8) u72 72),Z1036,Z1036⟩,⟨Z1784,(R Z5867 u124 124),Z1784,Z1784⟩,⟨(R u113 Z2602 113),(R Z7532 u94 94),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R Z190 u72 72),Z3881,(R Z190 u72 72),(R Z190 u72 72)⟩,⟨Z1181,(R Z4999 u124 124),Z1181,Z1181⟩,⟨(R u70 Z1985 70),Z6682,(R u70 Z1985 70),(R u70 Z1985 70)⟩,⟨(R Z2835 u120 120),(R Z7663 u95 95),(R Z2835 u120 120),(R Z2835 u120 120)⟩⟩,⟨⟨(R u43 Z519 43),Z4250,(R u43 Z519 43),(R u43 Z519 43)⟩,⟨Z1369,Z5262,Z1369,Z1369⟩,⟨(R u43 Z2217 43),(R Z7073 u94 94),(R u43 Z2217 43),(R u43 Z2217 43)⟩,⟨Z3105,(R Z7788 u94 94),Z3105,Z3105⟩⟩,⟨⟨Z906,(R (R Z4742 u8 8) u72 72),Z906,Z906⟩,⟨(R u62 Z1528 62),Z5533,(R u62 Z1528 62),(R u62 Z1528 62)⟩,⟨(R u109 Z2357 109),Z7406,(R u109 Z2357 109),(R u109 Z2357 109)⟩,Z3351⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3718,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1090,(R (R Z4871 u8 8) u72 72),Z1090,Z1090⟩,⟨Z1856,Z6300,Z1856,Z1856⟩,⟨Z2648,Z7574,Z2648,Z2648⟩⟩,⟨⟨(R u65 Z239 65),(R (R Z3990 u8 8) u72 72),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u56 Z1214 56),Z5028,(R u56 Z1214 56),(R u56 Z1214 56)⟩,⟨Z2034,Z6781,Z2034,Z2034⟩,⟨(R u56 Z2859 56),(R Z7701 u94 94),(R u56 Z2859 56),(R u56 Z2859 56)⟩⟩,⟨⟨Z589,Z4472,Z589,Z589⟩,⟨(R Z1411 u95 95),Z5298,(R Z1411 u95 95),(R Z1411 u95 95)⟩,⟨(R u107 Z2239 107),(R Z7110 u95 95),(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R u62 Z3180 62),(R Z7817 u95 95),(R u62 Z3180 62),(R u62 Z3180 62)⟩⟩,⟨⟨Z980,(R (R Z4778 u8 8) u72 72),Z980,Z980⟩,⟨Z1585,(R Z5585 u124 124),Z1585,Z1585⟩,⟨Z2478,Z7430,Z2478,Z2478⟩,Z3489⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3767,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u70 Z1124 70),(R (R (R Z4902 u8 8) u72 72) u124 124),(R u70 Z1124 70),(R u70 Z1124 70)⟩,⟨Z1883,(R Z6414 u94 94),Z1883,Z1883⟩,⟨(R u113 Z2713 113),(R Z7600 u94 94),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z341,(R (R Z4016 u8 8) u72 72),Z341,Z341⟩,⟨(R Z1301 u90 90),Z5199,(R Z1301 u90 90),(R Z1301 u90 90)⟩,⟨(R u56 Z2066 56),Z6814,(R u56 Z2066 56),(R u56 Z2066 56)⟩,⟨(R u62 Z2958 62),(R Z7737 u94 94),(R u62 Z2958 62),(R u62 Z2958 62)⟩⟩,⟨⟨(R u109 (R u78 Z651 78) 109),Z4536,(R u109 (R u78 Z651 78) 109),(R u109 (R u78 Z651 78) 109)⟩,⟨(R u26 Z1428 26),Z5362,(R u26 Z1428 26),(R u26 Z1428 26)⟩,⟨(R u107 Z2272 107),Z7192,(R u107 Z2272 107),(R u107 Z2272 107)⟩,(R Z3260 u95 95)⟩,⟨⟨Z997,(R (R Z4799 u8 8) u72 72),Z997,Z997⟩,⟨(R u16 Z1637 16),(R Z5699 u124 124),(R u16 Z1637 16),(R u16 Z1637 16)⟩,⟨(R u113 Z2514 113),Z7451,(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3547⟩⟩,⟨⟨⟨Z139,Z3859,Z139,Z139⟩,⟨Z1155,Z4954,Z1155,Z1155⟩,⟨Z1939,Z6558,Z1939,Z1939⟩,⟨(R (R Z2784 u120 120) u126 126),Z7632,(R (R Z2784 u120 120) u126 126),(R (R Z2784 u120 120) u126 126)⟩⟩,⟨⟨(R u65 Z446 65),Z4054,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u26 Z1319 26),Z5227,(R u26 Z1319 26),(R u26 Z1319 26)⟩,⟨Z2155,(R Z6854 u94 94),Z2155,Z2155⟩,⟨(R u43 Z3018 43),Z7768,(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩,⟨⟨(R (R Z774 u80 80) u95 95),Z4628,(R (R Z774 u80 80) u95 95),(R (R Z774 u80 80) u95 95)⟩,⟨Z1468,(R Z5409 u124 124),Z1468,Z1468⟩,⟨(R u109 Z2320 109),Z7253,(R u109 Z2320 109),(R u109 Z2320 109)⟩,(R u62 Z3277 62)⟩,⟨⟨Z1020,(R (R Z4819 u8 8) u72 72),Z1020,Z1020⟩,⟨Z1731,Z5762,Z1731,Z1731⟩,⟨(R u113 Z2549 113),Z7484,(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3609⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3675,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1041,(R (R (R Z4856 u8 8) u72 72) u124 124),Z1041,Z1041⟩,⟨(R u107 Z1819 107),Z6010,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u113 Z2612 113),(R Z7537 u94 94),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R u1 Z206 1),Z3885,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1190,Z5005,Z1190,Z1190⟩,⟨Z1996,Z6733,Z1996,Z1996⟩,⟨(R u56 Z2841 56),Z7683,(R u56 Z2841 56),(R u56 Z2841 56)⟩⟩,⟨⟨(R u107 Z545 107),Z4285,(R u107 Z545 107),(R u107 Z545 107)⟩,⟨Z1383,Z5268,Z1383,Z1383⟩,⟨(R u107 Z2226 107),Z7079,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R u45 Z3121 45),(R Z7792 u94 94),(R u45 Z3121 45),(R u45 Z3121 45)⟩⟩,⟨⟨(R Z933 u90 90),(R (R Z4746 u8 8) u72 72),(R Z933 u90 90),(R Z933 u90 90)⟩,⟨Z1573,(R Z5539 u124 124),Z1573,Z1573⟩,⟨(R u109 (R u78 Z2364 78) 109),Z7413,(R u109 (R u78 Z2364 78) 109),(R u109 (R u78 Z2364 78) 109)⟩,Z3382⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3733,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1095,(R (R Z4877 u8 8) u72 72),Z1095,Z1095⟩,⟨Z1866,(R Z6316 u94 94),Z1866,Z1866⟩,⟨(R (R Z2676 u120 120) u124 124),(R Z7579 u94 94),(R (R Z2676 u120 120) u124 124),(R (R Z2676 u120 120) u124 124)⟩⟩,⟨⟨(R u78 (R u70 Z291 70) 78),(R (R Z4001 u8 8) u72 72),(R u78 (R u70 Z291 70) 78),(R u78 (R u70 Z291 70) 78)⟩,⟨Z1228,(R Z5033 u124 124),Z1228,Z1228⟩,⟨Z2046,Z6788,Z2046,Z2046⟩,⟨(R u56 Z2865 56),(R Z7707 u95 95),(R u56 Z2865 56),(R u56 Z2865 56)⟩⟩,⟨⟨Z605,Z4484,Z605,Z605⟩,⟨(R u26 Z1415 26),(R Z5311 u124 124),(R u26 Z1415 26),(R u26 Z1415 26)⟩,⟨(R u43 Z2243 43),Z7133,(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨(R u62 Z3184 62),Z7832,(R u62 Z3184 62),(R u62 Z3184 62)⟩⟩,⟨⟨Z984,(R (R Z4784 u8 8) u72 72),Z984,Z984⟩,⟨Z1589,Z5657,Z1589,Z1589⟩,⟨(R Z2485 u80 80),Z7434,(R Z2485 u80 80),(R Z2485 u80 80)⟩,Z3498⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3800,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u70 Z1131 70),Z4928,(R u70 Z1131 70),(R u70 Z1131 70)⟩,⟨Z1887,(R Z6458 u94 94),Z1887,Z1887⟩,⟨(R u113 Z2720 113),(R Z7604 u94 94),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z345,(R (R Z4024 u8 8) u72 72),Z345,Z345⟩,⟨Z1306,Z5203,Z1306,Z1306⟩,⟨Z2086,Z6824,Z2086,Z2086⟩,⟨(R (R Z2993 u124 124) u126 126),(R Z7743 u95 95),(R (R Z2993 u124 124) u126 126),(R (R Z2993 u124 124) u126 126)⟩⟩,⟨⟨(R u109 Z659 109),Z4556,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1433,Z5374,Z1433,Z1433⟩,⟨(R u45 Z2297 45),Z7217,(R u45 Z2297 45),(R u45 Z2297 45)⟩,Z3264⟩,⟨⟨Z1002,(R (R Z4804 u8 8) u72 72),Z1002,Z1002⟩,⟨Z1669,Z5719,Z1669,Z1669⟩,⟨(R u113 Z2518 113),(R Z7457 u94 94),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3569⟩⟩,⟨⟨⟨(R Z164 u8 8),Z3863,(R Z164 u8 8),(R Z164 u8 8)⟩,⟨Z1161,Z4961,Z1161,Z1161⟩,⟨Z1964,(R (R Z6572 u94 94) u95 95),Z1964,Z1964⟩,⟨(R u56 Z2790 56),(R Z7644 u95 95),(R u56 Z2790 56),(R u56 Z2790 56)⟩⟩,⟨⟨(R u26 Z469 26),(R Z4109 u124 124),(R u26 Z469 26),(R u26 Z469 26)⟩,⟨(R u26 Z1323 26),Z5234,(R u26 Z1323 26),(R u26 Z1323 26)⟩,⟨Z2178,(R Z6861 u95 95),Z2178,Z2178⟩,⟨(R u107 Z3042 107),(R (R Z7772 u94 94) u95 95),(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨(R u16 Z784 16),(R Z4684 u124 124),(R u16 Z784 16),(R u16 Z784 16)⟩,⟨Z1509,(R Z5461 u124 124),Z1509,Z1509⟩,⟨(R u109 Z2325 109),(R Z7263 u94 94),(R u109 Z2325 109),(R u109 Z2325 109)⟩,(R u56 Z3281 56)⟩,⟨⟨Z1024,(R (R Z4825 u8 8) u72 72),Z1024,Z1024⟩,⟨Z1754,(R Z5776 u124 124),Z1754,Z1754⟩,⟨(R u113 Z2553 113),Z7491,(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3615⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3684,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1065,(R (R Z4861 u8 8) u72 72),Z1065,Z1065⟩,⟨Z1840,Z6110,Z1840,Z1840⟩,⟨(R u113 Z2617 113),Z7548,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u70 (R u65 Z221 65) 70),(R (R Z3975 u8 8) u72 72),(R u70 (R u65 Z221 65) 70),(R u70 (R u65 Z221 65) 70)⟩,⟨Z1197,Z5011,Z1197,Z1197⟩,⟨Z2020,(R Z6740 u95 95),Z2020,Z2020⟩,⟨(R u56 Z2846 56),(R Z7689 u95 95),(R u56 Z2846 56),(R u56 Z2846 56)⟩⟩,⟨⟨(R u107 Z554 107),Z4338,(R u107 Z554 107),(R u107 Z554 107)⟩,⟨Z1390,Z5277,Z1390,Z1390⟩,⟨(R u107 Z2230 107),(R Z7098 u94 94),(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R u109 Z3150 109),(R Z7796 u94 94),(R u109 Z3150 109),(R u109 Z3150 109)⟩⟩,⟨⟨Z958,(R (R Z4769 u8 8) u72 72),Z958,Z958⟩,⟨Z1577,Z5551,Z1577,Z1577⟩,⟨(R u45 (R u43 Z2395 43) 45),Z7418,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,Z3388⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3756,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z1100,(R (R Z4883 u8 8) u72 72),Z1100,Z1100⟩,⟨Z1873,Z6332,Z1873,Z1873⟩,⟨(R (R Z2680 u120 120) u124 124),Z7590,(R (R Z2680 u120 120) u124 124),(R (R Z2680 u120 120) u124 124)⟩⟩,⟨⟨Z315,(R (R Z4006 u8 8) u72 72),Z315,Z315⟩,⟨(R (R Z1250 u72 72) u120 120),Z5046,(R (R Z1250 u72 72) u120 120),(R (R Z1250 u72 72) u120 120)⟩,⟨Z2051,Z6794,Z2051,Z2051⟩,⟨(R u113 Z2921 113),Z7725,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R Z613 u80 80),Z4510,(R Z613 u80 80),(R Z613 u80 80)⟩,⟨Z1420,Z5334,Z1420,Z1420⟩,⟨(R u43 Z2247 43),(R Z7143 u94 94),(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨Z3232,Z7838,Z3232,Z3232⟩⟩,⟨⟨Z989,(R (R Z4789 u8 8) u72 72),Z989,Z989⟩,⟨Z1593,(R Z5669 u124 124),Z1593,Z1593⟩,⟨(R u113 Z2506 113),Z7442,(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3505⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3828,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u70 Z1140 70),Z4936,(R u70 Z1140 70),(R u70 Z1140 70)⟩,⟨(R u45 Z1892 45),Z6472,(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R u62 (R u56 Z2736 56) 62),(R Z7608 u95 95),(R u62 (R u56 Z2736 56) 62),(R u62 (R u56 Z2736 56) 62)⟩⟩,⟨⟨(R Z349 u72 72),(R (R Z4031 u8 8) u72 72),(R Z349 u72 72),(R Z349 u72 72)⟩,⟨(R u26 Z1311 26),Z5214,(R u26 Z1311 26),(R u26 Z1311 26)⟩,⟨(R (R Z2101 u72 72) u120 120),(R Z6839 u94 94),(R (R Z2101 u72 72) u120 120),(R (R Z2101 u72 72) u120 120)⟩,⟨(R (R Z2997 u90 90) u126 126),Z7750,(R (R Z2997 u90 90) u126 126),(R (R Z2997 u90 90) u126 126)⟩⟩,⟨⟨(R u78 (R u70 Z702 70) 78),(R Z4580 u124 124),(R u78 (R u70 Z702 70) 78),(R u78 (R u70 Z702 70) 78)⟩,⟨Z1447,Z5385,Z1447,Z1447⟩,⟨(R u45 Z2301 45),(R Z7230 u95 95),(R u45 Z2301 45),(R u45 Z2301 45)⟩,(R u62 Z3268 62)⟩,⟨⟨Z1006,(R (R Z4808 u8 8) u72 72),Z1006,Z1006⟩,⟨(R (R Z1676 u80 80) u95 95),Z5738,(R (R Z1676 u80 80) u95 95),(R (R Z1676 u80 80) u95 95)⟩,⟨Z2522,(R Z7463 u95 95),Z2522,Z2522⟩,Z3575⟩⟩,⟨⟨⟨Z175,Z3873,Z175,Z175⟩,⟨Z1165,Z4972,Z1165,Z1165⟩,⟨Z1970,(R Z6588 u94 94),Z1970,Z1970⟩,⟨(R u56 Z2797 56),(R Z7653 u94 94),(R u56 Z2797 56),(R u56 Z2797 56)⟩⟩,⟨⟨(R u78 Z486 78),Z4194,(R u78 Z486 78),(R u78 Z486 78)⟩,⟨(R u26 Z1327 26),Z5251,(R u26 Z1327 26),(R u26 Z1327 26)⟩,⟨Z2202,Z6876,Z2202,Z2202⟩,⟨Z3061,(R Z7778 u94 94),Z3061,Z3061⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4708,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R (R Z1515 u94 94) u95 95),(R Z5500 u124 124),(R (R Z1515 u94 94) u95 95),(R (R Z1515 u94 94) u95 95)⟩,⟨Z2329,Z7285,Z2329,Z2329⟩,(R (R (R Z3312 u120 120) u124 124) u126 126)⟩,⟨⟨Z1028,(R (R Z4841 u8 8) u72 72),Z1028,Z1028⟩,⟨Z1771,Z5810,Z1771,Z1771⟩,⟨(R u113 Z2557 113),(R Z7504 u95 95),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3632⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3712,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1077,(R (R Z4867 u8 8) u72 72),Z1077,Z1077⟩,⟨Z1850,Z6162,Z1850,Z1850⟩,⟨(R u56 Z2639 56),Z7562,(R u56 Z2639 56),(R u56 Z2639 56)⟩⟩,⟨⟨(R u65 Z231 65),(R (R Z3983 u8 8) u72 72),(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1201,Z5021,Z1201,Z1201⟩,⟨Z2026,(R Z6755 u94 94),Z2026,Z2026⟩,⟨(R u56 Z2851 56),Z7695,(R u56 Z2851 56),(R u56 Z2851 56)⟩⟩,⟨⟨Z565,Z4366,Z565,Z565⟩,⟨Z1401,Z5286,Z1401,Z1401⟩,⟨(R u107 Z2235 107),Z7104,(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨(R u62 Z3171 62),(R Z7808 u95 95),(R u62 Z3171 62),(R u62 Z3171 62)⟩⟩,⟨⟨Z967,(R (R Z4774 u8 8) u72 72),Z967,Z967⟩,⟨Z1581,Z5572,Z1581,Z1581⟩,⟨(R u109 (R u107 Z2421 107) 109),Z7423,(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,Z3437⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3761,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z1108,(R (R (R Z4891 u8 8) u72 72) u124 124),Z1108,Z1108⟩,⟨Z1879,Z6356,Z1879,Z1879⟩,⟨(R u49 Z2694 49),Z7594,(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨(R Z324 u8 8),(R (R Z4011 u8 8) u72 72),(R Z324 u8 8),(R Z324 u8 8)⟩,⟨Z1254,Z5194,Z1254,Z1254⟩,⟨(R u56 Z2057 56),Z6808,(R u56 Z2057 56),(R u56 Z2057 56)⟩,⟨(R u113 Z2937 113),(R (R Z7733 u94 94) u95 95),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R Z617 u80 80),Z4520,(R Z617 u80 80),(R Z617 u80 80)⟩,⟨(R u26 Z1424 26),Z5354,(R u26 Z1424 26),(R u26 Z1424 26)⟩,⟨(R u43 Z2251 43),Z7163,(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨Z3238,Z7849,Z3238,Z3238⟩⟩,⟨⟨Z993,(R (R Z4793 u8 8) u72 72),Z993,Z993⟩,⟨Z1627,Z5682,Z1627,Z1627⟩,⟨(R u113 Z2510 113),Z7447,(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3521⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3833,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1151,Z4945,Z1151,Z1151⟩,⟨(R u109 Z1924 109),Z6486,(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨(R u62 Z2754 62),Z7625,(R u62 Z2754 62),(R u62 Z2754 62)⟩⟩,⟨⟨(R u1 Z414 1),(R (R (R Z4040 u8 8) u72 72) u124 124),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u26 Z1315 26),Z5221,(R u26 Z1315 26),(R u26 Z1315 26)⟩,⟨(R u109 (R u107 Z2129 107) 109),(R Z6849 u94 94),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨(R u43 Z3005 43),Z7759,(R u43 Z3005 43),(R u43 Z3005 43)⟩⟩,⟨⟨(R u16 Z730 16),Z4604,(R u16 Z730 16),(R u16 Z730 16)⟩,⟨(R (R Z1463 u90 90) u124 124),Z5392,(R (R Z1463 u90 90) u124 124),(R (R Z1463 u90 90) u124 124)⟩,⟨(R u109 Z2314 109),(R Z7239 u94 94),(R u109 Z2314 109),(R u109 Z2314 109)⟩,(R u56 Z3272 56)⟩,⟨⟨Z1016,(R (R Z4815 u8 8) u72 72),Z1016,Z1016⟩,⟨(R u49 (R u1 Z1697 1) 49),(R Z5751 u124 124),(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,⟨(R u49 Z2529 49),Z7475,(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3591⟩⟩,⟨⟨⟨Z182,Z3877,Z182,Z182⟩,⟨Z1175,Z4994,Z1175,Z1175⟩,⟨(R u70 Z1979 70),(R Z6599 u94 94),(R u70 Z1979 70),(R u70 Z1979 70)⟩,⟨Z2830,(R Z7657 u94 94),Z2830,Z2830⟩⟩,⟨⟨Z500,Z4220,Z500,Z500⟩,⟨(R u26 Z1333 26),Z5257,(R u26 Z1333 26),(R u26 Z1333 26)⟩,⟨Z2206,Z6883,Z2206,Z2206⟩,⟨Z3075,(R Z7783 u94 94),Z3075,Z3075⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z4737 u8 8) u72 72),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u26 Z1520 26),Z5524,(R u26 Z1520 26),(R u26 Z1520 26)⟩,⟨(R u45 Z2334 45),Z7398,(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3322⟩,⟨⟨Z1032,(R (R (R Z4846 u8 8) u72 72) u124 124),Z1032,Z1032⟩,⟨Z1779,Z5831,Z1779,Z1779⟩,⟨(R u49 Z2579 49),(R Z7522 u94 94),(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3641⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3671,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1037,(R (R Z4852 u8 8) u72 72),Z1037,Z1037⟩,⟨(R u43 Z1789 43),Z5970,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u113 Z2603 113),(R Z7533 u94 94),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R Z192 u72 72),Z3882,(R Z192 u72 72),(R Z192 u72 72)⟩,⟨Z1184,Z5001,Z1184,Z1184⟩,⟨(R u70 Z1988 70),Z6694,(R u70 Z1988 70),(R u70 Z1988 70)⟩,⟨(R Z2836 u120 120),(R Z7665 u95 95),(R Z2836 u120 120),(R Z2836 u120 120)⟩⟩,⟨⟨(R u43 Z522 43),Z4277,(R u43 Z522 43),(R u43 Z522 43)⟩,⟨Z1371,Z5263,Z1371,Z1371⟩,⟨(R u43 Z2222 43),Z7076,(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨(R u62 (R u45 Z3108 45) 62),(R Z7789 u94 94),(R u62 (R u45 Z3108 45) 62),(R u62 (R u45 Z3108 45) 62)⟩⟩,⟨⟨(R Z930 u90 90),(R (R Z4743 u8 8) u72 72),(R Z930 u90 90),(R Z930 u90 90)⟩,⟨(R u62 (R u26 Z1532 26) 62),Z5534,(R u62 (R u26 Z1532 26) 62),(R u62 (R u26 Z1532 26) 62)⟩,⟨(R u109 (R u78 Z2359 78) 109),Z7407,(R u109 (R u78 Z2359 78) 109),(R u109 (R u78 Z2359 78) 109)⟩,Z3352⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3719,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1091,(R (R (R Z4873 u8 8) u72 72) u124 124),Z1091,Z1091⟩,⟨Z1858,Z6302,Z1858,Z1858⟩,⟨Z2652,Z7575,Z2652,Z2652⟩⟩,⟨⟨(R u78 (R u70 Z281 70) 78),(R (R Z3992 u8 8) u72 72),(R u78 (R u70 Z281 70) 78),(R u78 (R u70 Z281 70) 78)⟩,⟨(R u56 Z1216 56),Z5029,(R u56 Z1216 56),(R u56 Z1216 56)⟩,⟨Z2038,Z6783,Z2038,Z2038⟩,⟨(R u56 Z2861 56),(R Z7702 u94 94),(R u56 Z2861 56),(R u56 Z2861 56)⟩⟩,⟨⟨Z593,Z4474,Z593,Z593⟩,⟨(R Z1412 u95 95),(R Z5300 u124 124),(R Z1412 u95 95),(R Z1412 u95 95)⟩,⟨(R u107 Z2240 107),Z7115,(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R u62 Z3181 62),Z7825,(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨Z981,(R (R Z4779 u8 8) u72 72),Z981,Z981⟩,⟨Z1586,Z5653,Z1586,Z1586⟩,⟨Z2482,Z7431,Z2482,Z2482⟩,Z3491⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3773,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1125,Z4923,Z1125,Z1125⟩,⟨Z1884,(R Z6416 u94 94),Z1884,Z1884⟩,⟨(R u113 Z2714 113),(R Z7601 u94 94),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z342,(R (R Z4019 u8 8) u72 72),Z342,Z342⟩,⟨(R Z1302 u90 90),Z5200,(R Z1302 u90 90),(R Z1302 u90 90)⟩,⟨Z2076,Z6815,Z2076,Z2076⟩,⟨(R u62 (R u26 Z2959 26) 62),(R Z7738 u94 94),(R u62 (R u26 Z2959 26) 62),(R u62 (R u26 Z2959 26) 62)⟩⟩,⟨⟨(R u109 (R u78 Z653 78) 109),(R Z4542 u124 124),(R u109 (R u78 Z653 78) 109),(R u109 (R u78 Z653 78) 109)⟩,⟨(R u26 Z1429 26),Z5367,(R u26 Z1429 26),(R u26 Z1429 26)⟩,⟨(R u107 Z2273 107),(R Z7193 u94 94),(R u107 Z2273 107),(R u107 Z2273 107)⟩,(R Z3261 u95 95)⟩,⟨⟨Z998,(R (R Z4801 u8 8) u72 72),Z998,Z998⟩,⟨(R u16 Z1639 16),Z5701,(R u16 Z1639 16),(R u16 Z1639 16)⟩,⟨(R u113 Z2515 113),(R (R Z7453 u94 94) u95 95),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3563⟩⟩,⟨⟨⟨Z141,Z3860,Z141,Z141⟩,⟨Z1158,Z4955,Z1158,Z1158⟩,⟨Z1943,Z6561,Z1943,Z1943⟩,⟨(R Z2785 u126 126),(R Z7634 u94 94),(R Z2785 u126 126),(R Z2785 u126 126)⟩⟩,⟨⟨(R u65 Z449 65),Z4080,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u26 Z1320 26),Z5228,(R u26 Z1320 26),(R u26 Z1320 26)⟩,⟨Z2175,(R Z6855 u94 94),Z2175,Z2175⟩,⟨(R u43 Z3019 43),(R (R Z7769 u94 94) u95 95),(R u43 Z3019 43),(R u43 Z3019 43)⟩⟩,⟨⟨(R (R Z775 u80 80) u95 95),(R Z4640 u124 124),(R (R Z775 u80 80) u95 95),(R (R Z775 u80 80) u95 95)⟩,⟨Z1471,Z5443,Z1471,Z1471⟩,⟨(R u109 Z2321 109),Z7255,(R u109 Z2321 109),(R u109 Z2321 109)⟩,(R u62 (R u56 Z3278 56) 62)⟩,⟨⟨Z1021,(R (R Z4820 u8 8) u72 72),Z1021,Z1021⟩,⟨Z1742,Z5763,Z1742,Z1742⟩,⟨(R u113 Z2550 113),Z7485,(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3610⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3677,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1044,(R (R Z4858 u8 8) u72 72),Z1044,Z1044⟩,⟨(R u107 Z1828 107),Z6012,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u113 Z2613 113),(R Z7538 u94 94),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R u1 Z207 1),Z3886,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨Z1193,Z5006,Z1193,Z1193⟩,⟨Z2006,Z6735,Z2006,Z2006⟩,⟨(R u56 Z2843 56),Z7685,(R u56 Z2843 56),(R u56 Z2843 56)⟩⟩,⟨⟨(R u107 Z547 107),Z4292,(R u107 Z547 107),(R u107 Z547 107)⟩,⟨Z1385,Z5269,Z1385,Z1385⟩,⟨(R u107 Z2227 107),Z7083,(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨(R u109 Z3143 109),(R Z7793 u94 94),(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩,⟨⟨(R Z934 u90 90),(R (R (R Z4748 u8 8) u72 72) u124 124),(R Z934 u90 90),(R Z934 u90 90)⟩,⟨Z1574,Z5541,Z1574,Z1574⟩,⟨(R u45 (R u43 Z2383 43) 45),(R Z7414 u94 94),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,Z3384⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3735,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1096,(R (R Z4878 u8 8) u72 72),Z1096,Z1096⟩,⟨Z1867,(R Z6320 u95 95),Z1867,Z1867⟩,⟨(R Z2677 u120 120),Z7584,(R Z2677 u120 120),(R Z2677 u120 120)⟩⟩,⟨⟨(R u78 (R u70 Z293 70) 78),(R (R Z4002 u8 8) u72 72),(R u78 (R u70 Z293 70) 78),(R u78 (R u70 Z293 70) 78)⟩,⟨Z1229,Z5035,Z1229,Z1229⟩,⟨Z2047,Z6789,Z2047,Z2047⟩,⟨(R u56 Z2866 56),(R Z7708 u95 95),(R u56 Z2866 56),(R u56 Z2866 56)⟩⟩,⟨⟨Z607,Z4494,Z607,Z607⟩,⟨(R u26 Z1416 26),Z5328,(R u26 Z1416 26),(R u26 Z1416 26)⟩,⟨(R u43 Z2244 43),Z7135,(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨Z3211,Z7833,Z3211,Z3211⟩⟩,⟨⟨Z985,(R (R Z4785 u8 8) u72 72),Z985,Z985⟩,⟨Z1590,Z5658,Z1590,Z1590⟩,⟨(R u49 Z2490 49),(R Z7435 u94 94),(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3500⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3823,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u70 Z1133 70),Z4931,(R u70 Z1133 70),(R u70 Z1133 70)⟩,⟨Z1888,(R Z6460 u94 94),Z1888,Z1888⟩,⟨(R u113 Z2725 113),(R Z7605 u95 95),(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨Z346,(R (R Z4026 u8 8) u72 72),Z346,Z346⟩,⟨(R u26 Z1308 26),(R Z5205 u124 124),(R u26 Z1308 26),(R u26 Z1308 26)⟩,⟨(R (R Z2098 u72 72) u120 120),Z6825,(R (R Z2098 u72 72) u120 120),(R (R Z2098 u72 72) u120 120)⟩,⟨(R (R (R Z2994 u90 90) u124 124) u126 126),(R Z7744 u95 95),(R (R (R Z2994 u90 90) u124 124) u126 126),(R (R (R Z2994 u90 90) u124 124) u126 126)⟩⟩,⟨⟨(R u109 Z660 109),Z4560,(R u109 Z660 109),(R u109 Z660 109)⟩,⟨Z1438,(R Z5379 u124 124),Z1438,Z1438⟩,⟨(R u45 Z2298 45),(R Z7218 u94 94),(R u45 Z2298 45),(R u45 Z2298 45)⟩,(R u62 Z3265 62)⟩,⟨⟨Z1003,(R (R Z4805 u8 8) u72 72),Z1003,Z1003⟩,⟨(R (R (R Z1672 u80 80) u94 94) u95 95),Z5720,(R (R (R Z1672 u80 80) u94 94) u95 95),(R (R (R Z1672 u80 80) u94 94) u95 95)⟩,⟨(R u113 Z2519 113),(R Z7458 u94 94),(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3570⟩⟩,⟨⟨⟨Z165,Z3864,Z165,Z165⟩,⟨Z1162,(R Z4963 u124 124),Z1162,Z1162⟩,⟨(R Z1966 u6 6),(R Z6580 u94 94),(R Z1966 u6 6),(R Z1966 u6 6)⟩,⟨(R u56 Z2793 56),Z7648,(R u56 Z2793 56),(R u56 Z2793 56)⟩⟩,⟨⟨(R u26 Z475 26),(R Z4110 u124 124),(R u26 Z475 26),(R u26 Z475 26)⟩,⟨(R u26 Z1324 26),Z5247,(R u26 Z1324 26),(R u26 Z1324 26)⟩,⟨Z2179,Z6865,Z2179,Z2179⟩,⟨(R u107 Z3044 107),(R (R Z7774 u94 94) u95 95),(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩,⟨⟨(R u16 Z787 16),Z4692,(R u16 Z787 16),(R u16 Z787 16)⟩,⟨Z1510,Z5483,Z1510,Z1510⟩,⟨(R u109 Z2326 109),(R Z7264 u94 94),(R u109 Z2326 109),(R u109 Z2326 109)⟩,(R u56 Z3282 56)⟩,⟨⟨Z1025,(R (R Z4838 u8 8) u72 72),Z1025,Z1025⟩,⟨Z1755,(R Z5793 u124 124),Z1755,Z1755⟩,⟨(R u113 Z2554 113),(R Z7492 u94 94),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3616⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3707,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1068,(R (R Z4862 u8 8) u72 72),Z1068,Z1068⟩,⟨Z1841,Z6122,Z1841,Z1841⟩,⟨Z2626,Z7552,Z2626,Z2626⟩⟩,⟨⟨(R u70 (R u65 Z225 65) 70),(R (R Z3976 u8 8) u72 72),(R u70 (R u65 Z225 65) 70),(R u70 (R u65 Z225 65) 70)⟩,⟨(R Z1198 u95 95),Z5012,(R Z1198 u95 95),(R Z1198 u95 95)⟩,⟨Z2021,Z6744,Z2021,Z2021⟩,⟨(R u56 Z2847 56),Z7692,(R u56 Z2847 56),(R u56 Z2847 56)⟩⟩,⟨⟨(R u107 Z556 107),Z4340,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1394,Z5279,Z1394,Z1394⟩,⟨(R u107 Z2232 107),Z7101,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R u109 Z3151 109),(R Z7799 u95 95),(R u109 Z3151 109),(R u109 Z3151 109)⟩⟩,⟨⟨Z959,(R (R Z4770 u8 8) u72 72),Z959,Z959⟩,⟨Z1578,Z5560,Z1578,Z1578⟩,⟨(R u109 (R u107 Z2409 107) 109),Z7419,(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,Z3412⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3758,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1102,(R (R Z4884 u8 8) u72 72),Z1102,Z1102⟩,⟨Z1875,Z6334,Z1875,Z1875⟩,⟨(R u49 Z2682 49),Z7591,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z320,(R (R Z4007 u8 8) u72 72),Z320,Z320⟩,⟨(R (R Z1251 u72 72) u120 120),(R Z5048 u124 124),(R (R Z1251 u72 72) u120 120),(R (R Z1251 u72 72) u120 120)⟩,⟨(R u56 Z2052 56),(R Z6797 u94 94),(R u56 Z2052 56),(R u56 Z2052 56)⟩,⟨(R u113 Z2924 113),Z7728,(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨(R Z614 u80 80),Z4514,(R Z614 u80 80),(R Z614 u80 80)⟩,⟨Z1421,(R Z5337 u124 124),Z1421,Z1421⟩,⟨(R u43 Z2248 43),(R Z7144 u94 94),(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨Z3234,Z7844,Z3234,Z3234⟩⟩,⟨⟨Z990,(R (R Z4790 u8 8) u72 72),Z990,Z990⟩,⟨Z1594,Z5674,Z1594,Z1594⟩,⟨(R u113 Z2507 113),Z7443,(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3506⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3829,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R Z1143 u94 94),Z4938,(R Z1143 u94 94),(R Z1143 u94 94)⟩,⟨(R u45 Z1898 45),Z6476,(R u45 Z1898 45),(R u45 Z1898 45)⟩,⟨(R u62 (R u56 Z2748 56) 62),Z7616,(R u62 (R u56 Z2748 56) 62),(R u62 (R u56 Z2748 56) 62)⟩⟩,⟨⟨(R Z350 u72 72),(R (R Z4032 u8 8) u72 72),(R Z350 u72 72),(R Z350 u72 72)⟩,⟨(R u26 Z1312 26),Z5215,(R u26 Z1312 26),(R u26 Z1312 26)⟩,⟨(R u45 (R u43 Z2103 43) 45),Z6843,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨(R (R (R Z2998 u90 90) u124 124) u126 126),Z7754,(R (R (R Z2998 u90 90) u124 124) u126 126),(R (R (R Z2998 u90 90) u124 124) u126 126)⟩⟩,⟨⟨(R u78 (R u70 Z715 70) 78),Z4586,(R u78 (R u70 Z715 70) 78),(R u78 (R u70 Z715 70) 78)⟩,⟨Z1456,(R Z5387 u124 124),Z1456,Z1456⟩,⟨(R u45 Z2307 45),Z7233,(R u45 Z2307 45),(R u45 Z2307 45)⟩,(R u56 Z3269 56)⟩,⟨⟨Z1007,(R (R (R Z4810 u8 8) u72 72) u124 124),Z1007,Z1007⟩,⟨(R (R Z1677 u80 80) u94 94),Z5742,(R (R Z1677 u80 80) u94 94),(R (R Z1677 u80 80) u94 94)⟩,⟨(R u49 Z2525 49),(R Z7464 u95 95),(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3579⟩⟩,⟨⟨⟨Z176,Z3874,Z176,Z176⟩,⟨Z1166,Z4973,Z1166,Z1166⟩,⟨Z1972,(R Z6594 u94 94),Z1972,Z1972⟩,⟨Z2807,(R Z7654 u94 94),Z2807,Z2807⟩⟩,⟨⟨(R u78 Z492 78),Z4210,(R u78 Z492 78),(R u78 Z492 78)⟩,⟨(R u26 Z1329 26),Z5252,(R u26 Z1329 26),(R u26 Z1329 26)⟩,⟨Z2203,Z6878,Z2203,Z2203⟩,⟨Z3067,(R Z7780 u94 94),Z3067,Z3067⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R Z4734 u8 8) u72 72),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R (R Z1516 u94 94) u95 95),(R Z5507 u124 124),(R (R Z1516 u94 94) u95 95),(R (R Z1516 u94 94) u95 95)⟩,⟨(R u45 Z2330 45),Z7288,(R u45 Z2330 45),(R u45 Z2330 45)⟩,(R (R Z3313 u124 124) u126 126)⟩,⟨⟨Z1029,(R (R Z4842 u8 8) u72 72),Z1029,Z1029⟩,⟨Z1772,(R Z5815 u124 124),Z1772,Z1772⟩,⟨(R u113 Z2558 113),Z7507,(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3633⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3713,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1082,(R (R Z4868 u8 8) u72 72),Z1082,Z1082⟩,⟨Z1851,Z6227,Z1851,Z1851⟩,⟨(R u56 Z2645 56),(R Z7569 u94 94),(R u56 Z2645 56),(R u56 Z2645 56)⟩⟩,⟨⟨(R u65 Z232 65),(R (R Z3984 u8 8) u72 72),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u56 Z1205 56),Z5023,(R u56 Z1205 56),(R u56 Z1205 56)⟩,⟨Z2028,Z6760,Z2028,Z2028⟩,⟨(R u56 Z2852 56),(R (R Z7697 u94 94) u95 95),(R u56 Z2852 56),(R u56 Z2852 56)⟩⟩,⟨⟨(R u16 Z576 16),Z4368,(R u16 Z576 16),(R u16 Z576 16)⟩,⟨(R Z1407 u95 95),Z5287,(R Z1407 u95 95),(R Z1407 u95 95)⟩,⟨(R u107 Z2236 107),Z7107,(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨(R u62 Z3173 62),(R Z7810 u95 95),(R u62 Z3173 62),(R u62 Z3173 62)⟩⟩,⟨⟨Z968,(R (R Z4775 u8 8) u72 72),Z968,Z968⟩,⟨Z1582,Z5576,Z1582,Z1582⟩,⟨Z2435,(R Z7425 u94 94),Z2435,Z2435⟩,Z3439⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3762,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z1110,(R (R Z4893 u8 8) u72 72),Z1110,Z1110⟩,⟨Z1880,Z6384,Z1880,Z1880⟩,⟨(R u49 Z2700 49),(R (R Z7597 u94 94) u95 95),(R u49 Z2700 49),(R u49 Z2700 49)⟩⟩,⟨⟨(R Z325 u8 8),(R (R Z4012 u8 8) u72 72),(R Z325 u8 8),(R Z325 u8 8)⟩,⟨(R u26 Z1255 26),Z5196,(R u26 Z1255 26),(R u26 Z1255 26)⟩,⟨Z2060,(R Z6809 u94 94),Z2060,Z2060⟩,⟨Z2942,(R Z7734 u94 94),Z2942,Z2942⟩⟩,⟨⟨Z618,Z4524,Z618,Z618⟩,⟨(R u26 Z1425 26),Z5356,(R u26 Z1425 26),(R u26 Z1425 26)⟩,⟨(R u43 Z2252 43),Z7165,(R u43 Z2252 43),(R u43 Z2252 43)⟩,⟨Z3239,Z7851,Z3239,Z3239⟩⟩,⟨⟨Z994,(R (R Z4794 u8 8) u72 72),Z994,Z994⟩,⟨(R u16 Z1628 16),Z5686,(R u16 Z1628 16),(R u16 Z1628 16)⟩,⟨(R u113 Z2511 113),Z7448,(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3524⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3835,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1152,Z4947,Z1152,Z1152⟩,⟨(R u109 Z1925 109),Z6526,(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨(R (R Z2781 u120 120) u126 126),Z7627,(R (R Z2781 u120 120) u126 126),(R (R Z2781 u120 120) u126 126)⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4046 u8 8) u72 72),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u26 Z1316 26),Z5223,(R u26 Z1316 26),(R u26 Z1316 26)⟩,⟨(R u109 (R u107 Z2139 107) 109),(R Z6851 u94 94),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨(R u43 Z3007 43),Z7761,(R u43 Z3007 43),(R u43 Z3007 43)⟩⟩,⟨⟨(R u16 Z732 16),(R Z4612 u124 124),(R u16 Z732 16),(R u16 Z732 16)⟩,⟨(R (R Z1465 u90 90) u124 124),Z5402,(R (R Z1465 u90 90) u124 124),(R (R Z1465 u90 90) u124 124)⟩,⟨(R u109 Z2315 109),Z7246,(R u109 Z2315 109),(R u109 Z2315 109)⟩,(R u56 Z3273 56)⟩,⟨⟨Z1017,(R (R Z4816 u8 8) u72 72),Z1017,Z1017⟩,⟨(R u113 (R u65 Z1714 65) 113),Z5753,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u49 Z2530 49),Z7479,(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3593⟩⟩,⟨⟨⟨Z187,Z3878,Z187,Z187⟩,⟨Z1177,Z4995,Z1177,Z1177⟩,⟨Z1981,(R Z6600 u94 94),Z1981,Z1981⟩,⟨Z2831,(R Z7658 u94 94),Z2831,Z2831⟩⟩,⟨⟨(R u78 Z503 78),Z4234,(R u78 Z503 78),(R u78 Z503 78)⟩,⟨Z1360,Z5258,Z1360,Z1360⟩,⟨(R u43 Z2211 43),Z7041,(R u43 Z2211 43),(R u43 Z2211 43)⟩,⟨Z3076,(R Z7784 u94 94),Z3076,Z3076⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z4739 u8 8) u72 72),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u62 Z1523 62),Z5527,(R u62 Z1523 62),(R u62 Z1523 62)⟩,⟨(R u62 (R u45 Z2335 45) 62),Z7399,(R u62 (R u45 Z2335 45) 62),(R u62 (R u45 Z2335 45) 62)⟩,Z3325⟩,⟨⟨Z1033,(R (R Z4848 u8 8) u72 72),Z1033,Z1033⟩,⟨Z1780,Z5842,Z1780,Z1780⟩,⟨(R u49 Z2588 49),Z7526,(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3652⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3672,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1038,(R (R Z4853 u8 8) u72 72),Z1038,Z1038⟩,⟨(R u107 Z1815 107),Z5972,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u113 Z2604 113),(R Z7534 u94 94),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R Z193 u72 72),Z3883,(R Z193 u72 72),(R Z193 u72 72)⟩,⟨Z1186,Z5003,Z1186,Z1186⟩,⟨(R u70 Z1989 70),Z6710,(R u70 Z1989 70),(R u70 Z1989 70)⟩,⟨(R Z2837 u120 120),Z7678,(R Z2837 u120 120),(R Z2837 u120 120)⟩⟩,⟨⟨(R u43 Z531 43),Z4280,(R u43 Z531 43),(R u43 Z531 43)⟩,⟨Z1377,(R Z5265 u124 124),Z1377,Z1377⟩,⟨(R u43 Z2224 43),Z7077,(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨(R u62 (R u45 Z3111 45) 62),(R Z7790 u94 94),(R u62 (R u45 Z3111 45) 62),(R u62 (R u45 Z3111 45) 62)⟩⟩,⟨⟨(R Z931 u90 90),(R (R Z4744 u8 8) u72 72),(R Z931 u90 90),(R Z931 u90 90)⟩,⟨(R u62 Z1534 62),Z5536,(R u62 Z1534 62),(R u62 Z1534 62)⟩,⟨(R u109 Z2360 109),Z7408,(R u109 Z2360 109),(R u109 Z2360 109)⟩,Z3357⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3721,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1093,(R (R Z4875 u8 8) u72 72),Z1093,Z1093⟩,⟨Z1862,Z6304,Z1862,Z1862⟩,⟨Z2670,Z7576,Z2670,Z2670⟩⟩,⟨⟨(R u78 (R u70 Z282 70) 78),(R (R Z3995 u8 8) u72 72),(R u78 (R u70 Z282 70) 78),(R u78 (R u70 Z282 70) 78)⟩,⟨(R u56 Z1219 56),Z5030,(R u56 Z1219 56),(R u56 Z1219 56)⟩,⟨Z2043,(R Z6784 u94 94),Z2043,Z2043⟩,⟨(R u56 Z2862 56),(R Z7703 u94 94),(R u56 Z2862 56),(R u56 Z2862 56)⟩⟩,⟨⟨Z594,Z4476,Z594,Z594⟩,⟨Z1413,Z5302,Z1413,Z1413⟩,⟨(R u107 Z2241 107),Z7116,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R u62 Z3182 62),Z7828,(R u62 Z3182 62),(R u62 Z3182 62)⟩⟩,⟨⟨Z982,(R (R (R Z4781 u8 8) u72 72) u124 124),Z982,Z982⟩,⟨Z1587,Z5655,Z1587,Z1587⟩,⟨(R Z2483 u80 80),Z7432,(R Z2483 u80 80),(R Z2483 u80 80)⟩,Z3495⟩⟩,⟨⟨⟨Z88,Z3774,Z88,Z88⟩,⟨(R u70 Z1127 70),Z4925,(R u70 Z1127 70),(R u70 Z1127 70)⟩,⟨Z1885,Z6434,Z1885,Z1885⟩,⟨(R u113 Z2718 113),(R Z7602 u94 94),(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨Z343,(R (R Z4020 u8 8) u72 72),Z343,Z343⟩,⟨(R Z1304 u90 90),Z5201,(R Z1304 u90 90),(R Z1304 u90 90)⟩,⟨Z2077,Z6816,Z2077,Z2077⟩,⟨(R u26 Z2962 26),(R Z7739 u94 94),(R u26 Z2962 26),(R u26 Z2962 26)⟩⟩,⟨⟨(R u109 (R u78 Z654 78) 109),(R Z4544 u124 124),(R u109 (R u78 Z654 78) 109),(R u109 (R u78 Z654 78) 109)⟩,⟨Z1431,Z5368,Z1431,Z1431⟩,⟨(R u107 Z2275 107),Z7200,(R u107 Z2275 107),(R u107 Z2275 107)⟩,(R Z3262 u95 95)⟩,⟨⟨Z999,(R (R Z4802 u8 8) u72 72),Z999,Z999⟩,⟨(R u16 Z1642 16),Z5709,(R u16 Z1642 16),(R u16 Z1642 16)⟩,⟨(R u113 Z2516 113),(R Z7455 u94 94),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3564⟩⟩,⟨⟨⟨Z161,Z3861,Z161,Z161⟩,⟨Z1159,Z4958,Z1159,Z1159⟩,⟨Z1949,Z6562,Z1949,Z1949⟩,⟨(R (R Z2786 u120 120) u126 126),Z7641,(R (R Z2786 u120 120) u126 126),(R (R Z2786 u120 120) u126 126)⟩⟩,⟨⟨Z455,Z4088,Z455,Z455⟩,⟨(R u26 Z1321 26),Z5230,(R u26 Z1321 26),(R u26 Z1321 26)⟩,⟨Z2176,(R Z6859 u95 95),Z2176,Z2176⟩,⟨(R u107 Z3037 107),(R (R Z7770 u94 94) u95 95),(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨(R Z776 u95 95),Z4648,(R Z776 u95 95),(R Z776 u95 95)⟩,⟨Z1477,(R Z5451 u124 124),Z1477,Z1477⟩,⟨(R u109 Z2323 109),(R (R Z7257 u94 94) u95 95),(R u109 Z2323 109),(R u109 Z2323 109)⟩,(R u62 (R u56 Z3279 56) 62)⟩,⟨⟨Z1022,(R (R Z4821 u8 8) u72 72),Z1022,Z1022⟩,⟨Z1745,(R Z5765 u124 124),Z1745,Z1745⟩,⟨(R u113 Z2551 113),Z7488,(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3613⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3680,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1063,(R (R Z4859 u8 8) u72 72),Z1063,Z1063⟩,⟨Z1833,Z6013,Z1833,Z1833⟩,⟨(R u113 Z2614 113),(R Z7544 u95 95),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u1 Z211 1),(R (R Z3895 u8 8) u72 72),(R u1 Z211 1),(R u1 Z211 1)⟩,⟨(R Z1195 u95 95),Z5007,(R Z1195 u95 95),(R Z1195 u95 95)⟩,⟨Z2017,Z6736,Z2017,Z2017⟩,⟨(R u56 Z2844 56),Z7687,(R u56 Z2844 56),(R u56 Z2844 56)⟩⟩,⟨⟨(R u107 Z548 107),(R Z4304 u124 124),(R u107 Z548 107),(R u107 Z548 107)⟩,⟨Z1388,Z5271,Z1388,Z1388⟩,⟨(R u107 Z2228 107),Z7095,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R u109 Z3145 109),(R Z7794 u94 94),(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩,⟨⟨Z941,(R (R Z4750 u8 8) u72 72),Z941,Z941⟩,⟨Z1575,Z5546,Z1575,Z1575⟩,⟨(R u45 (R u43 Z2393 43) 45),(R Z7415 u95 95),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,Z3385⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3737,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1097,(R (R (R Z4880 u8 8) u72 72) u124 124),Z1097,Z1097⟩,⟨Z1869,Z6328,Z1869,Z1869⟩,⟨(R Z2678 u124 124),(R Z7588 u94 94),(R Z2678 u124 124),(R Z2678 u124 124)⟩⟩,⟨⟨(R (R u70 Z296 70) u72 72),(R (R Z4003 u8 8) u72 72),(R (R u70 Z296 70) u72 72),(R (R u70 Z296 70) u72 72)⟩,⟨Z1232,Z5042,Z1232,Z1232⟩,⟨Z2048,Z6790,Z2048,Z2048⟩,⟨Z2893,(R Z7710 u95 95),Z2893,Z2893⟩⟩,⟨⟨Z611,Z4496,Z611,Z611⟩,⟨(R u26 Z1417 26),Z5331,(R u26 Z1417 26),(R u26 Z1417 26)⟩,⟨(R u43 Z2245 43),(R Z7141 u94 94),(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨Z3226,Z7835,Z3226,Z3226⟩⟩,⟨⟨Z986,(R (R Z4787 u8 8) u72 72),Z986,Z986⟩,⟨Z1591,Z5662,Z1591,Z1591⟩,⟨(R u49 Z2495 49),Z7440,(R u49 Z2495 49),(R u49 Z2495 49)⟩,Z3501⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3826,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1134,Z4932,Z1134,Z1134⟩,⟨Z1889,(R Z6462 u95 95),Z1889,Z1889⟩,⟨(R u113 Z2726 113),(R Z7606 u95 95),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R Z347 u72 72),(R (R Z4028 u8 8) u72 72),(R Z347 u72 72),(R Z347 u72 72)⟩,⟨(R u26 Z1309 26),Z5207,(R u26 Z1309 26),(R u26 Z1309 26)⟩,⟨(R (R Z2099 u72 72) u120 120),Z6827,(R (R Z2099 u72 72) u120 120),(R (R Z2099 u72 72) u120 120)⟩,⟨(R (R (R Z2995 u90 90) u124 124) u126 126),(R Z7745 u95 95),(R (R (R Z2995 u90 90) u124 124) u126 126),(R (R (R Z2995 u90 90) u124 124) u126 126)⟩⟩,⟨⟨(R u109 Z663 109),Z4568,(R u109 Z663 109),(R u109 Z663 109)⟩,⟨Z1444,Z5382,Z1444,Z1444⟩,⟨(R u45 Z2299 45),Z7220,(R u45 Z2299 45),(R u45 Z2299 45)⟩,(R u62 (R u56 Z3266 56) 62)⟩,⟨⟨Z1004,(R (R Z4806 u8 8) u72 72),Z1004,Z1004⟩,⟨(R (R (R Z1674 u80 80) u94 94) u95 95),Z5727,(R (R (R Z1674 u80 80) u94 94) u95 95),(R (R (R Z1674 u80 80) u94 94) u95 95)⟩,⟨(R u113 Z2520 113),(R Z7459 u94 94),(R u113 Z2520 113),(R u113 Z2520 113)⟩,Z3572⟩⟩,⟨⟨⟨(R Z166 u8 8),Z3866,(R Z166 u8 8),(R Z166 u8 8)⟩,⟨Z1163,Z4970,Z1163,Z1163⟩,⟨(R Z1967 u6 6),(R Z6582 u94 94),(R Z1967 u6 6),(R Z1967 u6 6)⟩,⟨(R u56 Z2795 56),Z7650,(R u56 Z2795 56),(R u56 Z2795 56)⟩⟩,⟨⟨(R u26 Z479 26),(R Z4111 u124 124),(R u26 Z479 26),(R u26 Z479 26)⟩,⟨(R u26 Z1325 26),Z5248,(R u26 Z1325 26),(R u26 Z1325 26)⟩,⟨Z2197,Z6869,Z2197,Z2197⟩,⟨(R u107 Z3045 107),(R (R Z7775 u94 94) u95 95),(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩,⟨⟨(R u16 Z796 16),(R Z4698 u124 124),(R u16 Z796 16),(R u16 Z796 16)⟩,⟨(R (R Z1513 u94 94) u95 95),(R Z5491 u124 124),(R (R Z1513 u94 94) u95 95),(R (R Z1513 u94 94) u95 95)⟩,⟨(R u109 Z2327 109),(R Z7267 u95 95),(R u109 Z2327 109),(R u109 Z2327 109)⟩,Z3300⟩,⟨⟨Z1026,(R (R Z4839 u8 8) u72 72),Z1026,Z1026⟩,⟨Z1756,(R Z5799 u124 124),Z1756,Z1756⟩,⟨(R u113 Z2555 113),Z7499,(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3619⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3708,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1070,(R (R Z4863 u8 8) u72 72),Z1070,Z1070⟩,⟨Z1847,(R Z6134 u94 94),Z1847,Z1847⟩,⟨Z2628,Z7553,Z2628,Z2628⟩⟩,⟨⟨(R u70 (R u65 Z226 65) 70),(R (R Z3981 u8 8) u72 72),(R u70 (R u65 Z226 65) 70),(R u70 (R u65 Z226 65) 70)⟩,⟨(R Z1199 u95 95),Z5013,(R Z1199 u95 95),(R Z1199 u95 95)⟩,⟨Z2023,Z6745,Z2023,Z2023⟩,⟨(R u56 Z2849 56),Z7693,(R u56 Z2849 56),(R u56 Z2849 56)⟩⟩,⟨⟨(R u107 Z557 107),Z4342,(R u107 Z557 107),(R u107 Z557 107)⟩,⟨Z1395,Z5280,Z1395,Z1395⟩,⟨(R u107 Z2233 107),Z7102,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R Z3153 u126 126),(R Z7803 u95 95),(R Z3153 u126 126),(R Z3153 u126 126)⟩⟩,⟨⟨Z960,(R (R Z4772 u8 8) u72 72),Z960,Z960⟩,⟨Z1579,Z5561,Z1579,Z1579⟩,⟨(R u109 (R u107 Z2419 107) 109),Z7420,(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,Z3432⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3759,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1104,(R (R (R Z4886 u8 8) u72 72) u124 124),Z1104,Z1104⟩,⟨Z1876,Z6336,Z1876,Z1876⟩,⟨(R u49 Z2687 49),Z7592,(R u49 Z2687 49),(R u49 Z2687 49)⟩⟩,⟨⟨(R Z321 u8 8),(R (R Z4008 u8 8) u72 72),(R Z321 u8 8),(R Z321 u8 8)⟩,⟨(R (R Z1252 u72 72) u120 120),Z5050,(R (R Z1252 u72 72) u120 120),(R (R Z1252 u72 72) u120 120)⟩,⟨Z2054,Z6801,Z2054,Z2054⟩,⟨(R u113 Z2928 113),Z7729,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z615,Z4516,Z615,Z615⟩,⟨Z1422,Z5339,Z1422,Z1422⟩,⟨(R u43 Z2249 43),(R Z7150 u95 95),(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨Z3235,Z7845,Z3235,Z3235⟩⟩,⟨⟨Z991,(R (R Z4791 u8 8) u72 72),Z991,Z991⟩,⟨Z1625,Z5675,Z1625,Z1625⟩,⟨(R u113 Z2508 113),(R Z7444 u94 94),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3517⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3830,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1148,Z4940,Z1148,Z1148⟩,⟨(R u45 Z1899 45),Z6478,(R u45 Z1899 45),(R u45 Z1899 45)⟩,⟨(R u62 (R u56 Z2749 56) 62),Z7619,(R u62 (R u56 Z2749 56) 62),(R u62 (R u56 Z2749 56) 62)⟩⟩,⟨⟨(R Z351 u72 72),(R (R (R Z4038 u8 8) u72 72) u124 124),(R Z351 u72 72),(R Z351 u72 72)⟩,⟨(R u26 Z1313 26),Z5216,(R u26 Z1313 26),(R u26 Z1313 26)⟩,⟨(R u45 (R u43 Z2113 43) 45),Z6844,(R u45 (R u43 Z2113 43) 45),(R u45 (R u43 Z2113 43) 45)⟩,⟨Z2999,Z7755,Z2999,Z2999⟩⟩,⟨⟨(R (R (R u78 Z720 78) u80 80) u94 94),Z4592,(R (R (R u78 Z720 78) u80 80) u94 94),(R (R (R u78 Z720 78) u80 80) u94 94)⟩,⟨(R (R Z1461 u90 90) u124 124),Z5389,(R (R Z1461 u90 90) u124 124),(R (R Z1461 u90 90) u124 124)⟩,⟨(R u45 Z2309 45),Z7236,(R u45 Z2309 45),(R u45 Z2309 45)⟩,Z3270⟩,⟨⟨Z1008,(R (R Z4812 u8 8) u72 72),Z1008,Z1008⟩,⟨(R u49 (R u1 Z1688 1) 49),(R Z5744 u124 124),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u49 Z2526 49),(R Z7466 u95 95),(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3585⟩⟩,⟨⟨⟨Z177,Z3875,Z177,Z177⟩,⟨Z1167,Z4991,Z1167,Z1167⟩,⟨(R u70 Z1973 70),(R Z6597 u94 94),(R u70 Z1973 70),(R u70 Z1973 70)⟩,⟨Z2827,(R Z7655 u94 94),Z2827,Z2827⟩⟩,⟨⟨(R u78 Z496 78),Z4214,(R u78 Z496 78),(R u78 Z496 78)⟩,⟨(R u26 Z1330 26),Z5253,(R u26 Z1330 26),(R u26 Z1330 26)⟩,⟨Z2204,Z6879,Z2204,Z2204⟩,⟨Z3073,(R Z7781 u94 94),Z3073,Z3073⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z4735 u8 8) u72 72),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R Z1517 u94 94),Z5521,(R Z1517 u94 94),(R Z1517 u94 94)⟩,⟨(R u45 Z2331 45),Z7289,(R u45 Z2331 45),(R u45 Z2331 45)⟩,(R (R (R Z3316 u120 120) u124 124) u126 126)⟩,⟨⟨Z1030,(R (R Z4843 u8 8) u72 72),Z1030,Z1030⟩,⟨Z1774,(R Z5825 u124 124),Z1774,Z1774⟩,⟨Z2574,(R Z7513 u94 94),Z2574,Z2574⟩,Z3635⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3715,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1083,(R (R Z4869 u8 8) u72 72),Z1083,Z1083⟩,⟨Z1852,Z6296,Z1852,Z1852⟩,⟨(R u56 Z2646 56),Z7572,(R u56 Z2646 56),(R u56 Z2646 56)⟩⟩,⟨⟨(R u65 Z233 65),(R (R Z3986 u8 8) u72 72),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u56 Z1208 56),Z5024,(R u56 Z1208 56),(R u56 Z1208 56)⟩,⟨Z2029,Z6779,Z2029,Z2029⟩,⟨(R u56 Z2853 56),(R Z7698 u94 94),(R u56 Z2853 56),(R u56 Z2853 56)⟩⟩,⟨⟨(R u16 Z577 16),(R Z4410 u124 124),(R u16 Z577 16),(R u16 Z577 16)⟩,⟨(R Z1408 u95 95),(R Z5289 u124 124),(R Z1408 u95 95),(R Z1408 u95 95)⟩,⟨(R u107 Z2237 107),Z7108,(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨(R u62 Z3176 62),(R Z7811 u95 95),(R u62 Z3176 62),(R u62 Z3176 62)⟩⟩,⟨⟨Z970,(R (R Z4776 u8 8) u72 72),Z970,Z970⟩,⟨Z1583,(R Z5578 u124 124),Z1583,Z1583⟩,⟨Z2456,Z7428,Z2456,Z2456⟩,Z3465⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3763,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z1113,(R (R (R Z4895 u8 8) u72 72) u124 124),Z1113,Z1113⟩,⟨Z1881,Z6404,Z1881,Z1881⟩,⟨(R u113 Z2708 113),(R Z7598 u94 94),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z326,(R (R Z4014 u8 8) u72 72),Z326,Z326⟩,⟨Z1292,Z5197,Z1292,Z1292⟩,⟨(R u56 Z2061 56),(R Z6810 u95 95),(R u56 Z2061 56),(R u56 Z2061 56)⟩,⟨Z2946,(R Z7735 u94 94),Z2946,Z2946⟩⟩,⟨⟨(R u45 Z634 45),Z4532,(R u45 Z634 45),(R u45 Z634 45)⟩,⟨(R u26 Z1426 26),Z5358,(R u26 Z1426 26),(R u26 Z1426 26)⟩,⟨(R u107 Z2269 107),Z7168,(R u107 Z2269 107),(R u107 Z2269 107)⟩,Z3242⟩,⟨⟨Z995,(R (R (R Z4796 u8 8) u72 72) u124 124),Z995,Z995⟩,⟨(R u16 Z1631 16),Z5693,(R u16 Z1631 16),(R u16 Z1631 16)⟩,⟨(R u113 Z2512 113),Z7449,(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3545⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3854,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1153,Z4951,Z1153,Z1153⟩,⟨(R u109 Z1930 109),Z6550,(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R (R Z2782 u120 120) u126 126),Z7628,(R (R Z2782 u120 120) u126 126),(R (R Z2782 u120 120) u126 126)⟩⟩,⟨⟨(R u65 Z437 65),(R (R Z4047 u8 8) u72 72),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u26 Z1317 26),Z5224,(R u26 Z1317 26),(R u26 Z1317 26)⟩,⟨(R u109 (R u107 Z2140 107) 109),(R Z6852 u94 94),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨(R u43 Z3009 43),Z7764,(R u43 Z3009 43),(R u43 Z3009 43)⟩⟩,⟨⟨Z750,Z4620,Z750,Z750⟩,⟨Z1466,Z5403,Z1466,Z1466⟩,⟨(R u109 Z2316 109),Z7247,(R u109 Z2316 109),(R u109 Z2316 109)⟩,(R u62 (R u56 Z3275 56) 62)⟩,⟨⟨Z1018,(R (R Z4817 u8 8) u72 72),Z1018,Z1018⟩,⟨(R u113 (R u65 Z1720 65) 113),Z5755,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u49 Z2531 49),Z7481,(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3595⟩⟩,⟨⟨⟨(R Z188 u72 72),Z3879,(R Z188 u72 72),(R Z188 u72 72)⟩,⟨Z1178,Z4996,Z1178,Z1178⟩,⟨(R u70 Z1982 70),(R Z6622 u95 95),(R u70 Z1982 70),(R u70 Z1982 70)⟩,⟨Z2833,(R Z7659 u94 94),Z2833,Z2833⟩⟩,⟨⟨(R Z509 u90 90),Z4236,(R Z509 u90 90),(R Z509 u90 90)⟩,⟨Z1365,Z5259,Z1365,Z1365⟩,⟨(R u43 Z2213 43),Z7069,(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨Z3077,(R Z7786 u94 94),Z3077,Z3077⟩⟩,⟨⟨Z883,(R (R Z4740 u8 8) u72 72),Z883,Z883⟩,⟨(R u26 Z1524 26),Z5531,(R u26 Z1524 26),(R u26 Z1524 26)⟩,⟨(R u62 (R u45 Z2337 45) 62),Z7401,(R u62 (R u45 Z2337 45) 62),(R u62 (R u45 Z2337 45) 62)⟩,Z3328⟩,⟨⟨Z1034,(R (R Z4849 u8 8) u72 72),Z1034,Z1034⟩,⟨Z1781,(R Z5854 u124 124),Z1781,Z1781⟩,⟨(R u49 Z2590 49),Z7527,(R u49 Z2590 49),(R u49 Z2590 49)⟩,Z3654⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30013 ok30013)
