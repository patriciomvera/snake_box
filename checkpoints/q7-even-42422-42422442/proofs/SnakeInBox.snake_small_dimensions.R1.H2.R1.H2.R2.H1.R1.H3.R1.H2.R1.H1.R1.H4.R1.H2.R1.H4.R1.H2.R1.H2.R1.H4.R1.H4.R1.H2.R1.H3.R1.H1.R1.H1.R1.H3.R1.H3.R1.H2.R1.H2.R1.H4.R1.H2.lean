import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1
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
private def s30448 : Store4 := (node (node (node (node (node (node (lf 77978150488493595035746308) (lf 112155286593552) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 59926672416781) (lf 1144014372185554984) (lf 59926672416781) (lf 59926672416781)) (node (lf 696403) (lf 8560136001704948105224) (lf 696403) (lf 696403)) (node (lf 1657386792662171752) (lf 6789194543922755797030) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 13624254603) (lf 138550680248444) (lf 13624254603) (lf 13624254603)) (node (lf 1466419) (lf 9298276000423524368428) (lf 1466419) (lf 1466419)) (node (lf 1007643) (lf 8707709956493916209164) (lf 1007643) (lf 1007643)) (node (lf 13872496543862660726840) (lf 103366441533496) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 153935386165256) (lf 1134993975837704208) (lf 153935386165256) (lf 153935386165256)) (node (lf 16980091053) (lf 9298276019115222040654) (lf 16980091053) (lf 16980091053)) (node (lf 1876069) (lf 1071953478270435376) (lf 1876069) (lf 1876069)) (lf 3547567)) (node (node (lf 31338833174565) (lf 9150341752166807830558) (lf 31338833174565) (lf 31338833174565)) (node (lf 15638012101) (lf 14161428530) (lf 15638012101) (lf 15638012101)) (node (lf 16040960235) (lf 828760198708920370) (lf 16040960235) (lf 16040960235)) (lf 3375445))) (node (node (node (lf 1089541) (lf 878296495940796446) (lf 1089541) (lf 1089541)) (node (lf 130304007577741) (lf 9298113868637915480104) (lf 130304007577741) (lf 130304007577741)) (node (lf 9003002017000365523092) (lf 828743704692326412) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 7852679219) (lf 8707664936990316838954) (lf 7852679219) (lf 7852679219))) (node (node (lf 112159649513604) (lf 1117004865827602467) (lf 112159649513604) (lf 112159649513604)) (node (lf 1387172460931514404) (lf 1080977172481310798) (lf 1387172460931514404) (lf 1387172460931514404)) (node (lf 6510321749) (lf 765699907113009166) (lf 6510321749) (lf 6510321749)) (node (lf 8523833451) (lf 129755526299716) (lf 8523833451) (lf 8523833451))) (node (node (lf 156136825651226) (lf 1008900880973791248) (lf 156136825651226) (lf 156136825651226)) (node (lf 12819341473) (lf 9372063005305799114848) (lf 12819341473) (lf 12819341473)) (node (lf 15906676901) (lf 1098981673104474172) (lf 15906676901) (lf 15906676901)) (lf 3490073)) (node (node (lf 57728186064937) (lf 954863187164561438) (lf 57728186064937) (lf 57728186064937)) (node (lf 12249124504285601153092) (lf 6493884492663606050824) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 62129722466349) (lf 1062977066146562152) (lf 62129722466349) (lf 62129722466349)) (lf 3514795))) (node (node (node (lf 13221798021) (lf 107214598897704) (lf 13221798021) (lf 13221798021)) (node (lf 7449485351) (lf 1080963977670688812) (lf 7449485351) (lf 7449485351)) (node (lf 2023635) (lf 1071944681640542220) (lf 2023635) (lf 2023635)) (node (lf 139104933028083) (lf 97868346441776) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 113260302033034) (lf 1135023662652096547) (lf 113260302033034) (lf 113260302033034)) (node (lf 991289) (lf 1144050657008795768) (lf 991289) (lf 991289)) (node (lf 794719) (lf 96767761874992) (lf 794719) (lf 794719)) (lf 14020088513050138345532)) (node (node (lf 8191210140077751713934) (lf 1117002666804314128) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 1630403) (lf 116010289102896) (lf 1630403) (lf 1630403)) (node (lf 15503777959) (lf 765702107344224292) (lf 15503777959) (lf 15503777959)) (lf 3227941)) (node (node (lf 128105521160357) (lf 7822347315643144585246) (lf 128105521160357) (lf 128105521160357)) (node (lf 130305886822541) (lf 738678308946083848) (lf 130305886822541) (lf 130305886822541)) (node (lf 139104127590605) (lf 6936741473815424745508) (lf 139104127590605) (lf 139104127590605)) (lf 3457393))) (node (node (node (lf 1140924421) (lf 1135001672419401772) (lf 1140924421) (lf 1140924421)) (node (lf 3288703017) (lf 9371864818334892130348) (lf 3288703017) (lf 3288703017)) (node (lf 8120901705) (lf 6789194529629104635916) (lf 8120901705) (lf 8120901705)) (node (lf 8523800679) (lf 130853695766576) (lf 8523800679) (lf 8523800679))) (node (node (lf 116558232961156) (lf 1117024657037197379) (lf 116558232961156) (lf 116558232961156)) (node (lf 12819194011) (lf 8855392030659290234956) (lf 12819194011) (lf 12819194011)) (node (lf 106994141370981130044981282) (lf 11007066148) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 14093884496544902529118)) (node (node (lf 774711505958748292) (lf 1080987063388209168) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 8412670172895966150788) (lf 1004406082002976804) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 136904835915977) (lf 792727003643379754) (lf 136904835915977) (lf 136904835915977)) (lf 3227973)) (node (node (lf 1417261) (lf 9372062969021915398174) (lf 1417261) (lf 1417261)) (node (lf 8781650092016033906830) (lf 8560036922513145774088) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 8523735143) (lf 6936804524210208047140) (lf 8523735143) (lf 8523735143)) (lf 3416479)))) (node (node (node (node (lf 1335429) (lf 116561319460880) (lf 1335429) (lf 1335429)) (node (lf 59927477723149) (lf 8855337967672552390696) (lf 59927477723149) (lf 59927477723149)) (node (lf 1728659) (lf 127552476479496) (lf 1728659) (lf 1728659)) (node (lf 1657386792527921200) (lf 6936804525309719674918) (lf 1657386792527921200) (lf 1657386792527921200))) (node (node (lf 11476885643) (lf 918844288233209928) (lf 11476885643) (lf 11476885643)) (node (lf 1089971177395601554) (lf 1008916279908368456) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 1810635) (lf 9002893890470824935436) (lf 1810635) (lf 1810635)) (node (lf 136905641238713) (lf 127555697705016) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 153937533927432) (lf 900812289282998288) (lf 153937533927432) (lf 153937533927432)) (node (lf 1564855) (lf 9298167936022699835476) (lf 1564855) (lf 1564855)) (node (lf 7047258149) (lf 1062947378527305778) (lf 7047258149) (lf 7047258149)) (lf 3326217)) (node (node (lf 26940786663433) (lf 7379472335485979164702) (lf 26940786663433) (lf 26940786663433)) (node (lf 15638012041) (lf 14966784056) (lf 15638012041) (lf 15638012041)) (node (lf 16846282987) (lf 11946688562) (lf 16846282987) (lf 16846282987)) (lf 3490133))) (node (node (node (lf 2483134469) (lf 918841536971112478) (lf 2483134469) (lf 2483134469)) (node (lf 6936768500368374268044) (lf 9298167911833444024360) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 680007) (lf 1062930885316018188) (lf 680007) (lf 680007)) (node (lf 16577880243) (lf 8707709972986590625834) (lf 16577880243) (lf 16577880243))) (node (node (lf 112161729912964) (lf 1144026466477916236) (lf 112161729912964) (lf 112161729912964)) (node (lf 105015777091751) (lf 1080980471016194132) (lf 105015777091751) (lf 105015777091751)) (node (lf 6241820749) (lf 10738581518) (lf 6241820749) (lf 6241820749)) (node (lf 2072827) (lf 134156257230956) (lf 2072827) (lf 2072827))) (node (node (lf 1302559) (lf 1144008871808172048) (lf 1302559) (lf 1302559)) (node (lf 12685090993) (lf 9372081032898448162936) (lf 12685090993) (lf 12685090993)) (node (lf 1892455) (lf 1098986071150985284) (lf 1892455) (lf 1892455)) (lf 3440925)) (node (node (lf 101716168335525) (lf 1135007172259708958) (lf 101716168335525) (lf 101716168335525)) (node (lf 12249124504285601103884) (lf 720654014831771656) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 139104396091627) (lf 1099008062188847212) (lf 139104396091627) (lf 139104396091627)) (lf 3309923))) (node (node (node (lf 9597689991) (lf 1008913530189774888) (lf 9597689991) (lf 9597689991)) (node (lf 4228210727) (lf 7527172396562072010796) (lf 4228210727) (lf 4228210727)) (node (lf 2023623) (lf 6567779557548658819084) (lf 2023623) (lf 2023623)) (node (lf 139104933028053) (lf 8707691961886615994416) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 26939175854089) (lf 1080987068958376032) (lf 26939175854089) (lf 26939175854089)) (node (lf 136901614297257) (lf 9150512912042392404040) (lf 136901614297257) (lf 136901614297257)) (node (lf 1843423) (lf 127554087452776) (lf 1843423) (lf 1843423)) (lf 139105067245757)) (node (node (lf 319523) (lf 1008918473160097808) (lf 319523) (lf 319523)) (node (lf 97926090784102505085681668) (lf 129756533260396) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 66527500755017) (lf 846766900637040676) (lf 66527500755017) (lf 66527500755017)) (lf 3227943)) (node (node (lf 6789194545579406164104) (lf 8855392005370522796062) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 12322848423038629232654) (lf 828750301493657608) (lf 12322848423038629232654) (lf 12322848423038629232654)) (node (lf 9298240007368016167116) (lf 6789194542823244169252) (lf 9298240007368016167116) (lf 9298240007368016167116)) (lf 3252619))) (node (node (node (lf 4899282953) (lf 113262785380430) (lf 4899282953) (lf 4899282953)) (node (lf 7583703081) (lf 8265096202707324796972) (lf 7583703081) (lf 7583703081)) (node (lf 14564368585) (lf 8781442889593360089100) (lf 14564368585) (lf 14564368585)) (node (lf 16712130743) (lf 9002839868166017318962) (lf 16712130743) (lf 16712130743))) (node (node (lf 14228299908) (lf 1144050657881211000) (lf 14228299908) (lf 14228299908)) (node (lf 1126004373065187498) (lf 8855446073854818779212) (lf 1126004373065187498) (lf 1126004373065187498)) (node (lf 1876163) (lf 792727002838073386) (lf 1876163) (lf 1876163)) (lf 115457101795695841518534718)) (node (node (lf 1026915284114751620) (lf 1117024657037197328) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 13490512007) (lf 1004399485335765034) (lf 13490512007) (lf 13490512007)) (node (lf 136904835899561) (lf 1044928582776586282) (lf 136904835899561) (lf 136904835899561)) (lf 3424585)) (node (node (lf 59926672416811) (lf 7600833269868454576168) (lf 59926672416811) (lf 59926672416811)) (node (lf 15101190345) (lf 6936741458422261956616) (lf 15101190345) (lf 15101190345)) (node (lf 140203907735759) (lf 101166076067876) (lf 140203907735759) (lf 140203907735759)) (lf 3539325)))) (node (node (node (node (lf 1335431) (lf 136347495456784) (lf 1335431) (lf 1335431)) (node (lf 95119232770189) (lf 7822338313941447966760) (lf 95119232770189) (lf 95119232770189)) (node (lf 134704738771141) (lf 6936615359831718608908) (lf 134704738771141) (lf 134704738771141)) (node (lf 16175194345) (lf 101166210285606) (lf 16175194345) (lf 16175194345))) (node (node (lf 1140957189) (lf 1080973874818842696) (lf 1140957189) (lf 1140957189)) (node (lf 4094058533) (lf 954875283403079756) (lf 4094058533) (lf 4094058533)) (node (lf 1826971) (lf 129751768203276) (lf 1826971) (lf 1826971)) (node (lf 1121531563521933496) (lf 134152767569976) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 221195) (lf 1080956277062172688) (lf 221195) (lf 221195)) (node (lf 17114325175) (lf 9372026969911710318676) (lf 17114325175) (lf 17114325175)) (node (lf 7852564549) (lf 882806691967041592) (lf 7852564549) (lf 7852564549)) (lf 3408145)) (node (node (lf 57727112241161) (lf 8264916051025648255006) (lf 57727112241161) (lf 57727112241161)) (node (lf 7181279307) (lf 15839420524) (lf 7181279307) (lf 7181279307)) (node (lf 15772246187) (lf 1098979474886524984) (lf 15772246187) (lf 15772246187)) (lf 3359067))) (node (node (node (lf 10000343173) (lf 1008913529518686238) (lf 10000343173) (lf 10000343173)) (node (lf 8707709974640019669132) (lf 9298275998224501112872) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 974871) (lf 738678309214519308) (lf 974871) (lf 974871)) (node (lf 8121131123) (lf 8707908131370195288106) (lf 8121131123) (lf 8121131123))) (node (node (lf 43432789811215) (lf 1117005970372755534) (lf 43432789811215) (lf 43432789811215)) (node (lf 7010591510958326464662) (lf 1080987068085960800) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 761933) (lf 101164599672846) (lf 761933) (lf 761933)) (lf 2056435)) (node (node (lf 10551960982613777399822) (lf 123157516910608) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 855787295642878112) (lf 1004392886252634124) (lf 855787295642878112) (lf 855787295642878112)) (node (lf 16040927463) (lf 1099005862360285288) (lf 16040927463) (lf 16040927463)) (lf 3359007)) (node (node (lf 128104984289447) (lf 8855337962174994251806) (lf 128104984289447) (lf 128104984289447)) (node (lf 112713566560397) (lf 87970863448072) (lf 112713566560397) (lf 112713566560397)) (node (lf 139104127639725) (lf 6494001601647080685604) (lf 139104127639725) (lf 139104127639725)) (lf 3309929))) (node (node (node (lf 10134610055) (lf 1134999473396146216) (lf 10134610055) (lf 10134610055)) (node (lf 7449600043) (lf 9150485875051465343020) (lf 7449600043) (lf 7449600043)) (node (lf 1777753) (lf 9002749775282748817420) (lf 1777753) (lf 1777753)) (node (lf 1135043461982863588) (lf 8560136023695180660784) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 1225005488064806920) (lf 1117015865977405536) (lf 1225005488064806920) (lf 1225005488064806920)) (node (lf 12685041835) (lf 9371900862525073948744) (lf 12685041835) (lf 12685041835)) (node (lf 1843297) (lf 1310868) (lf 1843297) (lf 1843297)) (lf 139104127525053)) (node (node (lf 1368227) (lf 954876376337989648) (lf 1368227) (lf 1368227)) (node (lf 117111747322053) (lf 122607493185586) (lf 117111747322053) (lf 117111747322053)) (node (lf 62129453998121) (lf 765703206855852070) (lf 62129453998121) (lf 62129453998121)) (lf 3211569)) (node (node (lf 8560118009301034123400) (lf 8855446048566051340318) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 16040714443) (lf 6125057697579801018376) (lf 16040714443) (lf 16040714443)) (node (lf 9298226494919463764140) (lf 8707655926492527198244) (lf 9298226494919463764140) (lf 9298226494919463764140)) (lf 3449251))) (node (node (node (lf 900812293645844612) (lf 123158390030432) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 62125695672337) (lf 9371900847131911159852) (lf 62125695672337) (lf 62125695672337)) (node (lf 16711885001) (lf 8560090967907697573900) (lf 16711885001) (lf 16711885001)) (node (lf 17114783927) (lf 9003074055346641010738) (lf 17114783927) (lf 17114783927))) (node (node (lf 188423) (lf 100066161573904) (lf 188423) (lf 188423)) (node (lf 1126004372394033306) (lf 9372062994310682837068) (lf 1126004372394033306) (lf 1126004372394033306)) (node (lf 1892547) (lf 1062942980480794666) (lf 1892547) (lf 1892547)) (lf 1148553160883421374)) (node (node (lf 127005875298439) (lf 1144050653250650128) (lf 127005875298439) (lf 127005875298439)) (node (lf 57729259970569) (lf 14966669354) (lf 57729259970569) (lf 57729259970569)) (node (lf 9150666052579048063176) (lf 801737501433020464) (lf 9150666052579048063176) (lf 9150666052579048063176)) (lf 3457357)) (node (node (lf 33538124898317) (lf 9150359772062875484200) (lf 33538124898317) (lf 33538124898317)) (node (lf 16174915785) (lf 6936768480020026228744) (lf 16174915785) (lf 16174915785)) (node (lf 1144046262788374734) (lf 103365099356196) (lf 1144046262788374734) (lf 1144046262788374734)) (lf 3441023)))) (node (node (node (node (lf 1597579) (lf 138546787147792) (lf 1597579) (lf 1597579)) (node (lf 130303739125901) (lf 8855364989270316662824) (lf 130303739125901) (lf 130303739125901)) (node (lf 9003002018649834406084) (lf 738671712144752652) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 132507057856689) (lf 6789194546121779052586) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 5167489029) (lf 927853686511222860) (lf 5167489029) (lf 5167489029)) (node (lf 7852236857) (lf 1135019268498227276) (lf 7852236857) (lf 7852236857)) (node (lf 1663131) (lf 1098959682469265422) (lf 1663131) (lf 1663131)) (node (lf 1121530463204868280) (lf 129754989428796) (lf 1121530463204868280) (lf 1121530463204868280))) (node (node (lf 1269907) (lf 100067101212688) (lf 1269907) (lf 1269907)) (node (lf 17114325151) (lf 9150666047623862812768) (lf 17114325151) (lf 17114325151)) (node (lf 15638241477) (lf 12349243448) (lf 15638241477) (lf 15638241477)) (lf 3375385)) (node (node (lf 31338833158153) (lf 9371720695450234617886) (lf 31338833158153) (lf 31338833158153)) (node (lf 15772278987) (lf 666609719791681544) (lf 15772278987) (lf 15772278987)) (node (lf 62129722712141) (lf 12617777212) (lf 62129722712141) (lf 62129722712141)) (lf 3408225))) (node (node (node (lf 11074117765) (lf 1135014319085289502) (lf 11074117765) (lf 11074117765)) (node (lf 3288686607) (lf 918834391085056044) (lf 3288686607) (lf 3288686607)) (node (lf 1777863) (lf 846764700271607820) (lf 1777863) (lf 1777863)) (node (lf 8121131109) (lf 134151828045866) (lf 8121131109) (lf 8121131109))) (node (node (lf 113810124955783) (lf 1080980466318344227) (lf 113810124955783) (lf 113810124955783)) (node (lf 9076653868811560468630) (lf 1117024661198012528) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 16980386013) (lf 134149948997646) (lf 16980386013) (lf 16980386013)) (lf 68727329366077)) (node (node (lf 105014166282383) (lf 139650191573008) (lf 105014166282383) (lf 105014166282383)) (node (lf 104465954111648) (lf 1062972117002059788) (lf 104465954111648) (lf 104465954111648)) (node (lf 16577847527) (lf 15838904428) (lf 16577847527) (lf 16577847527)) (lf 3490079)) (node (node (lf 101716705222821) (lf 7822338308443889827870) (lf 101716705222821) (lf 101716705222821)) (node (lf 15906611405) (lf 846758102933405704) (lf 15906611405) (lf 15906611405)) (node (lf 132507057823917) (lf 91270471270436) (lf 132507057823917) (lf 132507057823917)) (lf 3244397))) (node (node (node (lf 13356032135) (lf 1008900885470511148) (lf 13356032135) (lf 13356032135)) (node (lf 7449403407) (lf 8265060173910305767468) (lf 7449403407) (lf 7449403407)) (node (lf 729173) (lf 6789167508031340363788) (lf 729173) (lf 729173)) (node (lf 1135043461982748884) (lf 103365904662576) (lf 1135043461982748884) (lf 1135043461982748884))) (node (node (lf 10403094675) (lf 1135030264486920288) (lf 10403094675) (lf 10403094675)) (node (lf 16845873323) (lf 9298276015816687157320) (lf 16845873323) (lf 16845873323)) (node (lf 193520556818520) (lf 828752501322219556) (lf 193520556818520) (lf 193520556818520)) (lf 1139548160517701820)) (node (node (lf 3020234789) (lf 1080980466318344208) (lf 3020234789) (lf 3020234789)) (node (lf 8412670172896167502018) (lf 1004396186398179364) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 108807751456828358694338600) (lf 1062940782262845478) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (lf 3350935)) (node (node (lf 10994736873683535806474) (lf 9150666011339979096094) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 16040714383) (lf 90169080578056) (lf 16040714383) (lf 16040714383)) (node (lf 8523751535) (lf 6936777502612443775012) (lf 8523751535) (lf 8523751535)) (lf 3187075))) (node (node (node (lf 2885804043) (lf 131954483052656) (lf 2885804043) (lf 2885804043)) (node (lf 132503030833321) (lf 9371954890327439704108) (lf 132503030833321) (lf 132503030833321)) (node (lf 761883) (lf 6936804511016068513804) (lf 761883) (lf 761883)) (node (lf 66528306077753) (lf 8560136028093227171896) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 12282224791) (lf 954849988058529808) (lf 12282224791) (lf 12282224791)) (node (lf 1024061) (lf 9371900865823608832078) (lf 1024061) (lf 1024061)) (node (lf 1925283) (lf 846773496901500976) (lf 1925283) (lf 1925283)) (lf 3293443)) (node (node (lf 8486322021408760414342) (lf 7379454321087469649950) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 12101532535098123517960) (lf 1004406082808283184) (lf 12101532535098123517960) (lf 12101532535098123517960)) (node (lf 9150666052579047833768) (lf 1062946279820984368) (lf 9150666052579047833768) (lf 9150666052579047833768)) (lf 3440975)) (node (node (lf 26941055082509) (lf 918834390816620584) (lf 26941055082509) (lf 26941055082509)) (node (lf 131955221430472) (lf 6936804508817045258248) (lf 131955221430472) (lf 131955221430472)) (node (lf 62129856946281) (lf 129753378816036) (lf 62129856946281) (lf 62129856946281)) (lf 107212987154448))))) (node (node (node (node (node (lf 1106053) (lf 112155286855696) (lf 1106053) (lf 1106053)) (node (lf 33538124849165) (lf 7527172394363048755240) (lf 33538124849165) (lf 33538124849165)) (node (lf 1745107) (lf 103363220307976) (lf 1745107) (lf 1745107)) (node (lf 13577312605488510992432) (lf 8560081975002093977638) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 10403045515) (lf 138550679928899) (lf 10403045515) (lf 10403045515)) (node (lf 12282388627) (lf 9372062976718496792620) (lf 12282388627) (lf 12282388627)) (node (lf 104576584825608356753915930) (lf 9002857861673805905932) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 13872496542763149099064) (lf 104465953177656) (lf 13872496542763149099064) (lf 13872496542763149099064))) (node (node (lf 153937533648904) (lf 1144001175226662928) (lf 153937533648904) (lf 153937533648904)) (node (lf 16980091053) (lf 9372062995410194464846) (lf 16980091053) (lf 16980091053)) (node (lf 7315726437) (lf 1098975076034707504) (lf 7315726437) (lf 7315726437)) (lf 3211529)) (node (node (lf 22542605918217) (lf 9297915704756752678942) (lf 22542605918217) (lf 22542605918217)) (node (lf 13490495625) (lf 14966734898) (lf 13490495625) (lf 13490495625)) (node (lf 16846266603) (lf 846774597218435122) (lf 16846266603) (lf 16846266603)) (lf 3391829))) (node (node (node (lf 872488965) (lf 100066498166814) (lf 872488965) (lf 872488965)) (node (lf 103915460010125) (lf 9371900844932887904296) (lf 103915460010125) (lf 103915460010125)) (node (lf 729159) (lf 846758103201841164) (lf 729159) (lf 729159)) (node (lf 16577896691) (lf 97867943788586) (lf 16577896691) (lf 16577896691))) (node (node (lf 918828891447050372) (lf 1117004865827602499) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 101717107957927) (lf 1117005969500340302) (lf 101717107957927) (lf 101717107957927)) (node (lf 6510321741) (lf 792721504877281294) (lf 6510321741) (lf 6510321741)) (node (lf 17114833147) (lf 129757942218856) (lf 17114833147) (lf 17114833147))) (node (node (lf 1279072875734843404) (lf 1080958476085461008) (lf 1279072875734843404) (lf 1279072875734843404)) (node (lf 12819308721) (lf 9372081019704308629600) (lf 12819308721) (lf 12819308721)) (node (lf 16443547845) (lf 12617678908) (lf 16443547845) (lf 16443547845)) (lf 3522841)) (node (node (lf 57727649128457) (lf 1008906382693105694) (lf 57727649128457) (lf 57727649128457)) (node (lf 12249052438445024641036) (lf 6789032397843495747592) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 68726792233005) (lf 1099005863165591656) (lf 68726792233005) (lf 68726792233005)) (lf 3539297))) (node (node (node (lf 7231862348606289805445) (lf 900812289282998307) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 4228259855) (lf 1116992774689718316) (lf 4228259855) (lf 4228259855)) (node (lf 1728663) (lf 10738565132) (lf 1728663) (lf 1728663)) (node (lf 136905641320661) (lf 6936804530807277813808) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 113260302033030) (lf 1135023662652096579) (lf 113260302033030) (lf 113260302033030)) (node (lf 8120639529) (lf 1144052856032051324) (lf 8120639529) (lf 8120639529)) (node (lf 778319) (lf 97867273502770) (lf 778319) (lf 778319)) (lf 114852565098911132447113276)) (node (node (lf 15100813471) (lf 1135017065582231568) (lf 15100813471) (lf 15100813471)) (node (lf 1663171) (lf 116011094409276) (lf 1663171) (lf 1663171)) (node (lf 9076870068535266164902) (lf 792723705108496420) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3309861)) (node (node (lf 128104447385737) (lf 9150512888952648220702) (lf 128104447385737) (lf 128104447385737)) (node (lf 130306960629901) (lf 747685508200841224) (lf 130306960629901) (lf 130306960629901)) (node (lf 139104127590573) (lf 8707628904894762926116) (lf 139104127590573) (lf 139104127590573)) (lf 3482023))) (node (node (node (lf 2751602697) (lf 1135014320024813612) (lf 2751602697) (lf 2751602697)) (node (lf 3288702993) (lf 9150512896649229615148) (lf 3288702993) (lf 3288702993)) (node (lf 729161) (lf 6936768482219049484300) (lf 729161) (lf 729161)) (node (lf 16712130803) (lf 134152230699056) (lf 16712130803) (lf 16712130803))) (node (node (lf 14228299922) (lf 1117024662070427760) (lf 14228299922) (lf 14228299922)) (node (lf 16845889707) (lf 9150539935839179931724) (lf 16845889707) (lf 16845889707)) (node (lf 1892581) (lf 792724803814817830) (lf 1892581) (lf 1892581)) (lf 14093884496544902398014)) (node (node (lf 1026915284316102818) (lf 1117015860944044048) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 5302198343) (lf 1062972118612672548) (lf 5302198343) (lf 5302198343)) (node (lf 136904835915945) (lf 828755800662409258) (lf 136904835915945) (lf 136904835915945)) (lf 3293509)) (node (node (lf 26941055131685) (lf 9372080983420424912926) (lf 26941055131685) (lf 26941055131685)) (node (lf 13893214409) (lf 91268592222216) (lf 13893214409) (lf 13893214409)) (node (lf 8523735119) (lf 8560118002699601379364) (lf 8523735119) (lf 8523735119)) (lf 3441021)))) (node (node (node (node (lf 1597573) (lf 123158389325840) (lf 1597573) (lf 1597573)) (node (lf 97318390292645) (lf 9150485872852442087464) (lf 97318390292645) (lf 97318390292645)) (node (lf 1744981) (lf 129751499767816) (lf 1744981) (lf 1744981)) (node (lf 132507192107241) (lf 7010591501604692099110) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 13624500363) (lf 927851487487967304) (lf 13624500363) (lf 13624500363)) (node (lf 4094107699) (lf 1080973873946427464) (lf 4094107699) (lf 4094107699)) (node (lf 2056413) (lf 107761535320076) (lf 2056413) (lf 2056413)) (node (lf 136905641107641) (lf 9003074058645175894072) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 1269787) (lf 918826688060915728) (lf 1269787) (lf 1269787)) (node (lf 1564831) (lf 9371954912317672259668) (lf 1564831) (lf 1564831)) (node (lf 7852630117) (lf 1098976175546335282) (lf 7852630117) (lf 7852630117)) (lf 3195149)) (node (node (lf 57727649128487) (lf 7527046288075924013086) (lf 57727649128487) (lf 57727649128487)) (node (lf 8560262138234951729288) (lf 14161510460) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 16040943819) (lf 846777895753318456) (lf 16040943819) (lf 16040943819)) (lf 3539285))) (node (node (node (lf 4630618117) (lf 927848736225869854) (lf 4630618117) (lf 4630618117)) (node (lf 8707709976289488486564) (lf 9371954888128416448552) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 778263) (lf 1071938084570775564) (lf 778263) (lf 778263)) (node (lf 16846315699) (lf 103365502009386) (lf 16846315699) (lf 16846315699))) (node (node (lf 1171471) (lf 1144026468625399884) (lf 1171471) (lf 1171471)) (node (lf 101717107859607) (lf 1117009268035223636) (lf 101717107859607) (lf 101717107859607)) (node (lf 8389369941) (lf 93468018163726) (lf 8389369941) (lf 8389369941)) (node (lf 17114816755) (lf 134156391448686) (lf 17114816755) (lf 17114816755))) (node (node (lf 34636696870935) (lf 109963377180688) (lf 34636696870935) (lf 34636696870935)) (node (lf 12685090977) (lf 122605479723016) (lf 12685090977) (lf 12685090977)) (node (lf 7449944167) (lf 13154549828) (lf 7449944167) (lf 7449944167)) (lf 3473693)) (node (node (lf 92919941079177) (lf 1144014371514466334) (lf 92919941079177) (lf 92919941079177)) (node (lf 13758980293) (lf 6936615357632695353352) (lf 13758980293) (lf 13758980293)) (node (lf 132507057873101) (lf 15839002732) (lf 132507057873101) (lf 132507057873101)) (lf 3342691))) (node (node (node (lf 10134560903) (lf 1080956280485314600) (lf 10134560903) (lf 10134560903)) (node (lf 2886000655) (lf 7822320301741961707564) (lf 2886000655) (lf 2886000655)) (node (lf 1630359) (lf 6789140486433576091660) (lf 1630359) (lf 1630359)) (node (lf 136905641205973) (lf 9002839867066505691184) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 26939175837705) (lf 1117015860944044067) (lf 26939175837705) (lf 26939175837705)) (node (lf 16711622825) (lf 8855392028460266979400) (lf 16711622825) (lf 16711622825)) (node (lf 1827023) (lf 129753110708332) (lf 1827023) (lf 1827023)) (lf 139104664527069)) (node (node (lf 352291) (lf 1117004865827602448) (lf 352291) (lf 352291)) (node (lf 97926681079912863791333380) (lf 129757338566764) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 66528037642341) (lf 1062939682751217700) (lf 66528037642341) (lf 66528037642341)) (lf 3162411)) (node (node (lf 8560118009301034123428) (lf 9150539910550412492830) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 12322920488879339945998) (lf 846764700003172360) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 9298240007368016167084) (lf 6936768495413189017636) (lf 9298240007368016167084) (lf 9298240007368016167084)) (lf 3375481))) (node (node (node (lf 79791760605864921497911300) (lf 116560447045667) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 7583703057) (lf 8855392013067104190508) (lf 7583703057) (lf 7583703057)) (node (lf 16711885013) (lf 9002803818478277361676) (lf 16711885013) (lf 16711885013)) (node (lf 17114783987) (lf 101167015591986) (lf 17114783987) (lf 17114783987))) (node (node (lf 1237015) (lf 1144052856904466556) (lf 1237015) (lf 1237015)) (node (lf 1126004373065187482) (lf 9150593979034708475980) (lf 1126004373065187482) (lf 1126004373065187482)) (node (lf 1876131) (lf 846770198366617642) (lf 1876131) (lf 1876131)) (lf 1148555360443678942)) (node (node (lf 1368103) (lf 1135039055815114768) (lf 1368103) (lf 1368103)) (node (lf 15503843527) (lf 1004406082405629994) (lf 15503843527) (lf 15503843527)) (node (lf 136905372803273) (lf 1062942981286101034) (lf 136905372803273) (lf 136905372803273)) (lf 3457353)) (node (node (lf 33538124898341) (lf 7822194198753371848744) (lf 33538124898341) (lf 33538124898341)) (node (lf 16174932169) (lf 7010528434717234380808) (lf 16174932169) (lf 16174932169)) (node (lf 9372026984762366017742) (lf 8560136017098110894116) (lf 9372026984762366017742) (lf 9372026984762366017742)) (lf 3359103)))) (node (node (node (node (lf 1597575) (lf 136352529055760) (lf 1597575) (lf 1597575)) (node (lf 130303739125925) (lf 9150503887250951602216) (lf 130303739125925) (lf 130303739125925)) (node (lf 134704738771093) (lf 8781289767206029213708) (lf 134704738771093) (lf 134704738771093)) (node (lf 132507192074417) (lf 103365233573926) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 3020038157) (lf 1117002671837872200) (lf 3020038157) (lf 3020038157)) (node (lf 7852236851) (lf 1008918478931624012) (lf 7852236851) (lf 7852236851)) (node (lf 2056403) (lf 130851279847436) (lf 2056403) (lf 2056403)) (node (lf 1121531563521802424) (lf 104466221613116) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 10671579283) (lf 1116985074618007568) (lf 10671579283) (lf 10671579283)) (node (lf 17114325151) (lf 9298276022413756923988) (lf 17114325151) (lf 17114325151)) (node (lf 6778560549) (lf 1062950677062189112) (lf 6778560549) (lf 6778560549)) (lf 3457297)) (node (node (lf 31339370061861) (lf 8855211861385427648542) (lf 31339370061861) (lf 31339370061861)) (node (lf 13893214411) (lf 15839518828) (lf 13893214411) (lf 13893214411)) (node (lf 9224444023324234301610) (lf 12349341752) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3391835))) (node (node (node (lf 11074084997) (lf 1080971123556745246) (lf 11074084997) (lf 11074084997)) (node (lf 8707709976289488437388) (lf 9372062974519473537064) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 103367511432038938879508502) (lf 747685508469276684) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 8389566579) (lf 9003074050948594499626) (lf 8389566579) (lf 8389566579))) (node (node (lf 5301739535) (lf 1135020368882270286) (lf 5301739535) (lf 5301739535)) (node (lf 9076653869361651925158) (lf 1117015865104990304) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1024093) (lf 103363622961166) (lf 1024093) (lf 1024093)) (lf 2056427)) (node (node (lf 10551960982613777367054) (lf 131953610063888) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 104466222612656) (lf 1004396184787566604) (lf 104466222612656) (lf 104466222612656)) (node (lf 16577798375) (lf 15570468968) (lf 16577798375) (lf 16577798375)) (lf 3408159)) (node (node (lf 101716168335497) (lf 9150485867354883948574) (lf 101716168335497) (lf 101716168335497)) (node (lf 130305886871693) (lf 765693309640589320) (lf 130305886871693) (lf 130305886871693)) (node (lf 130307900154029) (lf 6789149506826970382372) (lf 130307900154029) (lf 130307900154029)) (lf 3342697))) (node (node (node (lf 11208351879) (lf 918841537910636588) (lf 11208351879) (lf 11208351879)) (node (lf 7449436175) (lf 9298059827641410191404) (lf 7449436175) (lf 7449436175)) (node (lf 6510288981) (lf 90169349013516) (lf 6510288981) (lf 6510288981)) (node (lf 1135043461982863572) (lf 8707709976285125509168) (lf 1135043461982863572) (lf 1135043461982863572))) (node (node (lf 1225005488064790536) (lf 1135030259721961507) (lf 1225005488064790536) (lf 1225005488064790536)) (node (lf 12685041819) (lf 9150593976835685220424) (lf 12685041819) (lf 12685041819)) (node (lf 1585320401457348696) (lf 765702106538917924) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 1139548161054703836)) (node (node (lf 1400995) (lf 1117005965339246608) (lf 1400995) (lf 1400995)) (node (lf 125908377215173) (lf 122607895838776) (lf 125908377215173) (lf 125908377215173)) (node (lf 66527500509225) (lf 792724804620124198) (lf 66527500509225) (lf 66527500509225)) (lf 3244337)) (node (node (lf 8560118009301034107016) (lf 9150593953745941037086) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 13893197967) (lf 6493992579054663139336) (lf 13893197967) (lf 13893197967)) (node (lf 9298240007367613317292) (lf 9002803831672416895012) (lf 9298240007367613317292) (lf 9298240007367613317292)) (lf 3473785))) (node (node (node (lf 109962438189190) (lf 131953610063907) (lf 109962438189190) (lf 109962438189190)) (node (lf 62125695639569) (lf 8855446056262632734764) (lf 62125695639569) (lf 62125695639569)) (node (lf 761939) (lf 8707664920497642422284) (lf 761939) (lf 761939)) (node (lf 16577781943) (lf 129754318340146) (lf 16577781943) (lf 16577781943))) (node (node (lf 10671546515) (lf 900806791724777488) (lf 10671546515) (lf 10671546515)) (node (lf 1548349) (lf 8855392031758801862734) (lf 1548349) (lf 1548349)) (node (lf 1892515) (lf 11409719338) (lf 1892515) (lf 1892515)) (lf 9408965512754617893054)) (node (node (lf 819747502366670982) (lf 1144052852273938448) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 12101460469257547055112) (lf 1004400585250062384) (lf 12101460469257547055112) (lf 12101460469257547055112)) (node (lf 9150666052579048063144) (lf 828759099197292592) (lf 9150666052579048063144) (lf 9150666052579048063144)) (lf 3490125)) (node (node (lf 59927477723179) (lf 9297933724652820332584) (lf 59927477723179) (lf 59927477723179)) (node (lf 16175079629) (lf 7010555456314998652936) (lf 16175079629) (lf 16175079629)) (node (lf 1144046262788341966) (lf 104464611000356) (lf 1144046262788341966) (lf 1144046262788341966)) (lf 3473791)))) (node (node (node (node (lf 1335443) (lf 138551552344080) (lf 1335443) (lf 1335443)) (node (lf 103915728511141) (lf 9298086847040151207976) (lf 103915728511141) (lf 103915728511141)) (node (lf 8117540287063797563540) (lf 765693309909024780) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 16175177905) (lf 6936768498711723900970) (lf 16175177905) (lf 16175177905))) (node (node (lf 5167751181) (lf 954875284275494988) (lf 5167751181) (lf 5167751181)) (node (lf 7852204069) (lf 1144026467752984652) (lf 7852204069) (lf 7852204069)) (node (lf 2056347) (lf 9933275150) (lf 2056347) (lf 2056347)) (node (lf 2056315) (lf 130854501072956) (lf 2056315) (lf 2056315))) (node (node (lf 1269899) (lf 900814488306286608) (lf 1269899) (lf 1269899)) (node (lf 140200551833759) (lf 9298240000213807661152) (lf 140200551833759) (lf 140200551833759)) (node (lf 15638241445) (lf 855787293226025020) (lf 15638241445) (lf 15638241445)) (lf 3408153)) (node (node (lf 57728185999397) (lf 900819991636017182) (lf 57728185999397) (lf 57728185999397)) (node (lf 8634004080183119200394) (lf 720652915320127496) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 68726792478797) (lf 12751994942) (lf 68726792478797) (lf 68726792478797)) (lf 3440993))) (node (node (node (lf 13221601413) (lf 1144021518340046878) (lf 13221601413) (lf 13221601413)) (node (lf 7449485355) (lf 927841590339813420) (lf 7449485355) (lf 7449485355)) (node (lf 2023641) (lf 855771899526365196) (lf 2023641) (lf 2023641)) (node (lf 8121131093) (lf 6789203556619568693296) (lf 8121131093) (lf 8121131093))) (node (node (lf 86871016292486) (lf 1080980466318344259) (lf 86871016292486) (lf 86871016292486)) (node (lf 1515577) (lf 1135039059707527280) (lf 1515577) (lf 1515577)) (node (lf 14832804045) (lf 90170692108324) (lf 14832804045) (lf 14832804045)) (lf 14020088513050675347548)) (node (node (lf 8191210140627843104918) (lf 918844280247222288) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 103366442483872) (lf 14161117196) (lf 103366442483872) (lf 103366442483872)) (node (lf 16040911047) (lf 15973122158) (lf 16040911047) (lf 16040911047)) (lf 3522847)) (node (node (lf 97318121808009) (lf 9150503881753393463326) (lf 97318121808009) (lf 97318121808009)) (node (lf 14832738445) (lf 1062930885047582728) (lf 14832738445) (lf 14832738445)) (node (lf 139104396091597) (lf 6494019616045590200356) (lf 139104396091597) (lf 139104396091597)) (lf 3342701))) (node (node (node (lf 1122313) (lf 1008913530458210348) (lf 1122313) (lf 1122313)) (node (lf 7449600015) (lf 8855355984270085161004) (lf 7449600015) (lf 7449600015)) (node (lf 6510288969) (lf 6936741460621285212172) (lf 6510288969) (lf 6510288969)) (node (lf 2023543) (lf 104465416306736) (lf 2023543) (lf 2023543))) (node (node (lf 12013707411) (lf 1144037461594194016) (lf 12013707411) (lf 12013707411)) (node (lf 12819259563) (lf 9372062992111659581512) (lf 12819259563) (lf 12819259563)) (node (lf 15101304993) (lf 846766899831734308) (lf 15101304993) (lf 15101304993)) (lf 9335178535360133824700)) (node (node (lf 88255274378863047984037892) (lf 1117009263874179088) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 7822338331541218279556) (lf 950356289404665892) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 108807751488355205487591464) (lf 1071947981517602854) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (lf 3547567)) (node (node (lf 11611234443) (lf 9298239963929923944478) (lf 11611234443) (lf 11611234443)) (node (lf 113813078204559) (lf 6272640657369000624136) (lf 113813078204559) (lf 113813078204559)) (node (lf 7584211023) (lf 8707664933691781955620) (lf 7584211023) (lf 7584211023)) (lf 3219847))) (node (node (node (lf 9597722763) (lf 136351656992888) (lf 9597722763) (lf 9597722763)) (node (lf 16174686381) (lf 9150666019036560490540) (lf 16174686381) (lf 16174686381)) (node (lf 680011) (lf 8707691942095406694412) (lf 680011) (lf 680011)) (node (lf 13872496543863466164312) (lf 8707709980683172020280) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 12282159239) (lf 1008893184392282128) (lf 12282159239) (lf 12282159239)) (node (lf 8389107757) (lf 9150593980134220103758) (lf 8389107757) (lf 8389107757)) (node (lf 1990851) (lf 882802293920530480) (lf 1990851) (lf 1990851)) (lf 3326211)) (node (node (lf 1035927981061849222) (lf 7822176178857304195102) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 128106595147973) (lf 14161412144) (lf 128106595147973) (lf 128106595147973)) (node (lf 9150666052578913616040) (lf 1071953479075741744) (lf 9150666052578913616040) (lf 9150666052578913616040)) (lf 3457359)) (node (node (lf 59926672416805) (lf 1008906383364194344) (lf 59926672416805) (lf 59926672416805)) (node (lf 131956429406412) (lf 8560117987306438590472) (lf 131956429406412) (lf 131956429406412)) (node (lf 62129856946225) (lf 134151425392676) (lf 62129856946225) (lf 62129856946225)) (lf 107213658325008))))) (node (node (node (node (node (lf 1138821) (lf 112163272884240) (lf 1138821) (lf 1138821)) (node (lf 59927477723173) (lf 7822320299542938452008) (lf 59927477723173) (lf 59927477723173)) (node (lf 1728707) (lf 104462731952136) (lf 1728707) (lf 1728707)) (node (lf 1657386792662171696) (lf 96768163708966) (lf 1657386792662171696) (lf 1657386792662171696))) (node (node (lf 11476787339) (lf 138551552819324) (lf 11476787339) (lf 11476787339)) (node (lf 16308953267) (lf 9372080991117006307372) (lf 16308953267) (lf 16308953267)) (node (lf 1827037) (lf 103363488743436) (lf 1827037) (lf 1827037)) (node (lf 136905775554745) (lf 8707746009480191049784) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 153937533927446) (lf 774711497837576208) (lf 153937533927446) (lf 153937533927446)) (node (lf 1564735) (lf 8855446078252865290324) (lf 1564735) (lf 1564735)) (node (lf 7852597349) (lf 11812372528) (lf 7852597349) (lf 7852597349)) (lf 3227913)) (node (node (lf 57727112241189) (lf 9371702681051725103134) (lf 57727112241189) (lf 57727112241189)) (node (lf 128107668906181) (lf 1062972119954849848) (lf 128107668906181) (lf 128107668906181)) (node (lf 15906726091) (lf 1044932980823097394) (lf 15906726091) (lf 15906726091)) (lf 3424597))) (node (node (node (lf 2483101701) (lf 107214598815774) (lf 2483101701) (lf 2483101701)) (node (lf 130304812884133) (lf 8855446054063609479208) (lf 130304812884133) (lf 130304812884133)) (node (lf 974937) (lf 882786900220870668) (lf 974937) (lf 974937)) (node (lf 16846332147) (lf 8707691958588081111082) (lf 16846332147) (lf 16846332147))) (node (node (lf 112161729912970) (lf 1117004870861127756) (lf 112161729912970) (lf 112161729912970)) (node (lf 101717107957911) (lf 1135020368009855054) (lf 101717107957911) (lf 101717107957911)) (node (lf 8389402717) (lf 828750301896310798) (lf 8389402717) (lf 8389402717)) (node (lf 16980599027) (lf 134155988795496) (lf 16980599027) (lf 16980599027))) (node (node (lf 1279072875734843404) (lf 1116987273641295888) (lf 1279072875734843404) (lf 1279072875734843404)) (node (lf 12819308705) (lf 9298276037806919712880) (lf 12819308705) (lf 12819308705)) (node (lf 16443547813) (lf 12751896638) (lf 16443547813) (lf 16443547813)) (lf 3375389)) (node (node (lf 57728185999369) (lf 1080963976731164702) (lf 57728185999369) (lf 57728185999369)) (node (lf 12249124504285601153036) (lf 6936606350433440595976) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 110016382146554406048989228) (lf 15570567272) (lf 110016382146554406048989228) (lf 110016382146554406048989228)) (lf 3162467))) (node (node (node (lf 1006706695) (lf 900812289283219496) (lf 1006706695) (lf 1006706695)) (node (lf 7449600049) (lf 1135007173199233068) (lf 7449600049) (lf 7449600049)) (node (lf 1827015) (lf 6272631652368769122316) (lf 1827015) (lf 1827015)) (node (lf 139104664576213) (lf 7231952435987167510576) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 9346855575561) (lf 1135023667417153620) (lf 9346855575561) (lf 9346855575561)) (node (lf 12416639145) (lf 7822338331533634011208) (lf 12416639145) (lf 12416639145)) (node (lf 1040479) (lf 101165808386104) (lf 1040479) (lf 1040479)) (lf 14020088509751603462204)) (node (node (lf 15033704606) (lf 927853678659469328) (lf 15033704606) (lf 15033704606)) (node (lf 1613893) (lf 122608701046852) (lf 1613893) (lf 1613893)) (node (lf 1908841) (lf 801730904363253796) (lf 1908841) (lf 1908841)) (lf 3326245)) (node (node (lf 128105521225897) (lf 9298086841542593069086) (lf 128105521225897) (lf 128105521225897)) (node (lf 8707854107422429315212) (lf 765699906710355976) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 130307497500845) (lf 93469494558756) (lf 130307497500845) (lf 130307497500845)) (lf 3506545))) (node (node (node (lf 4899086345) (lf 109964250497096) (lf 4899086345) (lf 4899086345)) (node (lf 7583703085) (lf 9298086849239174463532) (lf 7583703085) (lf 7583703085)) (node (lf 991321) (lf 7010555458514021908492) (lf 991321) (lf 991321)) (node (lf 17114800375) (lf 6936804531906789441586) (lf 17114800375) (lf 17114800375))) (node (node (lf 116558232961156) (lf 1135039060579942512) (lf 116558232961156) (lf 116558232961156)) (node (lf 16845791403) (lf 9298113888429124780108) (lf 16845791403) (lf 16845791403)) (node (lf 1925349) (lf 1044926382948024358) (lf 1925349) (lf 1925349)) (lf 14093884496544365527102)) (node (node (lf 8412490009117514285188) (lf 1135030259721961488) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 13893181639) (lf 14161313828) (lf 13893181639) (lf 13893181639)) (node (lf 136905372803301) (lf 846770199171924010) (lf 136905372803301) (lf 136905372803301)) (lf 3342661)) (node (node (lf 33538393350187) (lf 819749701456068648) (lf 33538393350187) (lf 33538393350187)) (node (lf 15101190349) (lf 6494019600652427411464) (lf 15101190349) (lf 15101190349)) (node (lf 140203907735787) (lf 8707691955289546227748) (lf 140203907735787) (lf 140203907735787)) (lf 3473789)))) (node (node (node (node (lf 1138823) (lf 131954482479120) (lf 1138823) (lf 1138823)) (node (lf 97318390292621) (lf 9298059825442386935848) (lf 97318390292621) (lf 97318390292621)) (node (lf 12544200349672429731908) (lf 130851011411976) (lf 12544200349672429731908) (lf 12544200349672429731908)) (node (lf 16175194349) (lf 8560118003799113007142) (lf 16175194349) (lf 16175194349))) (node (node (lf 1155085) (lf 954873085252239432) (lf 1155085) (lf 1155085)) (node (lf 3825623077) (lf 1117002670965456968) (lf 3825623077) (lf 3825623077)) (node (lf 1810587) (lf 127552744914956) (lf 1810587) (lf 1810587)) (node (lf 136904835801273) (lf 129754720993336) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 253979) (lf 927833887449874448) (lf 253979) (lf 253979)) (node (lf 2089151) (lf 9150666041026793046100) (lf 2089151) (lf 2089151)) (node (lf 7315693637) (lf 11946590258) (lf 7315693637) (lf 7315693637)) (lf 3293453)) (node (node (lf 31338833174537) (lf 7600833264370896437278) (lf 31338833174537) (lf 31338833174537)) (node (lf 1663051) (lf 14966816828) (lf 1663051) (lf 1663051)) (node (lf 16040943787) (lf 1044936279357980728) (lf 16040943787) (lf 16040943787)) (lf 3359063))) (node (node (node (lf 4630814725) (lf 954870333990141982) (lf 4630814725) (lf 4630814725)) (node (lf 8707655931444491223180) (lf 9150666016837537234984) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 974919) (lf 1098959682335047692) (lf 974919) (lf 974919)) (node (lf 9224480056519836713138) (lf 104465013653546) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 1140973575) (lf 954876383787122766) (lf 1140973575) (lf 1140973575)) (node (lf 135802102669479) (lf 1135023666544738388) (lf 135802102669479) (lf 135802102669479)) (node (lf 761941) (lf 6936768483318561112078) (lf 761941) (lf 761941)) (lf 17114816747)) (node (node (lf 10551960965571011592206) (lf 112162400469008) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 12685025441) (lf 14161084424) (lf 12685025441) (lf 12685025441)) (node (lf 7047274535) (lf 1062977065341255784) (lf 7047274535) (lf 7047274535)) (lf 3490077)) (node (node (lf 128104447402149) (lf 7527172388865490616350) (lf 128104447402149) (lf 128104447402149)) (node (lf 15906480331) (lf 8781289765007005958152) (lf 15906480331) (lf 15906480331)) (node (lf 132507057873069) (lf 15973220462) (lf 132507057873069) (lf 132507057873069)) (lf 3178857))) (node (node (node (lf 11208302727) (lf 1080971124227833896) (lf 11208302727) (lf 11208302727)) (node (lf 7449436199) (lf 8265042159511796252716) (lf 7449436199) (lf 7449436199)) (node (lf 2023575) (lf 6936714439023520940044) (lf 2023575) (lf 2023575)) (node (lf 139104664461525) (lf 101166881374256) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 1224988445433233416) (lf 1117015863829921888) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 136351858475176) (lf 9150539933640156676168) (lf 136351858475176) (lf 136351858475176)) (node (lf 2089183) (lf 130852622336110) (lf 2089183) (lf 2089183)) (lf 139104664527037)) (node (node (lf 417827) (lf 1135019264605519888) (lf 417827) (lf 417827)) (node (lf 97926681115941660810297348) (lf 122606553661476) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 66528037642313) (lf 1098968479770247204) (lf 66528037642313) (lf 66528037642313)) (lf 3326251)) (node (node (lf 8560081976655523119240) (lf 9298113863140357341214) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 12322920488879339913230) (lf 1071944681372106760) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 8855504637150434525356) (lf 7010555471708161441828) (lf 8855504637150434525356) (lf 8855504637150434525356)) (lf 3408249))) (node (node (node (lf 92368171745412) (lf 116560447045699) (lf 92368171745412) (lf 92368171745412)) (node (lf 26941055115281) (lf 9150539918246993887276) (lf 26941055115281) (lf 26941055115281)) (node (lf 15101272265) (lf 96766418878476) (lf 15101272265) (lf 15101272265)) (node (lf 16577880247) (lf 9002857882564526833714) (lf 16577880247) (lf 16577880247))) (node (node (lf 188435) (lf 756691601501437968) (lf 188435) (lf 188435)) (node (lf 1126004373065121946) (lf 9298167931624653324364) (lf 1126004373065121946) (lf 1126004373065121946)) (node (lf 1925351) (lf 882798995385647146) (lf 1925351) (lf 1925351)) (lf 1148555360443547838)) (node (node (lf 10847144904496058220550) (lf 1144046255204073488) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 8486430125394151096454) (lf 1062972119015325738) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 136905372803241) (lf 1098971778305130538) (lf 136905372803241) (lf 136905372803241)) (lf 3375437)) (node (node (lf 24741897609229) (lf 8264916056523206393896) (lf 24741897609229) (lf 24741897609229)) (node (lf 16175079631) (lf 8707628889501600137224) (lf 16175079631) (lf 16175079631)) (node (lf 1144046262788374758) (lf 8707709969688055742500) (lf 1144046262788374758) (lf 1144046262788374758)) (lf 3383707)))) (node (node (node (node (lf 1204363) (lf 138546786885648) (lf 1204363) (lf 1204363)) (node (lf 103915460059277) (lf 9298077839840896450600) (lf 103915460059277) (lf 103915460059277)) (node (lf 134705007206549) (lf 78074720927756) (lf 134705007206549) (lf 134705007206549)) (node (lf 16175194289) (lf 129753513033766) (lf 16175194289) (lf 16175194289))) (node (node (lf 5167521805) (lf 1135017070347386952) (lf 5167521805) (lf 5167521805)) (node (lf 7852154917) (lf 1080976072969683020) (lf 7852154917) (lf 7852154917)) (node (lf 1728667) (lf 134149814779916) (lf 1728667) (lf 1728667)) (node (lf 9187586568371679461560) (lf 107764756545596) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 10671579275) (lf 1134999473395925008) (lf 10671579275) (lf 10671579275)) (node (lf 12819292319) (lf 9372062998708729348180) (lf 12819292319) (lf 12819292319)) (node (lf 15906709733) (lf 1071957876316946488) (lf 15906709733) (lf 15906709733)) (lf 3490065)) (node (node (lf 26940786647049) (lf 9150359766565317345310) (lf 26940786647049) (lf 26940786647049)) (node (lf 15772262603) (lf 16376291444) (lf 15772262603) (lf 15772262603)) (node (lf 1941613) (lf 1062952876890751036) (lf 1941613) (lf 1941613)) (lf 3318163))) (node (node (node (lf 13221568645) (lf 1116999920575774750) (lf 13221568645) (lf 13221568645)) (node (lf 3288686631) (lf 9372080988917983051816) (lf 3288686631) (lf 3288686631)) (node (lf 1777875) (lf 765699906978791436) (lf 1777875) (lf 1777875)) (node (lf 68727597867093) (lf 129753781469226) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 5301854223) (lf 1144027568137027662) (lf 5301854223) (lf 5301854223)) (node (lf 9076653869361651925142) (lf 1135030263614505056) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 15101305045) (lf 104463134605326) (lf 15101305045) (lf 15101305045)) (lf 2072701)) (node (node (lf 88521357615247) (lf 136351656640528) (lf 88521357615247) (lf 88521357615247)) (node (lf 104466222612640) (lf 1004399483322499084) (lf 104466222612640) (lf 104466222612640)) (node (lf 15638257863) (lf 1071986463619268716) (lf 15638257863) (lf 15638257863)) (lf 3440927)) (node (node (lf 128105521160359) (lf 9298059819944828796958) (lf 128105521160359) (lf 128105521160359)) (node (lf 15906480325) (lf 792714907404861448) (lf 15906480325) (lf 15906480325)) (node (lf 139104396091621) (lf 7010510435711887654948) (lf 139104396091621) (lf 139104396091621)) (lf 3178861))) (node (node (node (lf 13355835527) (lf 954857684640038947) (lf 13355835527) (lf 13355835527)) (node (lf 4228177935) (lf 9371846803936382615596) (lf 4228177935) (lf 4228177935)) (node (lf 5973385289) (lf 6494001588452941152268) (lf 5973385289) (lf 5973385289)) (node (lf 1117027414004498644) (lf 8781496952580097933360) (lf 1117027414004498644) (lf 1117027414004498644))) (node (node (lf 1204243) (lf 1135030262339436640) (lf 1204243) (lf 1204243)) (node (lf 16845873331) (lf 9298167929425630068808) (lf 16845873331) (lf 16845873331)) (node (lf 1585320401457348696) (lf 792723704303190052) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 1139548161054703804)) (node (node (lf 1466531) (lf 1135020364117164048) (lf 1466531) (lf 1466531)) (node (lf 125908377247941) (lf 1728672) (lf 125908377247941) (lf 125908377247941)) (node (lf 108807751488355205487820840) (lf 801732003874881574) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (lf 3391797)) (node (node (lf 1400875) (lf 9298167906335885885470) (lf 1400875) (lf 1400875)) (node (lf 16040714439) (lf 6936714436824497684488) (lf 16040714439) (lf 16040714439)) (node (lf 1957999) (lf 96768029491236) (lf 1957999) (lf 1957999)) (lf 3506553))) (node (node (node (lf 109962438189188) (lf 131953610481776) (lf 109962438189188) (lf 109962438189188)) (node (lf 11216124826914660876304) (lf 9150593961442522431532) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 761931) (lf 9002812825677532119052) (lf 761931) (lf 761931)) (node (lf 9372063017957968363702) (lf 134152364916786) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 12282159251) (lf 918821190502694928) (lf 12282159251) (lf 12282159251)) (node (lf 499757) (lf 9150539936938691559502) (lf 499757) (lf 499757)) (node (lf 1990891) (lf 801737500627714096) (lf 1990891) (lf 1990891)) (lf 3162371)) (node (node (lf 1035927981128999074) (lf 6346436652957855711262) (lf 1035927981128999074) (lf 1035927981128999074)) (node (lf 99135754527523827993837576) (lf 1004403883784994864) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 8855486620552901755048) (lf 846773497706807344) (lf 8855486620552901755048) (lf 8855486620552901755048)) (lf 3359055)) (node (node (lf 59926403964941) (lf 9371720700947792756776) (lf 59926403964941) (lf 59926403964941)) (node (lf 16175079625) (lf 8560081958509419560968) (lf 16175079625) (lf 16175079625)) (node (lf 1144045712696983758) (lf 127554355527716) (lf 1144045712696983758) (lf 1144045712696983758)) (lf 3506559)))) (node (node (node (node (lf 1597587) (lf 139651063988240) (lf 1597587) (lf 1597587)) (node (lf 97318390243469) (lf 8265096200508301541416) (lf 97318390243469) (lf 97318390243469)) (node (lf 9003002018649834406036) (lf 792714907673296908) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 16175145137) (lf 8707655929791062081578) (lf 16175145137) (lf 16175145137))) (node (node (lf 81000834017446539126980612) (lf 1008918479804039244) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 7852236837) (lf 954876382914707534) (lf 7852236837) (lf 7852236837)) (node (lf 9224371956932425629850) (lf 738678309348737038) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 8523849851) (lf 134153036005436) (lf 8523849851) (lf 8523849851))) (node (node (lf 156134677889036) (lf 918828887084204048) (lf 156134677889036) (lf 156134677889036)) (node (lf 12819341497) (lf 9372026976508780085344) (lf 12819341497) (lf 12819341497)) (node (lf 16443613413) (lf 1062952876085444668) (lf 16443613413) (lf 16443613413)) (lf 3424537)) (node (node (lf 57727112224777) (lf 918834390145531934) (lf 57727112224777) (lf 57727112224777)) (node (lf 1679437) (lf 6051162634893771505672) (lf 1679437) (lf 1679437)) (node (lf 68727060930637) (lf 1062957274937262148) (lf 68727060930637) (lf 68727060930637)) (lf 3473761))) (node (node (node (lf 11074183301) (lf 774711505823563816) (lf 11074183301) (lf 11074183301)) (node (lf 4228259879) (lf 954863188104085548) (lf 4228259879) (lf 4228259879)) (node (lf 1777815) (lf 1044923083876270092) (lf 1777815) (lf 1777815)) (node (lf 8389566565) (lf 8707664940288851722288) (lf 8389566565) (lf 8389566565))) (node (node (lf 927828394254614662) (lf 1080980471888609364) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 466985) (lf 1144046258962284656) (lf 466985) (lf 466985)) (node (lf 16980353237) (lf 91270203736102) (lf 16980353237) (lf 16980353237)) (lf 14020088513050675347516)) (node (node (lf 8191210140627843104910) (lf 954873077803057168) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 565315) (lf 14966423564) (lf 565315) (lf 565315)) (node (lf 16040911015) (lf 16375775348) (lf 16040911015) (lf 16040911015)) (lf 3178789)) (node (node (lf 128104984289445) (lf 9298077834343338311710) (lf 128104984289445) (lf 128104984289445)) (node (lf 15906480269) (lf 1071938084302340104) (lf 15906480269) (lf 15906480269)) (node (lf 139104396091565) (lf 6567806592340562624548) (lf 139104396091565) (lf 139104396091565)) (lf 3375473))) (node (node (node (lf 1140924423) (lf 1080971124496269356) (lf 1140924423) (lf 1140924423)) (node (lf 11142328842870677880846) (lf 9150503889449974857772) (lf 11142328842870677880846) (lf 11142328842870677880846)) (node (lf 8120967257) (lf 8707628891700623392780) (lf 8120967257) (lf 8120967257)) (node (lf 8523817079) (lf 127555160834096) (lf 8523817079) (lf 8523817079))) (node (node (lf 12013723795) (lf 1144037463741677664) (lf 12013723795) (lf 12013723795)) (node (lf 12819259547) (lf 7822347340931912024140) (lf 12819259547) (lf 12819259547)) (node (lf 1013431976714764448) (lf 1062939681945911332) (lf 1013431976714764448) (lf 1013431976714764448)) (lf 1139544861982818492)) (node (node (lf 95119098552453) (lf 1135023662652096528) (lf 95119098552453) (lf 95119098552453)) (node (lf 8412634141899923931268) (lf 1004399484933111844) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 108807751488355205353373736) (lf 1098969579281874982) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (lf 3178821)) (node (node (lf 15772000427) (lf 9372026940224896368670) (lf 15772000427) (lf 15772000427)) (node (lf 131405532717199) (lf 6494001586253917896712) (lf 131405532717199) (lf 131405532717199)) (node (lf 69826438324303) (lf 9002812838871671652388) (lf 69826438324303) (lf 69826438324303)) (lf 3375485))) (node (node (node (lf 10403029131) (lf 136352529563768) (lf 10403029131) (lf 10403029131)) (node (lf 16174686377) (lf 9298239971626505338924) (lf 16174686377) (lf 16174686377)) (node (lf 1007691) (lf 9002839847275296391180) (lf 1007691) (lf 1007691)) (node (lf 13872496543863466033208) (lf 8781496956978144444472) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 819742003734659206) (lf 1080950779503951888) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 1548461) (lf 9298167932724164952142) (lf 1548461) (lf 1548461)) (node (lf 1990819) (lf 1044931880506163248) (lf 1990819) (lf 1990819)) (lf 3350935)) (node (node (lf 1384489) (lf 8264898036627138740254) (lf 1384489) (lf 1384489)) (node (lf 15638012103) (lf 14966718512) (lf 15638012103) (lf 15638012103)) (node (lf 7449976939) (lf 1098975076840013872) (lf 7449976939) (lf 7449976939)) (lf 3490127)) (node (node (lf 33538393350157) (lf 1080963977402253352) (lf 33538393350157) (lf 33538393350157)) (node (lf 131956429406408) (lf 8707691939896383438856) (lf 131956429406408) (lf 131956429406408)) (node (lf 62129856913457) (lf 8707628905994274553894) (lf 62129856913457) (lf 62129856913457)) (lf 12215148560))))) (node (node (node (node (node (lf 1204357) (lf 116559171977232) (lf 1204357) (lf 1204357)) (node (lf 59926403915789) (lf 8265042157312772997160) (lf 59926403915789) (lf 59926403915789)) (node (lf 1990867) (lf 107761266884616) (lf 1990867) (lf 1990867)) (node (lf 1657386792662138928) (lf 8560090982201348735014) (lf 1657386792662138928) (lf 1657386792662138928))) (node (node (lf 13624270987) (lf 139651064447102) (lf 13624270987) (lf 13624270987)) (node (lf 16308920467) (lf 954873084379824200) (lf 16308920467) (lf 16308920467)) (node (lf 1810643) (lf 104463000387596) (lf 1810643) (lf 1810643)) (node (lf 136905775456441) (lf 8781695115361749106744) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 1261056277933637640) (lf 100066832744464) (lf 1261056277933637640) (lf 1261056277933637640)) (node (lf 8523341855) (lf 9150593983432754987092) (lf 8523341855) (lf 8523341855)) (node (lf 7047258181) (lf 828760197903614002) (lf 7047258181) (lf 7047258181)) (lf 3293449)) (node (node (lf 31339370061863) (lf 819749700784979998) (lf 31339370061863) (lf 31339370061863)) (node (lf 15638143177) (lf 14161477688) (lf 15638143177) (lf 15638143177)) (node (lf 15906726059) (lf 1098976176351641650) (lf 15906726059) (lf 15906726059)) (lf 3473749))) (node (node (node (lf 4630585349) (lf 900827138461597726) (lf 4630585349) (lf 4630585349)) (node (lf 130303739076749) (lf 9150593959243499175976) (lf 130303739076749) (lf 130303739076749)) (node (lf 729111) (lf 1044916486806503436) (lf 729111) (lf 729111)) (node (lf 16443662515) (lf 101166478721066) (lf 16443662515) (lf 16443662515))) (node (node (lf 918828891447050372) (lf 1135019269370642508) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 135802102669491) (lf 1008922876978135124) (lf 135802102669491) (lf 135802102669491)) (node (lf 794717) (lf 1071944681774759950) (lf 794717) (lf 794717)) (node (lf 16980599019) (lf 130857722298476) (lf 16980599019) (lf 16980599019))) (node (node (lf 156136825651212) (lf 1135001672419213328) (lf 156136825651212) (lf 156136825651212)) (node (lf 12819243169) (lf 9372063014101892137072) (lf 12819243169) (lf 12819243169)) (node (lf 15369543845) (lf 1062957274131955780) (lf 15369543845) (lf 15369543845)) (lf 3391773)) (node (node (lf 97318121824421) (lf 1116992773750194206) (lf 97318121824421) (lf 97318121824421)) (node (lf 100344827939107644646129676) (lf 76974940848136) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 110016824868412175078228012) (lf 1071986464424575084) (lf 110016824868412175078228012) (lf 110016824868412175078228012)) (lf 3195235))) (node (node (node (lf 2617319431) (lf 900827139132686376) (lf 2617319431) (lf 2617319431)) (node (lf 7449485327) (lf 1144014372453990444) (lf 7449485327) (lf 7449485327)) (node (lf 2023647) (lf 6493992581253686394892) (lf 2023647) (lf 2023647)) (node (lf 139104933028069) (lf 8560118009296671146032) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 26939175854093) (lf 1144030866671910996) (lf 26939175854093) (lf 26939175854093)) (node (lf 16711622839) (lf 7822347338732888768584) (lf 16711622839) (lf 16711622839)) (node (lf 778271) (lf 103364831641660) (lf 778271) (lf 778271)) (lf 139105067245805)) (node (node (lf 303139) (lf 954875276826345488) (lf 303139) (lf 303139)) (node (lf 46734412161093) (lf 127558315311208) (lf 46734412161093) (lf 46734412161093)) (node (lf 66528037642343) (lf 828752502127525924) (lf 66528037642343) (lf 66528037642343)) (lf 3162407)) (node (node (lf 128104984289417) (lf 8265096195010743402526) (lf 128104984289417) (lf 128104984289417)) (node (lf 12322920488879339946054) (lf 792721504474628104) (lf 12322920488879339946054) (lf 12322920488879339946054)) (node (lf 139104127393965) (lf 6567833613938326896676) (lf 139104127393965) (lf 139104127393965)) (lf 3539313))) (node (node (node (lf 40134926016521) (lf 112163273752652) (lf 40134926016521) (lf 40134926016521)) (node (lf 3288670225) (lf 9371873825534146887724) (lf 3288670225) (lf 3288670225)) (node (lf 15101272277) (lf 8707655913298387664908) (lf 15101272277) (lf 15101272277)) (node (lf 16712130791) (lf 8707691962986127622194) (lf 16712130791) (lf 16712130791))) (node (node (lf 116558232961156) (lf 1135043458626453624) (lf 116558232961156) (lf 116558232961156)) (node (lf 855787295240175770) (lf 9371900864724097204300) (lf 855787295240175770) (lf 855787295240175770)) (node (lf 1990885) (lf 11141283878) (lf 1990885) (lf 1990885)) (lf 14093884494345342271550)) (node (node (lf 1026913085091496068) (lf 1144037459110920208) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 15503794375) (lf 14966620196) (lf 15503794375) (lf 15503794375)) (node (lf 132506789388457) (lf 882798996190953514) (lf 132506789388457) (lf 132506789388457)) (lf 3408201)) (node (node (lf 26941055131661) (lf 7379472340983537303592) (lf 26941055131661) (lf 26941055131661)) (node (lf 16174932173) (lf 6789167505832317108232) (lf 16174932173) (lf 16174932173)) (node (lf 140203907735783) (lf 9002839860469435924516) (lf 140203907735783) (lf 140203907735783)) (lf 3506557)))) (node (node (node (node (lf 1204359) (lf 136347495194640) (lf 1204359) (lf 1204359)) (node (lf 130304007577771) (lf 9371846801737359360040) (lf 130304007577771) (lf 130304007577771)) (node (lf 12544308438262711230546) (lf 720654015100207116) (lf 12544308438262711230546) (lf 12544308438262711230546)) (node (lf 132507192107185) (lf 8707691956389057855526) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 1140957195) (lf 1008916280780783688) (lf 1140957195) (lf 1140957195)) (node (lf 7852204083) (lf 1135017069474971720) (lf 7852204083) (lf 7852204083)) (node (lf 2056415) (lf 9003074034455920082956) (lf 2056415) (lf 2056415)) (node (lf 1121531563521933528) (lf 130854232637496) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 221203) (lf 954855485616750608) (lf 221203) (lf 221203)) (node (lf 12819292319) (lf 9298239993616737894484) (lf 12819292319) (lf 12819292319)) (node (lf 7315693605) (lf 846777894948012088) (lf 7315693605) (lf 7315693605)) (lf 3375377)) (node (node (lf 57728185999399) (lf 7822194193255813709854) (lf 57728185999399) (lf 57728185999399)) (node (lf 5302231115) (lf 14966833214) (lf 5302231115) (lf 5302231115)) (node (lf 16846250155) (lf 1062950677867495480) (lf 16846250155) (lf 16846250155)) (lf 3424599))) (node (node (node (lf 9463472261) (lf 1008895937332641822) (lf 9463472261) (lf 9463472261)) (node (lf 8707709976289488486540) (lf 9298239969427482083368) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 581655) (lf 9933258764) (lf 581655) (lf 581655)) (node (lf 2007157) (lf 8707746001783609655338) (lf 2007157) (lf 2007157))) (node (node (lf 2080514063) (lf 1008919579315667022) (lf 2080514063) (lf 2080514063)) (node (lf 100617327796375) (lf 1144030865799495764) (lf 100617327796375) (lf 100617327796375)) (node (lf 8389369933) (lf 96766553096206) (lf 8389369933) (lf 8389369933)) (lf 2089211)) (node (node (lf 10551960982613777399830) (lf 116560447045648) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 12416589985) (lf 122606285062156) (lf 12416589985) (lf 12416589985)) (node (lf 7449927719) (lf 1071984264596013160) (lf 7449927719) (lf 7449927719)) (lf 3522845)) (node (node (lf 97318121824393) (lf 7822320294045380313118) (lf 97318121824393) (lf 97318121824393)) (node (lf 13758980237) (lf 78074452492296) (lf 13758980237) (lf 13758980237)) (node (lf 139104127639757) (lf 16375873652) (lf 139104127639757) (lf 139104127639757)) (lf 3211625))) (node (node (node (lf 13355786375) (lf 1134999473395925027) (lf 13355786375) (lf 13355786375)) (node (lf 4228210703) (lf 8855337969871575646252) (lf 4228210703) (lf 4228210703)) (node (lf 9076798002143725928598) (lf 8707601870102859120652) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 9298276040563618513108) (lf 7231970450385677025328) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 1225005488064806924) (lf 1117015860944044099) (lf 1225005488064806924) (lf 1225005488064806924)) (node (lf 12819341483) (lf 9298113886230101524552) (lf 12819341483) (lf 12819341483)) (node (lf 1826975) (lf 134151157219444) (lf 1826975) (lf 1826975)) (lf 139104664395965)) (node (node (lf 1351843) (lf 1144026463994478608) (lf 1351843) (lf 1351843)) (node (lf 97926681115943859833552900) (lf 122607358967856) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 66528037642281) (lf 11007164452) (lf 66528037642281) (lf 66528037642281)) (lf 3359023)) (node (node (lf 8560118005452542083208) (lf 9371900839435329765406) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 100949364644899552838074382) (lf 10738532360) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 9298240007368015970476) (lf 8560081973902582349860) (lf 9298240007368015970476) (lf 9298240007368015970476)) (lf 3424633))) (node (node (node (lf 109960357789828) (lf 116561320263764) (lf 109960357789828) (lf 109960357789828)) (node (lf 62125695672361) (lf 9298113870836938735660) (lf 62125695672361) (lf 62125695672361)) (node (lf 16711950553) (lf 6789203536828359393292) (lf 16711950553) (lf 16711950553)) (node (lf 17114783975) (lf 103366038880306) (lf 17114783975) (lf 17114783975))) (node (node (lf 253975) (lf 774706000279355408) (lf 253975) (lf 253975)) (node (lf 1126003272882405530) (lf 9371954907919625748556) (lf 1126003272882405530) (lf 1126003272882405530)) (node (lf 1990887) (lf 1044928581971279914) (lf 1990887) (lf 1990887)) (lf 1148555359906676926)) (node (node (lf 127005875314855) (lf 1135043453861691408) (lf 127005875314855) (lf 127005875314855)) (node (lf 1646665) (lf 14161362986) (lf 1646665) (lf 1646665)) (node (lf 136904835670185) (lf 11409817642) (lf 136904835670185) (lf 136904835670185)) (lf 3391821)) (node (node (lf 59926403964965) (lf 8855211866882985787432) (lf 59926403964965) (lf 59926403964965)) (node (lf 15101173961) (lf 93467615510536) (lf 15101173961) (lf 15101173961)) (node (lf 1080995317913796814) (lf 9002857874867945439268) (lf 1080995317913796814) (lf 1080995317913796814)) (lf 3408255)))) (node (node (node (node (lf 1335435) (lf 138549404860432) (lf 1335435) (lf 1335435)) (node (lf 130304812884139) (lf 9371864816135868874792) (lf 130304812884139) (lf 130304812884139)) (node (lf 134704470204565) (lf 87970863480844) (lf 134704470204565) (lf 134704470204565)) (node (lf 16175177961) (lf 6567833617236861780010) (lf 16175177961) (lf 16175177961))) (node (node (lf 42334217707533) (lf 1144024269602144328) (lf 42334217707533) (lf 42334217707533)) (node (lf 4094107685) (lf 1117004869988712524) (lf 4094107685) (lf 4094107685)) (node (lf 2056395) (lf 1062930885450235918) (lf 2056395) (lf 2056395)) (node (lf 1121531562716496056) (lf 127555966140476) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 1302683) (lf 1144006672784883728) (lf 1302683) (lf 1302683)) (node (lf 17114325175) (lf 9372081013107238862932) (lf 17114325175) (lf 17114325175)) (node (lf 16443580645) (lf 1098979474081218616) (lf 16443580645) (lf 16443580645)) (lf 3522833)) (node (node (lf 57727649128485) (lf 9297933719155262193694) (lf 57727649128485) (lf 57727649128485)) (node (lf 13758980235) (lf 16376389748) (lf 13758980235) (lf 13758980235)) (node (lf 68727060930667) (lf 1098981673909780540) (lf 68727060930667) (lf 68727060930667)) (lf 3375457))) (node (node (node (lf 10000375941) (lf 1134996726899245086) (lf 10000375941) (lf 10000375941)) (node (lf 4228259883) (lf 900819992575541292) (lf 4228259883) (lf 4228259883)) (node (lf 1827033) (lf 792721504743063564) (lf 1827033) (lf 1827033)) (node (lf 8389599349) (lf 130853293113386) (lf 8389599349) (lf 8389599349))) (node (node (lf 113810124955787) (lf 1008922877850550356) (lf 113810124955787) (lf 113810124955787)) (node (lf 9076653869361651826838) (lf 1144037462869262432) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 15101305037) (lf 130851414065166) (lf 15101305037) (lf 15101305037)) (lf 68727732019261)) (node (node (lf 88521357582479) (lf 138550679928848) (lf 88521357582479) (lf 88521357582479)) (node (lf 104466222547104) (lf 1004406080392364044) (lf 104466222547104) (lf 104466222547104)) (node (lf 15638257831) (lf 1099008061383540844) (lf 15638257831) (lf 15638257831)) (lf 3473695)) (node (node (lf 128104447402121) (lf 9371846796239801221150) (lf 128104447402121) (lf 128104447402121)) (node (lf 13758931085) (lf 828743704423890952) (lf 13758931085) (lf 13758931085)) (node (lf 132507057823949) (lf 8560036937906308562980) (lf 132507057823949) (lf 132507057823949)) (lf 3195245))) (node (node (node (lf 11208417415) (lf 954857684640227372) (lf 11208417415) (lf 11208417415)) (node (lf 7449600039) (lf 7822338316140471222316) (lf 7449600039) (lf 7449600039)) (node (lf 8120901717) (lf 6494019602851450667020) (lf 8120901717) (lf 8120901717)) (node (lf 1135041812513980628) (lf 9002857881465015205936) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 10134659219) (lf 1135030259721961539) (lf 10134659219) (lf 10134659219)) (node (lf 12684976283) (lf 9150666034429723279432) (lf 12684976283) (lf 12684976283)) (node (lf 1585320401457348696) (lf 801730903557947428) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 1139548161054572732)) (node (node (lf 1351717) (lf 1008922871206674448) (lf 1351717) (lf 1351717)) (node (lf 117111747289221) (lf 1826976) (lf 117111747289221) (lf 117111747289221)) (node (lf 108807456308923179341512744) (lf 828753601639153702) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (lf 3522869)) (node (node (lf 7181017131) (lf 9371954882630858309662) (lf 7181017131) (lf 7181017131)) (node (lf 13893165199) (lf 8560027915313891016712) (lf 13893165199) (lf 13893165199)) (node (lf 69826572574799) (lf 6789203550022498926628) (lf 69826572574799) (lf 69826572574799)) (lf 3539321))) (node (node (node (lf 1006739467) (lf 131953610063939) (lf 1006739467) (lf 1006739467)) (node (lf 11879686313) (lf 9298167914032467279916) (lf 11879686313) (lf 11879686313)) (node (lf 1007709) (lf 97865930522636) (lf 1007709) (lf 1007709)) (node (lf 2039929) (lf 7010609525898806263864) (lf 2039929) (lf 2039929))) (node (node (lf 10671546503) (lf 927828389891653648) (lf 10671546503) (lf 10671546503)) (node (lf 8389107757) (lf 9298113889528636407886) (lf 8389107757) (lf 8389107757)) (node (lf 1925315) (lf 828759098391986224) (lf 1925315) (lf 1925315)) (lf 3252619)) (node (node (lf 1035920284480454790) (lf 819747501761691678) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 12101532535098123534344) (lf 950362887279837232) (lf 12101532535098123534344) (lf 12101532535098123534344)) (node (lf 9150634525732254580904) (lf 1044931881311469616) (lf 9150634525732254580904) (lf 9150634525732254580904)) (lf 3408207)) (node (node (lf 33538393350181) (lf 900819992307105832) (lf 33538393350181) (lf 33538393350181)) (node (lf 123159128408264) (lf 96766150443016) (lf 123159128408264) (lf 123159128408264)) (node (lf 1974385) (lf 9003074047650059616292) (lf 1974385) (lf 1974385)) (lf 3539327)))) (node (node (node (node (lf 7158066364012550996100) (lf 774708756708950046) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 130304007577765) (lf 9150539916047970631720) (lf 130304007577765) (lf 130304007577765)) (node (lf 9002984002601856041108) (lf 801722106928054284) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 1085498367919587504) (lf 96768432144426) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 94567463469188) (lf 1080976073842098252) (lf 94567463469188) (lf 94567463469188)) (node (lf 1387172460931514418) (lf 1008919578443251790) (lf 1387172460931514418) (lf 1387172460931514418)) (node (lf 1810525) (lf 747685508603494414) (lf 1810525) (lf 1810525)) (node (lf 8523833459) (lf 129755123646526) (lf 8523833459) (lf 8523833459))) (node (node (lf 156136825372684) (lf 954857684640038928) (lf 156136825372684) (lf 156136825372684)) (node (lf 12819341489) (lf 9298276029010826690656) (lf 12819341489) (lf 12819341489)) (node (lf 15906676933) (lf 1071960075340202044) (lf 15906676933) (lf 15906676933)) (lf 3473689)) (node (node (lf 31339370061833) (lf 927841589400289310) (lf 31339370061833) (lf 31339370061833)) (node (lf 59928551661581) (lf 6124949611188743929864) (lf 59928551661581) (lf 59928551661581)) (node (lf 68727060930605) (lf 13154648132) (lf 68727060930605) (lf 68727060930605)) (lf 3490145))) (node (node (node (lf 13221666949) (lf 100066833752104) (lf 13221666949) (lf 13221666949)) (node (lf 3288653839) (lf 1008906383632629804) (lf 3288653839) (lf 3288653839)) (node (lf 1728711) (lf 1062937482385784844) (lf 1728711) (lf 1728711)) (node (lf 8389566549) (lf 9002812845468741419056) (lf 8389566549) (lf 8389566549))) (node (node (lf 113259295359110) (lf 1117009268907638868) (lf 113259295359110) (lf 113259295359110)) (node (lf 8120639529) (lf 1135043457754038392) (lf 8120639529) (lf 8120639529)) (node (lf 16980353229) (lf 93469226991658) (lf 16980353229) (lf 16980353229)) (lf 14020088513050675216444)) (node (node (lf 8191210140627843072142) (lf 1080973869248479248) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 1614019) (lf 14966587540) (lf 1614019) (lf 1614019)) (node (lf 16577781927) (lf 747687708834709540) (lf 16577781927) (lf 16577781927)) (lf 3195173)) (node (node (lf 101716168319113) (lf 9371864810638310735902) (lf 101716168319113) (lf 101716168319113)) (node (lf 121509793800333) (lf 9933225992) (lf 121509793800333) (lf 121509793800333)) (node (lf 132507057627309) (lf 6789167521225479897124) (lf 132507057627309) (lf 132507057627309)) (lf 3408241))) (node (node (node (lf 4899020807) (lf 1135001672419213347) (lf 4899020807) (lf 4899020807)) (node (lf 1450033) (lf 9298077842039919706156) (lf 1450033) (lf 1450033)) (node (lf 794713) (lf 93467883945996) (lf 794713) (lf 794713)) (node (lf 8523800691) (lf 129754184122416) (lf 8523800691) (lf 8523800691))) (node (node (lf 10000416900) (lf 1117024657037197347) (lf 10000416900) (lf 10000416900)) (node (lf 16845889715) (lf 8265096220299510841420) (lf 16845889715) (lf 16845889715)) (node (lf 843877) (lf 1098968478964940836) (lf 843877) (lf 843877)) (lf 2089087)) (node (node (lf 125905692598437) (lf 1144030862041055248) (lf 125905692598437) (lf 125905692598437)) (node (lf 8412670170696942895236) (lf 950362886474530852) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 136905372803303) (lf 11141382182) (lf 136905372803303) (lf 136905372803303)) (lf 3195205)) (node (node (lf 1053936882281627786) (lf 9298275992726942973982) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 131405532684431) (lf 7010510420318724866056) (lf 131405532684431) (lf 131405532684431)) (node (lf 8523735147) (lf 97867541135396) (lf 8523735147) (lf 8523735147)) (lf 3391869))) (node (node (node (lf 11476770955) (lf 138550679928867) (lf 11476770955) (lf 11476770955)) (node (lf 131953275011240) (lf 9372026947921477763116) (lf 131953275011240) (lf 131953275011240)) (node (lf 614427) (lf 101164465455116) (lf 614427) (lf 614427)) (node (lf 113643491687329514818043960) (lf 9002857885863061717048) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 3825393673) (lf 1116979577059786768) (lf 3825393673) (lf 3825393673)) (node (lf 2072765) (lf 9298239990318203011150) (lf 2072765) (lf 2072765)) (node (lf 8929278100447367282850) (lf 1062946279015678000) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3514795)) (node (node (lf 26940786663461) (lf 8855193846986918133790) (lf 26940786663461) (lf 26940786663461)) (node (lf 13490512009) (lf 1062972119552196658) (lf 13490512009) (lf 13490512009)) (node (lf 7315742763) (lf 11812470832) (lf 7315742763) (lf 7315742763)) (lf 3539279)) (node (node (lf 59927477755949) (lf 1135007172930797608) (lf 59927477755949) (lf 59927477755949)) (node (lf 131956429390024) (lf 101164197019656) (lf 131956429390024) (lf 131956429390024)) (node (lf 62129722695729) (lf 93469628776486) (lf 62129722695729) (lf 62129722695729)) (lf 109964249595920))))))
set_option maxRecDepth 524288 in
private def p30448 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xc2c75e441d897a10727f9c5d90c0d3cbe2018f2e9fe3020407787a3025e1cee3ad873a9fdf362c6cb829b1a913fb64f6846f1fd71a4c33489e49fd3126c36b4fe7853a377a7f2c2c713c93f8e253845f01023f860828fdf8f363f763e8871c9fb716747544fd98cce198c27f437d86fa113a7ebc6a90dad3f5626683130276126c3764fb79f6e1cc27e9c6ad0d5613fa7e8c03701be00540534fcf880612ec20e4fcd880610727e5c35108313f2628a85ca9f8f100c20c4fc58f421e7a7e1c10502423f067b3871a9eb304340778f59025d0da6766810480eb03dc1b4844e80e701cc00180749f7f12e436b4f1d8a62145478e4fbd898e02bc0994fbb814a025464247858f0a3dfc4fa4f7588023dd27dcc6970a2e195a2f3c5e50bce13fa7c0c4c51f013ede3f687969f6b133c18780f902753e0626b87970fda1cc43f58f809f4713247d14f8588b210047c24fb388e215ac34b4fa58f2e3e563f687ea9f1310043178f888f0b3e944ba8f9513d618bc262810d095a1004482845901de103c3c187850fc21f44399871b0e5204b40818fb1818a047a7c5c4ad080218bc7c54fa59f2a27ac200862f1f4a050c4f684a11f153ebe3548fad897e16ec36c4fab822e133c75e82eb01e603e41444fa59f4a133c75e80f913c93e9618a89e49f2b19244f98f9513da1a74262862f05f212947d24f958c9227cc3178f949f530c5407c8ebc9f2b0be425984c90d3a3e8c0a18975021a3e527d3c69d1f2b04847ca872c9f4b1afc3ef87e10f3202027d1c46b1f4312d426e4f9f8bb21b927bbc4c91eed3b5676a86be9f3b1f843ef4f9b8aba103a7ccc7e31f1e103a7cbc7891f2b1e843f386be9ee712b4200810d1ee611642074f93812a167461f437986f23e463c187e10ecd3e3e3e887849f1b12b42008f8b88a63e26207855d1d753e1e3ef87e10fdd3e1620781051f071e0c3f0871a9f0304bc21886e29eff1abc33284cd0dda0c5c4f24f7d8d5e19947bdc4cd061a1bb27bcc7830fc21cca7bbc46f1ec93dd62078f738f0a1f4439481209ee314c43754f6f8d7e135c76aced50fbd3db6320864709fd1ce63d087389ed719a43494f699dae04827b3c7e10e4d3d9625c84dc9ec711343494f618cfa3d7e3cf87a10fa93d7626686650dd93d6e34e86be9eb304847abc7310fda1c927aac46b0d253d4e1b1837282b700b40ad4f5189760d4420d4f4f80fe1d2a2a0c5410a7e113a7a6c58d0bd93d2e3578f498ce21bb2771c1510a823b8a7a3c037014d3d163ea8f438f421c827a0c07f013d3cfe28a85728f7714542e6473f8f761cfa78cc5371e313cf6366851d0ba13cee29e85ec8153147436b40a5814a00140544f3988e2113a77cc53d0b1a3be40bd4f378a46194279ac53703623c12799c0bb00a2113a798c5310bd93cbe25a841c9e5b19a4795c4710ade1a52794c08503bd0ec624e807d0762029a793c1550c4e0a223b1c7950ec51cf63a3873c87670ecc1e1849c9e4b036c791c03701bd3c86234844e9e3f00fc20b80e686f70dec2ba4f1d8c1615d2771c05902f11a6601f8ee28d231a4421d86989e37046c08c801e9e33014c0bd470b8fb61c2a78bc4bf0dad3c5618885ec9e2713d42f646f58dea0002788c05303be13b40bd4f0f82320baa786c5210b95163e2c7849c9d671f243dc47b59e061742391c14f1d651c0638087228dbb13843da87d90f491b5636a848b0db90d8619f83609e1701642274f098a6215d2783c5310ae5088e0a7803904460582782c05302ed1eee3ed87508dfb1bf43dd47478fb21d1a3d5c14f0082149c0b347498f6a169237bc6f70e911d363a684e10dfa1eaa1efc34100aa0f7c29d836c9e07160c2c2849c82e313fc00f817109fe007c33980fb056d3c060a785250c4e05a400382889df7069c0a78f0102ca138c2728efa9e03000c002817709da077a77fc58703bd3bf619f80410a4e0d721afc33f0082149c1af4efb82ee3be600681de9def10f415b470d8f2a1c3277ac7c90ec13bce0a780410a4e05923a0c7b90f921d023a5c58d03bd174e2d2874b0fb21ed22e7c5cf09ca174a778c70f1d571fb43984bf38a3e1b4a061c25f01a10306060800d01852fae313865497cb256c31f896e97b73a9475485f91d5508de11b8bdb17ca08f45f5423797e62f7c11b8bdc97e7092411a8bf29ddf022c24e457b8af625e44d9854f13613bb63e1876a8af715ec4c0854d12fd15ee2a8855313b115e62bd84e30af13bae264840308ce113a5ebc18b02fe2f5a774c4c908de13721c2c07f041a027a1bdc38506f6113a773c58d0bdd3b9635986b109fd04567638141022a007a771c33f082e148c1b045898b16162424e455d8f32156e3f0878289bf157426f855a9dc312b42068edf823e3b763c28edb8fa21ca276cc4a7023e135476bc7271dab1f843cc477d871e0e8a37fc6ff0ef910ae218842b0dc53b4e35786ee9da312d425c89cc8be71aa436d45f18be613b42f84ecf820e3b3639887ed0e313b2e3718ec98e721e843fa42e98b221272173c2e909360b9a763c0f302260502762c5170ae13b0e2e084fe9d8302540674ebf8b62170c27f4ebd822e04ea75dc4c108a6128426b4eb98982117c26c4eb78946134e260808188be134a03ec07d0102127275ac4f909ca3ace01e81689d63036c1444eaf828e056a756c0370141) (ReplayFast.packedGroup 6 0x5e60a8817882f705440bd44dd899213720bbc15102ed05d60a8817482e705440b944218806108220dc4030835107e201841e87370d0c1cd435b867e0d6a1aec33f06b90db61a0836c83bf054c0ef43e189960f82379c4cd0de51bae26686ea8ddf1334377428982aa0a22758c1551d6104fe267813e9d7b133c75e413b899e04ea09ec4cf02791bb626686ec8de3133437849ef862a27ba7aec6a31eb9408618890209e6b054479a4efb84163bea763c4cf1d8d41ce2a286908283133c0a05071860a414a837c367089d41b6096847f079141ae2ce8daa81cb003c072408188be13040838fdf010141a680b867ca0cf00bc03647eb880619343f54f718cde3dc21bac55306e9418e2658365089d413618a80f905693e6615d87ca8e3b18fc38e4eb384e6181a3b0c5a51d661d827bac4010c7e103a3cfc42f06ed1dce086876b8c7e3dd2390c7e70f421dca38ec40109660be47cc86be88331304040879f0f361e843e887d50e3a41321bac40300d211941619063086210b4083871f0e421f0c3d0876b0faa0dd434183450c5e1062832c4650c6a408c80dd01b0cfd408e23284b32045413623282c300d2154c8264f7589660be47ba44d78982135a831c4650586154c34087d50f421c840805061860e3b2a82fc1071e8b3d1434047df8cba1a7425982f90c6e1f7c35f5053898e414a7fcc14f1ff10dfe1bf80728d4f1a9c35284fe8ed31f443b4505d89fe3db4331868e8b5316d42d4472f8eb61cba82dc0691235413682681068b5316a427f4f6589923d9282ccf5f0d01415e04a8ba69f033e042139055884a3b2a7a4c4cf06363d22206c4010819414e077812ea0a312b431d8f84a09f12b47c2406780ce034a826c4310d01412e2c0901493d312c44f45049a05229e220ec46b08393f0e08680ef1f85411e2568f74a08b1a5c29a844ea0871994349501d899a407451f46f980021e5437c5041894e04347f8c4c71fe11d2e0a9874aa07f145427f503d81de041281dc063020d40e6494809514c140de48c8095147140d615f86808e2f1d6c38b47758fda1dd2819c03100d940c6017809e9dff131432e90308213054c77f41018212109c08050318bb2181c373902d9f2a1ef27e5c48108ee048220ec40308393e8620084570c7612b42074f6388063f2a7a8c4031ea127ce1b183768f831f0c3e049f1887a3d8a4f2c4bf0b761b4a4bac6670abe1a3a3f5c35308311076324841c8f0b11640824731897e1b62159c7eb0566050c4ba810d01de1e144f884650e620bfc4f982c10f951f7e33e8fa10fbd1cc64f2873120591f2e25989e71f820412398c7eb0566050c4ba80ef0f0a27c432e87310f9627ca765c4c51d951f2e16086370e4d1cc63f582b3028625d425c86a90dae0c1c398472788ca1c9a398c62f01de1e144f884650cba131439887ed0f963b6e160867c93eb040c25880950e3a3b6c08f49eda03619f23f5c2b313ca1fac19089ed1e9627d24f6c7eb13da1e144f882ff20611fae4f287eb20593d2e2668f4a8fd71e144f889ed0fd640c64f98b8f8d3a27aa4f7c4cf01f2045c0a049eb85f218dc7b7483d8a9a0dda3f5c9ed0f0a27c422e84c1094e135c3cf87a10faa1fac35489e506121e144f8865d13da117441e830712ea133c07c811702820bb404281df0b0e0b0433e8f610c5e27ac25e86da93d3025408f47eb93ca0c245c7878513e227b4260845d094e135c3cb87ed0fd627b4260878513e21974373879f0f421f542f185d913d227bc819903112e940ce3c289f10cba27b426080ef0e6140c635489e5061227b43c289f108ba20f407c811702820bb405b82c103be19f42d4862f0da940be1c9849ca05b27d4814c4cd20393d8622e8ebb0c763d827ffc4c1094a1a747ff47318e621fac09784810dc51e0e25587828e4f04147a2867c85671c9c4f2878513e21e244ba810d205227cc25982b305e618dc80f8fa713e9407e18484c91e953e863f087cc85671c9c264901f13d6119c7d042b185621134159501f93ca1e244ba80ef205227cc25983090f0a27c431a901f1f0940ae39687a10fcd1e0e34e865d0802115c31a8782a05327943c4897506121c9c2648f6509720bfc2338f7f066a27ac31782bb204f12b40778f84920b241433d4ecb9d9604ba810c671201b1334806472793da1e144f8845d0982129c26b87990fc21c9c4f2878912ea043481089e713e54096245848d05d5408e2008635081d40864f684c113ca1e244ba80ef05fe0c247f1901f85760cd280ec3171e953ea61ec80c08f13133c7d44783881e1e0c3c487e10f421f343f787e70cf61b842fc86baa037156c3e64f6f898211742528f6ea0331f3433e4f9b8802128475d863b1f35405e7ca87ca8f1b1fb43c68432a02b19ac33784fea0270a446a350118fe61dee3e1877aa01f18bc7bf500d8d461bb2805c065020d4026224838aa00f12e47bf5005814a02546215003812a30fa800c45d094e135a7ffc6e31f4a135a7f6c4611fd715343404f9f898a0c1c7cf4fe5880e12727ebc5370ae9241621683768f0b3f943c289051fd93dfe17f8fd693cf0be409049058f0a3f943488545094e3dfc4fa84c501021e6c3e887690e3a3fac482845f08e2279c0328377085e040a7fec06502053fee21e8ff49ff3146c0b14ff5899e3fd226ac45b09a93fde223844d1feb)) (q (ReplayFast.packedGroup 6 0x464651f8eb90f32156c52290231485463e3b58a76a31b43741e6518b8cba0b047b05189a3061b528c3cfdd02052f5e3cc879b0ab61da47ee8bd6a0770b0c81d518580fe077a8c1c6190d2146061a1849c9db718dc76d517f858a09f4199517d816a04b28bdc7a30e2e03427dec3071f7945e634e90bd8cba42f2061c30f05fe27bc06183329f730b1c3388fb9208545de13580af01a11ab637686f120861a5c35686ab0a62145c27f50c38cba03bc8615175893a0bb48b9c5910116077a8b8c65d218545be1839052a2db00e40b4516b8cba19f28b4c4e503bd459e28e8654a2cb197453a82c7147d458e2c084fea2c3018c159515f8d5e0baa341c2c30a9e1a0a891c0b122460f2a8aec56f0d2d456e23f83a49db31a7476c5159816203328abc0b114cd4556058812ca23f016c88f8f10a21b443475d515382ca000c0bb5151832a39328a7c45908be29a28a6c6351489452e3b2874486bb147c1ae5149821a04ba1b6c36d089d451e05890aca28b0be469051438e4a3aac3ba9125a24a04b2760cec10bf60e92762c5171d8a45062778650a27f1674648513d815e32ba89dced709ad44e63ea8fc509ad44de03d809ea26b1e64847cf671f3a423a899c47d074944c6086812086b700ec1ad512f86c63f7a896c05302f5363e33c8d8e8e9343dc36d46dd89c21d222d3c6dd0b4d44ae142862ca25315a427f43618a4e0d82893c77b0f39449621783c8a24711fc096512186ca0fea88fc345081944762c085cc8fc3119c3f0511b809a072a88cc5f11881445e7b3811ea22b12dc7745113812a0e8a888c0ef021a43ca887c0c50f6544363cc910b8ab63dd2884c56d0d21441e29885eea20b0d1c254837986f210324f6c9ed081d440e317840ea20300ec1ae50ff8c563ac287ec3c720221b8287dc7d903a542de07780b102063f7485b50f9889a04ea836d06d081d3dd62558f74a1ef125c1e250f58cd21a5a1a9c4690c960d4c7e350f3815e04b2878c7810f163e5439786e10902047a877c70105820402876c04900dd43ae34e90cf8cba433a86fc59d21bd425e2318347212e11fc3db50e986324382873c06f21cb003c06f50e38d3a1c72870c6af0dd9437e04a8c90a1bb1dec39b50db8d52127286cc45f1f352f5e20781030c5e10bc5eb50d78d3a1b8286ac2c1020a434e218867ca1a33be41c550cf8bae1b821d1c4b11ece1dbc08f847f0745433601b809e9f073e847c18100a1970e5427f50c78eea3e5486350c99f4218ec4f650c7878e431623e86e0a1870b0431d87268fbf11943ef40c38156030a3efc2c10fbd1e562be85030aae16943ca87aea1831a7485fc65d0dc142f6057830702663b2437150bb802a037a85cc0850e9542de39a87790f9142d62178372a167197437150b18b120f741cd50af92ea1a9c36b50ad86c60f22855c5550f1e1eba01ac03506b524162a68904a15302ac853c26b01a1429628e85ca8f9f0e5424e40fb81f61f3a39cc7390265426684c87809dbf12cc76f9022a1470c1c82050a181de0434096509f822e050284ec4a709ae043484dc79721333aac0964f579eae04b284bc347081a0e843b88786a12b10342ad879909ad1bfe37f87c4907b0d8c41e509381e6007a848c69d0dc5423e7e586bea11b16743024f1188e215bc788838aa117196c2a28694a113148c1ae465986c60f32329c65909ce194a80cc4590c6a12ac2078f850ab610c480c473f9d5e1cfc13a5087871e0f22842c47f0791157626b855d081d3e467c88372a10714f40bd50818b2a1b5283fc6f90f2141f682987390fea41ee2ec86e6a0f319c437650778a320d7283ac465204641b67c18102a0c3197434e90609fc718bc21041079fc6041a800c0410a4e05a27f1cfdd1fc53d7e7af84d89fc71e6c26c4fdf871e0f1a7accf670f513c4622486949df3112434b4ee1807e0d7276cc5d90dc12f5e839837693cf0eb424e47ed8d3a3e7a3f0c4b509b91f6e7ef8eb88fb300c401a841a809f03ec027844e8fa30d547e347cf81ea007a3e4c4c320d913062608fe28f87131c7ac4115899e04523dbc4011dc11ece2608ed88f5312cc4f3415b8a26056a3d3c4c1200101d626780748f4b054c78847a182a63be23adc18917ad04c6263813089b3130426c41d9829607621a5c33d06950d3619e834c86930cf41a4434f867a0d3a1e4c4c30791103e200840e8dc71314371412d898e04b2099c4c702651b9626286e48dc3131437046e9898a1ba21e7c4c3079d0f3626183cc878f130c1e343cb89860f2a3abc75b0ead1c563d087148e5b1e8439647058f921c123c7c7db0f1d1d7e3ed875e8f2b1f6c3db47718f861dc2389c7c30e2510ce3e884328f271f443e746fb8fc21bea3b7c7e10edd1d563f0875489071fb4241474f8fda1d3a3acc7590f651d963ac87648e0f1e5438344e18fb2138237ac7d90de913863d284e08f231ea4270478f8f4e1382241c79109051bee3c9848288671e3c21940018df600020b6c52d029305240b644d589821352097c4c7025d037631380dd054a0a227b1c46909763d8a373c4c50dcd1fae25e87ea9ee313347b84f1982a23c62794c1531e513cb61648f2c9e0b05447824f4f82a63d3a5f5c52517d53b4e2668ed282d3053c0b44167829e059a1acc33f06b118b6203862c82c7053c0b14165829e05920b0c14f02c1) (ReplayFast.packedGroup 6 0x42f4256891917ae3e24348856b146d42f625682bb05960acc48c909780c642060808fdd0f36135a830d049229e120c539906121b229ea830ca73148212b40a2910309ad41262419049229e41848408a77148a425c86c8a80a12f29dc25682c70cd23ecc529892717af01945eb84d4a103453c871507d80ca2efa830d0e314f941268a79061209240a45425049a21a4122838c53702f5411e08684ad081e411c3c082f31d5641c419950618e9a46427abc12902891d367be8a468c0703bc086906089071d340a18483131e180c51e902114e204342fb8f5714da3ee632e8fa7860e41f27abc46f058e19a434b82ff06123d5c199828301c6348c68c8297057a33840de82b28c07050c4c780ef123e17dc537860314e21a747d390bd14d93e9e0868a3d08de0b1c33491b30d2e145c3178a6f09661d9c7ab82f31f4d3d5e18490808ecf0a1432b4603a03e28f2241c74d09061d9c0a18f570c06197422b84b9095a430c477900f081e156c3e6867b0a9a26241f7898b07d202544c685d721e11ede2eb8c928c0712e425684590f6e23bc4ca846f058e19a434b91b30a8a18bc20787870f821aa417f83090db20ccc2ca825f0c06175c4c683e507d2262c4c48095212d1ede25c87b7201e46623dbc10d08b212b449291ad23651d9e7ab9021028617dc494899923321edc31d8a828d5719c418886ed0d5611bc7dc44838e9a3d5c0a18459090613148ab899711de1e0c4ca846f058e19a48cd8697227e1d9c2a283ef13120f9403289f31319455e0779171021a11647ab9157233218bc8d991b58ed62a028d9c46f1ed70b1c7b5519981de043422c84ad20da103c3c0878b1d561cbc7d8cfb10259455e086876b124d42061588333036209fa241c48314c7407c4cc469ba36a2492241c0ef021a131c22c84ad14c640e476f8a850ce20c4437686f10d3617542418a5300ca153408187190e361c7c7558f670f8204b408f80c70c0d120e256840107de297c1f4809514ca047c1c784830e4940e680f892894c711645314f5790aa46ca4f3c62f210121560a1898708b212e425680ef123221547ab8a3690ab03bc086885507d2047c4f38a3a9eaf0194807906c93cf02c47ab47b781de043422c84ad2332279c81c8a61023e1edc1a3872514aa3aac1f49157025946667ae9199060a18bc7bcc12f1ef2103a8dbca5f07de294a8dacf7d125146ce0a191b3213324644c38a451dbf03bc0868edf204641d40629098a367050c521911fa23e261a89fc8ef132e17dc86fc5cf014a437c4c5511f88b212b408680ef123244fc08f87291fba3e3c0828103081e018c032862f056628dc15d911ea27f246442ad03707de28dc1f2806510aa28ea531c5f7227e2a04492899514c6173c05290df14b9298e1f78a5107ca019442a8a62a27f17dc7be8a85125226644f385cf2072029489f8a6093cf0fbc52a83e500ca299c42ac363216d1d368a7874d10aa29a44f38a6d147a4084538865d094e135c3cd87930d520bfc18491b1131e045c17582830582038c340854f05660b1468c51b1a042428c53851a5858213024f3cf7d14e228f416386690d520bfc18489e701f2045c4f782b505da3ca4141858d01c6176469d49e794d2428c4c748558e9a46948108855229e279c53a8a79058246be32e90c893cf3aec3cc855b1f42279a8d4c34b22cb1d9400049e7a29e12b475d87990ab6103c3178f6710aa46943a690212352459418784cf124a46bc14c8121024e042c04a86a905fe0bac52e8283097e038c36d8b4313cd46be18786a905fe045c175828301c634628d5c039013d459615d82c505663d8453a8a790a9e45947d0863b20353d8675d84c10f3610c47ee810100c63d8449251a98e9a46948108855229e46ac8d451ad8c5e103c3c0916f9d5645ba8d5c4ad1d761e647b3855b081e3e844ca80ef22620a6426051a9932229d48618a78a34b21548d251a78a8a3fce1358ff28c03176430047a5810a1e928d2ca3f23473aec3cc855b1f42290a8d0c3090665467e28a86d4a33b025460e51999eba0c9419086910daa145436a86a30cca1b5c37584bf223921563a684ad229e215481082c70cd2051418780f9056e05ac8818ebb14f2466420787810e9e1aa417f811713de0ccc17680ab04be07542ec825ca33303e41638669061e466415b5103895a1e642ad910301f20b1c334830f231e0ada8ccc62f231f1a44854c30f05fe27bc79a833290ab28fc2568ebb0f32156c207862f1d761e643b78f67095a215408f9037097e3dfa42ac47f05fe3dfc36a84bf0b2a40dc1d28a388e9b453c3a6885514de29a453684b310af135c3cd87931fba18dc86a485590aa29dc53a910b0c6a1f3438d90d490ab3aec3cc855b22163e84540474da31e42a45378a69131e3ae43cb8799123e3d9c7ce8a3d061e0b1c33480f9056e05ac7ca874f0966215c42a8f7d13de29c4055869d0f520be40888f5b0d8218cc31e85970bb209ac12e86e103b219843a650a9a31e453c8cc90a914ee3df48718a78a15312b475c87990f46156c38b840f0c5e466c8868927233a42a44f7519d80c601941598f2d14a5466e2ad8f75132d46668a78a3f221a29128cbc4e10eb9463e8a7918f232b29bc0868a6923273ae47ac8798a31f04348c780ef095a043475c84c10f323d9c2ad81210532103a786c5871e19))) (q (q (ReplayFast.packedGroup 6 0x471638387b0a35f46bc8dec0e323730cac66851b58d5e3fdc37651af858a0b2c0718edf235e46d48b48d2305f246f40a28aad22ce403435191b9091a12fc22686ef0282470e1ec83faa3730cbc16582c522ce403424684bf0cde19ac35185bd0daa19542b38525237243bc11581cd00fe470601780a0a37f0e3c1e547db894e1f6c08080cb09ae3b5c09351bd818646ee17a8d22a37305ec00791b785120baa8dad1af01c60b2c15d84650c7612b44f68d3d0cb6403432951af858a3b7c07191af1f42156c3e6878b0e0218ec8d8c46521a946be23282bb154e2abc7cc87df19a22ab46918eb9065e0bd43cd8d05125e030c3c9867d0c5e09ac36a85bd155146b617a8d98a3471b548a2c0071e4d3b7e07182cb058a0aec8b4832b064a050c76f91a3228a46444d089ab08ca46ba8a2c653134226a431d9144a3473b7c8d19191021a119407787cb20a22ab28d1c10d1dbe119407787cb020a1c6c2ad8fa1155a3e6425c8f7f233f18bc39350c988ae43228cdc5bd0db1465635482eaa32312e48b3518f815e09ac067517982320a2276fc1431dbe12e43548d110dae18bc8278aaaa2cf4034351866b0dae459c36c51718c560a22849c0f7212543e631f8abe9fab057400f474da1f2137421d843d1fa90a7e3a6829ea1f31234245831321f245be18986eca2d3038c668501b88ae406c2075161821a414a8abc5bd0da9453e27a85cca29b0e6c24e513f998e0a4465d505b86c6416a7cbcf97081d447e2d186c0a21719745615105887a1372877c5bd046542a6854910521de386c1018c56a20b078c0fc81f718b543be0f581ed18c542a68548dcb188e07c46dd50a9a15231140fe8dc0a17b078c0fd81f71c5142de0f581ef1ca542a60f381e51899426606b80fc81cb000c0725069807a4186292816886d303bc1b49052a0b7019485b50499f4a135a1bec38706f93f9e29a8533089d2f5e28b919e94f707ac0fb8e1e90af215c53d8fe71cdd29ee14982951be1215e6fd88571d3929be5eb8a6f052629ea823c521044e05a281cc65d12713f867f08eb697af365c5eb8d869dbf2aac76f8abea0330d1c2064fad8d3a41a43714f998cba2aba7c4d1390cf93e1632e8ab69f0711943c98fdd0d0210c40824f618c4e3ac27abc00503bd3b7e255863f1f0a344607789a697af0a446a64a7b853a3512537cd83052a3522531c2190211293603f916890af0a4473a485584ee08ca3abc1dd09fd1d363ab87d6890711b426e40e9981e2ea40658ca28187120c0748a6b0186050c48f898f021a03bc3a683f51496118c0328a3d204229c4081916f0e311d360a18a3d0e9a11442318465149629b42b582c721e91d36537898f01de247c3a68a6d203e45e4538474d821a03bc5378f99123e11bc33483f31f661a5c52b80a5149615b404a80650d5701cc5d340c394d6453c53484a70d56263c48f874d147a038c0618a6d0582135c68c879b058a3f7485e40c3894e0b1c3348fb31496135403287a30e2e030a3a6ca69094e453c5378a3d0e9a215c536474d81f20c3c48f84a714d60b1c3348fb3056e292c26a80650f323e747be8a7101c60be468c8bbf1eb60a6c03981ab19c11aae5348a3d2362465234dc2ff234103a60748143095a120c22c8a4d0d360fd442a8a630d562654477898900ca18ec20790ef0f151aae1fa84b908b212b4077900f1f0a1d3415d8bd68d371164256869b0d56298c53d8997132a442c811869d0cba18d43f78f8f20321b8c3f182c3060a1afc15982f322fd29ee22c84ad01de29ec8cc8f85124a0aec1618bd79042411a53dc0ef021a11642568a7b17ae18d418390530e661cd47b38fdd023e040c04a8065236d2f5e0868459236929ee49386351249298e22c846f23660b1c33483f30c5e3ecc34b85450ada0acc3a688ef1316262403191048e9b116425680ef2332416c83646aba23e261c355919912311aae8a68a428d371d345318a7b236618bc34d86ab13311a6e8cc869a94c71d34531874d20723b7c80f8a8494f7407c541474da1321d345214a4d8286248c4c991990c5e29348038a7c949b46643178edf14f646cc52049e5858e19a47d9482184fa0aca074d049229e41845eb82ff01d1207e161837980c60402074c0e906f229d40a2830f124245fc15982c300c63e0a1bcd14f095a0b1c3348fb3149a0de432380e30d520bfc1848fad22fe29641ac82b3068e0af4688437990b2216c34885450ada157c2b282b30d4e01a44f28a59068e0de2074d14f095a0bfc7c4881e81c703a400380e2903f2084187881f22fe3d5c7b082b290432084077881f21b22652410c81f095a208418784c105fe45fc7ab82b30c5e0b0c836806312493d5e15d83330c361b52410c81f09823d5c1608994903f12b416386691f6642a407580ef104244fc4c48f89103d208616386691f6612b4410830f056a0adc14091570c5e103c3c587570e020a7c08082f322fe0acc031905aa2af0b1c8c74821858e19a47d984ad1312207c317840f0f161c04080806905660bfc184917e903f208440f86910a8a15b42af856505661a9c03489e5220a262a854d0a9028a44fe18782bd05660bfc8bf510d80b6074a854c2c70cd212b47c2862f0d221a4c21e8145061e42a415b510385fe0b1c8d04bd797ae28fa878c30b0665430e04a87b2a17b45840804bd7a346) (ReplayFast.packedGroup 6 0xa4757520380d61c263b28708a3ff0af426051c98bc61b928dec5db07952b5e22e845b15ad46462c085c8a2cf11ac25e86491f8d431e2078edd13d1412e22d84d8a037116c1b185e309b2431c3cb501780a63faa806c5d70fe61b84212842d09ae449c1e347f38fe61fd43bd8fc5078e108c26b4f8998c6372c1038e529ebb15a434a4ec38b0e148410985cc9a17153c2a68a0697a7084c90e48418cba405a33fd00d0cd63d7417f88410daa2f4c33f84e90d461b6425e86549083342c25f84bd17a619fc00584f7003213a417f86a30dde3b0c42085cd014e030c307923d03be059485448419a1612f45e9867f0972127c17f900d0cb63d7481085bd1c0e0ccc15d87db108221c2761cd0b17a619fc25f84f709d20bfc35186ef066e183c2e68e07841e479a685cbd30cfe13dc17f8f5d1a16459a638c20f05cd2f7622e8bdd09b12fce3e0879c97bb480c3ce4bd382a60bfc0aa82e68a47147c29186d497a32f4c0cb818b03462f425e9cbd3033a06145ee467f8cfe2fcc6384ce599ca381c72c4bd3a4322f4a703cdd5040631b2635cdd3040631aa672cce51be207e46424ce583ee07f46294c7185fe0ccc3ed8f5d20420b325f9c4bd209519fe7c4923705fe4034337866b0cb610ec3518f5d204249242808bd717e647fc7619191239246f475f82770db21b5431785230a4a487c672867f18e227e404a890698e331c47588c2699cb381c7588ce48cff12e424f867f15562a5c55989e7126919fe33f8aa7057e406a33fc67f030237d290fc2ff0d461b6425c848d201a19ac81082eb1d62487c673818519c1487e67092411d5e1d0c3b1921f1a5630bc1ff839f06de0d2a90fcd1d052e344c1978ccaa39312fc2e086d8a37b46f417f91e7209546f692486a3201a0bfc27291bca3231a8c80682ff09ca19ac37790210c1e09ec8e44ec38d464034924866f0cd61bbc761921f041a0bfc35191909d87170c76180a4a3ff4924806866f0cd61a8c37781e1249a3b0c05282ff249a139429091ff246b48d46e28c5f040638aa91ad23503e207ac6295235a46a37c28ffc6a305fe078480691bd8cd640848de91fea49b078427282ff201a19ac35190212393472436c524985fe403435186ef24924052915d24d2456316c0f78c4ca45707d4915524d990237b40f68e28a497492c0f882031b85492e62e81eb189d3e2617f86a30dde3e24924c5810b1a46468f386d89f13403480a86a3201a10ec5f986ef2042049c33781750fb60bfc19a900d089a3d748259191091a05040a24e17800a385a09ac45d1f11020e09a80830175491e00c800b014d491681286d8a48714840b25241805a00a4612523f84ee0cca420c84110f2416443e523785020bfc8129236a47b0bfc91dc27d0fb60cca89cc7170f4519fe22e91390cfd48e604a80d2a46f0bfc35186ef1eba459c36c8581246e054c685cd0b201948de14082ff05cd48d664281ed1c5548ce2928162a4632f5c2b9522f986a07ac618522d8136024c496522b840e3702914c03902c1489e3ed82cca0970bfc806843b0d461bbc7ae91670db22fcc825521f85fe4034220843b0d463d7426680a5097e341c8b34d0b88761a8c25e8bf31a1539067208e4d051e0a347318d0520d237525f9c4bd0c9a2fcc7e34d0ba43e00646854df798a237dc1008dd2a44b0a5469e52239baa314c1008df8a44336ac0fa8d6e9d3f0a346a74e5b9c5a396c0f181e903ce37cc74f9047190d487e25e86a3202a193491086d2a43306446d8505988ba153c82c84d6a25b06ec0b04dbd9b7a44b471e81e31bb544b60f481ef1b8d385e00a80e69b7b388470b81fb1b79342e21d912d243e405400992189a0f01f48f0809e99af341c66b829b1a15488621d91e91f8e147c90fc01b003a405290ec52102c5486e01b80e6a25b00240059014824f14f4896411d823a11e4093521981be007c19f841aa42f0f2c90ac47509ad484e01d807b0141484603f80a0a41f0f6430f520d82a2053c0e6520b807a1082904c03d0082106a903c4f109ee17ba902c4eb001213f406f86511f993fae0bd866f0a7a1bca7afc45d1ebe3faa901c7c10c09480617d8122a3ff0b9c175811b03bd47f625284d688f705540a982e688671cdc3bd8735098e02c41b1843308f60f2288bc733012a12c488b51fb88ca04128fcc47d078d47b623384b523d6189c75891eca3ef189c8fac51d0ca147ce23384b523d33f1c8f48fcca3e30cac26e51ef822e05128f6c6510a46106a8f5cfcd1f8e036c8f4c03f01bd479e245848d05d9405e33e90170dc147962a0817aa3c70ff41fd8f5188d23d426adc23f1ab5478601b803b083543fe17690ff05cd465e28a81cca08f00e482343a980f602fa1c8c3a507520e448cb834c9ef71abc7bd51df8eb21d128eec30b022e0baa8edc1170279476621e844b0715475e1858336a3ab13d432a513fa27e330a8e9c26b1cb1044e08980f30275474631f8f8c8abb12842ae51cfa2960d2a8e6c30b0279472e0798ff4a393123481282ed237b0a2400a81dea35f0aec76fc0ef09813b0e2c08ec28fb746f416282cb01c63b7c8d78ab31556114c3ed82f905ea2afc52186a9126a279c54b84bf0b8e1b623edc2bb198e0cbc67c87db1269279e22984ad012a135c3d9879908fe1dbc2ad83a513ce103a8d7d1af064a45a28e3c55700d6)) (q (ReplayFast.packedGroup 6 0xd5421046ffa6961e622edc5db0dfd4dae2cf86bca6d3014c05d5347a3c202821d0c3a1268e1aea95bc59d09660254091872b0e5e1dc43f492b6a6cf077c178536588ba47f29b1c355254d4d8623c84d68dff181c37f83cca1a7109c8694f3788363cdc7e6535f8f821f929aecd7f179e06546a7514381620e3c8a18122a6b7197482c47c78e2e1f1a9acc67320dd4d5e33883170de14d5628f8358a6a718dc31d8b08a6a3168461f45918b220e6a1d3d347074d451e1c79146a69f16742d089269e5f119c797534d885a3f7a9a5cf9d0d794afe13592bea577119c8f090888df73bc406744c7898e4aea214c4290df54aee1c780b1257604b421486fb0e654d260328ba6a68f0d1431792a6a68b078c6f853438a2a15c29a0c6350d7d42ce7558f9521654cfe27584fd0ca14cf601c92dea283138c8a0533b89d213ec328533982f60dac29e83e0a66f13a42788570a66b072478c81d297eb13c41a084f706862fd24f6c45713d94cce03d932ea663083c2e7532f809202ea996c7db04ee0cea1b0c04106c14cae30686ea980f0d1c0348c06a46301cc5e74f719ee248c2994c03d02cd4c9e28e9130a0bf018c82f5325871215e2991c03d25c54c8603d80baa63f19cc3368ebea63b13ac27c85cca6373bf4953531982e605d402b8540a113119c797908922514c5e0bb805705694c561918d9aa29f139c8a7531383ee37e2988c14f02a608a2987c155050605c2963c30d258e1372986d30d0a3e127435985c8a0ef0e0483b530d8a3e16142e4530b8a42059a984c5cf1b554c1e2c385c8a60b09ec19d5303887610f415a530181de1c9a97fc4e509ea194297ec0b107914ba697491f4a5f703bc97cc2c10cba1c9a97bc04900d941e61889078a5eb139427a864ea587072c96181d2a5e703bc8aa52f18ce21bc2977c43709394bb631392c4a5d7147428f8420a5d3139c27a85c8a5cf02cc8df52e58c6e4352971c52102d11b8e32e83070dc54b860ed82eca5bf14940b352dd8a3a193a96dce2b1c3e07dc6e252d9864a366296bc4cb06ca3c8296ac30d1da5446e88d81d2a5a72a3c0328936a5a3194c68b52cf83c6353a966c27b066516b62d684fe9def10ec77b511ba23601ba965c30d06694b261868332a1ab117426b879b0f263f7486a5121a2420e2a963c43b21c14b1629286509ddf0f841b283fe899b13343578eef05d92826488806514114b0e026817aa3ab13948ea4b618c76103a371cb610dc54b062408130921315342a78908a57f176c95f86ff0c094afe2ed91bea57b000c00280baa5770e3c058812d257343741e452b78d8244ce23b9132a16742cc2409052a0bf119482f52b59332299c0588928a567374485b8e1ca5630d04202844ea55f1684302457789ca13b42bb52a1a02246fa411c823104a007a41bc8371072007a882c13d027e123488250198ce219ac14444a989524062945c0f701ae007a92bc15124ad48661039218a077119481d468388ca1a0a8dac2cb254144c62c3928aa25b0c648da50b783c642da821c4a722613dd6019912c8f0711bc821415b88b23dd20a3c14702b51bce31484f509de17bc31586f2898b13143c1509588a6128484a512988ce44a23a6c1430e991fae23487ea8bcf19bc3358fd30bce1bba790c4031e414ab61b183c6a163127404390b08e3b1dac240871ca557045c26786a9097e1272431c065214d217642e8863114e168447252a98c7618dc4624f978c7e3e5a42ed2a90b3a168c42e52a9913e167c42952a788ce12d47e352a599ae345c1468cde97eb17b41f04be1837605925e8c49b0db11d6e5e88bf50eb636dc0ca8be0a54710c409752a184fa15b40e8529f80c6020294ec27d06754a6e0ab922b040a492a94cc2e109394a5e14692971c4a07ec70c529783c607bc72452958e5e0492949c6a90db13de62568f78a523318463d81e918b12fd65e88bf51b9e060c701528f88d6106a7bcc10d1ef14a3607c82b6a517083c2e6528981fa113a943ccc3052a32ea894c4b508353fc6049809513153ede00180de9f03158c89446ad88de199435646c584e23e0235ec6bd08ee1b127c0c59f0c092de62538b6b821a3e025b4c4d31f6e04c25b0c47709023fc25accb6916c22dac0fb8b5896c307945b04b6996f22d740f58b68a50b016c06951538a6e069c28d915297272e4c5c6820516cd4a0e0aa815305dd298e03f8a62a5030134036527f89da077a5b0c1e316c1490e01c924296db146c59cc03902c92cce5b68b3303de2ce25b6c1ed040e2db293ecb3116b207d45b1527b96e207b459e527796ea08045c24b378a6e05d259ad277166a2cdc0fb8b30a4ef49dc5ae81fd16c149e600681dea4ef07e41018b78a4eb2df459e81e716e149ce28d81c300660592934c1b724d149c627685cca4df14f40bc526d871201c2935c53702f149a629b804d02f1417e077905ea4cf14f40ba526580a605ca931c57d0b4949860268176a4bf01340b9525d809a496e29b8176891f123c242919aa4b328041838976a4af05dc00984fe9f031a747c05255835e494e026853d02ed05260238148a037197480d5251899613342f8524f8a56155a926c4cb099a182c2f845b38b6613fa920c58d2481492608684a7023d490629e85f4a47b14f47825237804a3aba90fc587041e3ca290cc50f00521d063a085a48053) (ReplayFast.packedGroup 6 0x503424f82c7125d127e23784dd096e251c7bb895d05f23df44af869d093e0bf4361891e893f137425b894705f21a7424f895112b216743f68e811f0e4ec29a5c2fb269525461f98947260a0cec48f80a50c36026c17d85a319011b0e05285a3013630fc48f846f09ba12dc4a3809b0b4612cc35a85cf07da185c4a88691071e18bc1d287210d85504e29885ed09ca15ca5dbc90f127a01cc15e8bb6a8230c0c9664f699ed23ae2a07c3231d25503647c8789125d5016a02895ea8171f3c27f540980b205daa03c66521d11bae33286eaa80b40a44975403a7a61e5a372c5d90dc914ce36b86910d2614cc35354019d3237c40f78e2aa7ff12e49fec5bd27f71aa418086d8a11312d43ec9088a7f314543485101a5d610847e683c108d244029fbc5371e0928166638cc50532333a49eca0500d2018c49e435987020d62771c5790a2e037431385731fce11a432a4d7b83c217321bec61d06fa15e26adc43d055605e6771817900ae113a653d3f71af6356c65353f7a7ee091c12c8d52a7ef328c1208c9ea7eb00340028070a7e735fc65480c71885492e006800500d948ae915924b041207cc62253f18bf6498a1c3c68d070e15e26cdcd991b360c7c6bf53ef89360502805c463201548c60329230a7db0c4c33f53918eea3aac0869390a7d734641468d0ca7d3060c0ca8e04a7cf4f8489083fe8523348c67082911a194f9660183711d294f8e1b3838aa7c311c423783fe87330e641f04fd3801e005405f4f49824e14f406092070be217bc7a484e51fa54f7e2fe85ff1d4d4f6e00293daa52b4a543c553dd8bae4f4a9edc0851f794f6625884b315d94f5e7b3879909a54f5622e909c96d304345b4501785fa0cea7c4ceb71cff44e40674e6d8632045c8708ed3089a42e40a04e698066146c0b343cda0220f326f3c045004603140354c4d809201bc00280be8f3f3e246264427884e1e7a1bbcfeb202e03dc0a040ff88c610bc07f83769bbb379c6ee8e6d052e39a26f3cde71bde0a3473f4de785160a446f34b818fea2e029e9c7751f2a0f2a9e8cf950eea178c9a6d34d0dc14f062c3858305d94eb632b928f0ca14d8603b809c9bc737246f1818b1b653e269b08f8903ee07e46404f89a6c2319c1018f88a6c3081410381fb18c531369b08c4d188e08247c44c4d83fe31329b0cdd1189e07f46f6436d8a820db2892c6a31f7d1ba63ba8eab224910b606c80de879f100c203865687970f341e5842d218904ce8918797275a4f02098c133026210bc218847f09020f3c80886e89d834214211879726c11dfe1c780b109620254086812d0efe1ccc39b876f0e263b02375c6af0dd54f3e0118503073e4f361b8834aa797084c97153c99a1e345c14e8cd8a78f12f43248f7ea71f161c7945317856213bc3369316a6c304cc098842726c1448e3ba8eab2245108e39b938f0ef6108c1e653c189a6136423a93c088f342143cb8478a257004400b80ba8fa3192c23587d09f5f0bfc7d744a98cda44aa22ac4550951431e25690c69a0f100c683520580364812836c45920d93eae23d8faaa78b0e542c953c38c923d8a86ec46b21b94bf63138656a5831e5c215c307085543763248f6a9df310e477c46e7860e176437347c985da0adc29e8f4c88573aac960842a88f302c43e484d908f211d4211813121ba4bf29b4c08526d14f06213877ea58302bc96053ad88f2134a3bfc0b10efe0f2a3e4c4d3210a1e5a1e4c0b108b613541b1879707921dd43e452a39e4e0baa373c7970dcb3aac7ca86e50dce1204951530b8a4a195a7dec22f261608a217bc2f7275910ae7ca8eab060e10ac7de4c4d840231329dfc6670d2d4ef63cb84d2a7773e040e94a05921e019450253b98a361c8a9d5c41727554ede28e865686ab41841aa8168a76b1ac43598f811dca199c34a53b386860cfc1e253b18d760a64360530f850a4c3a9d7c69d0d811ce61838738a39318bc7ad47f58812101c14447398d3a472439c87f5084e3f148fe4739a3921fd405a8738a75b167c3604fcf88d63f3a9d5d0a5078942163ba8eab016204cc098842f21094ea622f91fc8943117425053a784ce03428c0c40523014e960f88e1ea50b023494253a3894a3d6a5b0c4070ca91b6e2e386da894312845b04f9b88ba3e6c554502f899640ba1abc35708354e8613d92c8a73f02d44aa410780ca041a9cec3e30ae14e6e3af87aea7330e540ef51238162448a9cbc2c320b124160328904a247448c21783cca72b02bc431521580ca03421e4c7371d561dec3cb921507914e4e25184d70f2e3aac3ba93909fcb13fc7728fe4a7230e3c892c0b122494e3e39b8eab0ef61e5c90b538d8db21b5c2da8654a4930bd4091513b894e44ec9244eff84d23bfa9c5c5e3225d40d61b5844e8aa7154c81a538985e6410a828c0ef058241429c3c0090036037a9c2c0ef23494e0e7e6842108d23bf22f3c5e70dd94e061038d78a6ff00f40b0537d8f221d8c1a7537b9ece3f2a5f9cbf30c0d4de60868368a6ef122c3765375860e04c29b9c51f0a3a3f1a3bfc77f0e7604b27e0cfc120794dc625982fb0b464d2c81586c0a32704348c9536f821a1ea29b5c4ed0b9519ee3c9867a9c33165494881f504023862767c0ef1d9e04b27cbc2f726d512ae2558f96a6db25744a1834712994d2e258809b02451bee37d813086ab)))) (q (q (q (ReplayFast.packedGroup 6 0x3f747558f670f3645544f48eb915422a541f28ab08a0b12b408f444b8a0a2aa42258ab10c5e18fc8038aba889714145548459089602ac499887710e63aec84a87a30a221c5c35c8a950f6602340498a41212a0d1431782fd0e9227f243ac2450dc11ece06687b300c2019402e810f022246a235cc9330a0a2aa475d87990ede3d9c22c84ad012a456c08e82f30d72279c55d4505889602ac49988751562117c205887710e63ae43cc879b0f461da47ee87170a0a2a5404a80cd00c2019402e88798ede3d9c253915b222627a4285834d021e04448b24505881618bc43b8873073a3d8c5458065019a04040818091011e10bc07680f101fe00041b985050eca0d3a43ac4030896133c317887510f2119c25a92a71e5e00fc7a981430e9a3e6c55e8abb0d72045c7fa9093282a02dc55085e31b4e0ed49864f538c5e4a9c797803f068a112c499887510f23d4c08e877d154202dc94581431fe93e6e0a18f649ea724cc3178095152a3d8c545806501262904225814305fa2f2c1f28c4c889725442254f1187d22a2a4a8c11712a11df639587710e521da43be8a951ec62a2c23180651ea51df625880950ef927f631f8aba889724cc558844b155242541a284a708be135c3cd8fdd0c5e0c2c84f80eb0f0a040c15d805b00ca018c54589fd1e223e6c55c4fcd8202040c33c80fe88970c2c84f844d089643a455e444b95620c2c84f80eb022e112c8d28ab89e571a749e84699897a1272225cab1089a112c075843d080624cc253862f10ea21e47958695283a3f342988699097640bc3e88ee48d330ffc34c8381083d50765588933094e117c26b8797283a2a827e6c3e109120e4c34c8fcca843109426b541f897e171c9fd541d8bc6506e05993d280cf09b40335375815e4dd29e1d3c322ce2a541a29112a8330b9c17681191e4d450e086809522854a7e9c88724a403024c9004fe18126034a2c5c58b07353cae15d929f28311a665588a9512663adc3cd8fdd08be3f8408182bb00b601940318a8b13fa11c4795856f0d3244823a4c4bf0b8e1d22a0cc2c7059627f2a0bc3b7242550561ec85f0a81b149499482e723ce189c3d593aca80b149499453778cca4ddc77453cd82aa054415853b18a0e4f329c5c1c50ae94e2674d8e2b049a384a8adc09522b61eca9b5c7f5093947261838f9f1d9245224f6c63b058227b2887d10f13d62642887c67f1332261c47790dd132a119432e82c123924dac0808065221e26241f780a4a6d71c6c38087d70cfa3fb43178989254e3d8c1a29113131547264c983f507da0fcc4c4898d1316019408087190eea4e2a887c06500c6262415983ef058a3fc463f4eb38a9e3aca4f5c4a713d6265c8e492e5132927ae9b5910f13d54dae22f82bb1d7213043cd84310f26261c81082c7133226548c5867d131e4d363178ca4a393443c4f582c7130d443e1848986994b12f47bf49eb89a205144f58d93057a261c159827d194a264a4f5c9eb01860ce24f5ceb90f323d9c7ce89870666129c17982ff1f96265c4f586bf132a18bc3348f54994b23bc1358eb90f3a1f043d18717269a40a44cc85d91fe6151465280ab10c6033c4c483e31fe1329675c87991f3a129c6528995066a0bcc17f899723921a42652c79b1fba1e5c7ca845f217e0b042408ca5221e04029a6c8ef018226340598ca89ce30a3473845db8166176a45fd2a9117d021e04380bea5c34b844ef863f13954b8631b863b139942de61b80c5178d417e2a889409e7307d46dd4ded89c64daa5f2cbe50c7623e245fc8bf0c7e239a4f9c54f0586417a200c3630986118c20084ad20da040c31787190e3e1e34776865b13e615143474dcb8aea15cc3348f389b83370485e90b71c3537066e58ded03d237027bcc45901de04343e1836905323de2299c46b097a14ca8e6ce811be206047094f719d3a19e474b46a38d463dc27c3c29d1bad39961498ddc9bb33994147829b1bb139966f082951cc92ede0de8ff894d70c24758467f861a19fa4afc01f1e364b824aec4ad0241256e9cd85588e7b00940a4873d1d5d256610d8f7492af143c103802892a3050c8e643cd8bae0f34875492f8eea3e549a6491f858e19a415a490f8b46167453548f9a80a127c4ad88f905fe247a47cc49f12b624bc47c84b912ae127c4ad82c11d72038c3cd8d1919a23f747c187db065e040448781a31a0924be4ae86530c6e0be474e48f9893e256c47c891f8fbe257247cc92f0612127c4ad82c108ca19743548f7f0db218bc28e867d0caa1f543138f4305d6045c81e88f88fdb12cc17b46c39d063a4c14b8df32652349224fc92f093e255c22f8f7d12be1b0c47c878901c6129c3f6895d0d3a47f417c87991ece3e7408e86c112a20cb417e8d050402247a4a8c7ed12ba251e17c880981c6348a3f6c669058e0c2436188f901f20adc071811705fe1aa434d82ed1df6348c67082971a311b0e36187991ece127c4ab87ed27120b1c403c30906691fb6094849f02891b0e24f895702520b1c184845f23fa257417f8561828a0cd224fc809100e11bc07186c312ba12e417f86a91efe1b64320849f05ea247c2d88ebf0cce24bc16386971f0215845db449f925e1b0c4ae82ff093e038c0a188f91efa257c18483071a351b0e24f814311f204347be895f09660be43d4872f0fd224bc8e491b2893f) (ReplayFast.packedGroup 6 0x1e6051852d068a07d40f080790372069c6ab8c33007241846ae828f197a355406ac0db01bd01e660b834503d207d405181490a5a2f0c02280790a1a052c0f08c3101aa0d2c1ce80a481ab0cf43ae86f501aa3c8c65d41498292353c29681e1034e30cc3d68c9e829314b40f08d43186e328c6a9814f007201ec02981a920c235cc6be828f22da33046b884e901b6007a051c17d0a1a0d140fa81e9182e078465081490146350c61b8bc51aa600e45d481a920c235cc6be86790ab2444466040a3994205240be850d068a07d40f08cbf034e30d46198c9f0ab200e403d87af01461d7c7eb4cbf982e353a650c50d068a07d40f48c1703c2092c65087af0ebe0d2c1ce8cbf1a7e069c0528c309a7f02946194cbf868a07a46bf4ca182fa14340f085591942350c61b8d53007206a48308d730cf235f2650cd4f186b06e40d38d57186619e401c90611ab92f0e61a8bc3034e2f0261ac1af037634fa5e2c1e11a8630dc6518033226d05260be834503ea07a460b824b02922ea46bf81bb1a9d2ea60f08bc117362ea43d6c039226d05265e281490f592f1628685570b424ec40a4875c8e8f0d140f98d988a0307848004345982e35040f083452002359a1a2c595182e35046508d61218a05f40dc81bd1ad2140c0d38d510a5a2f141b883451ac607843a38d6d197e19e401e85010ab230d4888c7af0ebe4442862cc171a8207849bf8cbe9b5312ec0204d61982e35042ca81e11af2369c01c816103c2305c6a085951af2369c01c8d6120c235b42858ca1178a05f465f87230a36149c6b48d6706e217fc88887630f6243146d484dea223009c1b8834d2762102c1ce80e7002a3d1a879c51b22d943160be81a9038235446b4852d06e217fc2ab4ca1982e35042ca81e1006643146bc8d611b4e43440d58d51047e44dc65050d183c2431e0198160a18b305c6a08f7583c23dd2025c04b00d9414e0378fe1801a027a7ebc39d0695332e0d88fd6982f07bc6b7474783c241a4292916d182e3f8466541498e8e05227f0c1f5197d36867f08c39186a07cc61f47bb8c321eea5f0c03317c135666ac8d6f03da353a6cec68f0cd2363e33182889acb363c6a082031ac9363e0f881ed1a91256e27a86568a03078483487230a0214844ad4d5983c24884290872319a1256e0f08bb7004600f46c7816102fa069c4ad81f51b4236748298d590a5a011c2ac87af0f621d7c383834b012e01aa4adcd6b1ad2359c6a893cf06e214b44ad506d8d9a4bfc2e84fad81263eb2829cda106e236726c7c1e120a600f4391851b0a4205840dc8d8ea0a700f40f081f51ada1c8c28d81611ad206e46d4c6791ac5363e6d48d8f1b413f867f08d6b03e236527f0c20903ea35927d8cdaf1b4a19e46c94fad8136252a7cfcc431afe079c6b74f53a736137a788c4f50ba1104639190610cae4eb420892089c1307840524d799af208040fa8d609af335ac0f38d789b4f30dc61f81e91869109e213900a957b3bcc20f43cb8e761fdc39b877b0162175c1e54abba6ea3b247cf4ab988e24342558c4710cd20b248ae4aa98a260d34550d14b028d1e1e3c38454808301049054a958606466a29ac40308d60b1c22782b70d2e14d42b68f04951701940664a41a126113a4fec42b0e1e45da4fac5e328063aea4f3c62f0be526960098019017d115e22b86350cba3eb2499c4b305f6447a43bc2631fc121ce26a85e30f2e1dd47ca90c525591ece11e8e088f0f1e043ba912e8e431994870447d8e421b021d3c72b0e5e1dc43f486c10d7a11f41d3477d847a384a35cc4b325c9103e08b849c827b12b420740ed88b2431a040c0ed011e02044d280ef0efa1ae409e91870e691ae649980650d711df623186b987de2a2a09ed111126503b64998081134a04340778a9501da2a2c231806513e903fe04a93910e1e4562076c081134a24cc54a808f021a1ae44f44081811e02044998143022e0c2c7fa813d087a03ac0558f9b157612cc0768aa908b2413c207906d05761e1c3c580650e261cbc54583ef152a025408e89fd019d03b6047874d157a050c7fa843d1f362aec7d187df1571023e040893310ee21cc55884a708be3ae43cc8f670ab63e742078aa90efa2a544f381170616023c5458f631ea203fc08e8fcb0126290417e80ed0d7e2aea07fc2f305f22aec076c6450d523ac4175408f9d721e8c38b879b1fba1da422f806502060404075842f01da03c407f909f06e6141c05587b30122023c37a875d069d279e5588eb90f2e3aac499911113491df60408ab1094e117c75c87990ab6103c5548505126602547b3811d0efa4f0c86a8ab88efb0be455d4505873a0ffa225c02f00de048e00680a0810324cc22589a501de043404081231562129c75c87970f323aac7b38fb0824724cc04080651516112c4d2862f02460fbc54a4123821a02540918aa90a0a1ae639283e927222a82091c10d254e0d144f4877d07d22a82040c44b134a0434077862f12661ae455489e7152a02049538345222627a438d877d02062a842318f10810324cc4f38a95012a12c422589a5021a03bc55881451d7202043cb87990f460aec7558f670e2e414c0919239060a27f6179825f0661279e499844b134a1ae455480ef0c5e3d8c5458463020624cc22589a50e93043407787191d5643ca35cc10d01de116408187190e36)) (q (ReplayFast.packedGroup 6 0x292486a8fe3115921a617f86a9067e002c27d801d09d21b5c06f91290ca9180e30188af11161ae4458482ba40e4d5a301c88b116221a45e1901f1056180c45a488b90d23c5c445882b204222d472388ad1d9312b41838f78913313440a2488b9f223c5c43486691c8e22b41a184051d92050c23888af111642541a392ab11313e4678b88691cd30b1c40341c3838639a278bc8691c8e22b445984e909f6195c8d991d1115d3c2e3348ec89c8f11ac43486691d9220ac19f91671166391c76bc33f0016007406f91289d93133c07c92b09c8f22bc2528f7d116a2dae1838b6a9c1b043488b9148890b12142438fe698b3312c62c81ef18f52f462468bd09c031aa49224dada27248523e5c46505821f2a6b1cfc10239355617f82fd0b9d30ee04d8093129d16b62dc85ac982f3c0c7e44a85894e4164540c431098129fe17c91351d7129f6199833b02724cba53bc20b17c1297e0638b9a94a7294c19f916694a711ac61d46f38de60a2251dcfc51d7128e60c98e04924f072483881d2923728e40948927062a305c7bb8a430fc20b0448d4a39924e0c5443c8a53123203bc0868a5f14861194160903d0e321c6c7558f6722aa27a451d83e51471297e9e380c294a7261c493c927205224a45e18999021a03bc057812d0e661cdc7b3871314a627a45304a5387de0fcc52a886314fd013e02787d900d9293e0718d188fa70d8c2eb91f9217d109e032854d1fda1f4c3ea8eed1e86109a524c4ad13d929160c08e46932f3b249ba4927862a21e40618c1721ba0c1c49390b30e320b04232903c924f03bc492810d08561c643928d5d13d2355452848798fc245a2430c46f10bf19a42b682c90d2d1a7ea0a8dac862b0c5453b8a49150a29145e18997060e0c5453b869f15020b045228bc3132e2924542846521661c6481e4315862a265c82084d1149e2a047be830715090c5618a8a81148a1e2475c879b0f261e64253845f10c2217c06189270816469416080f121a64204317806500c2294c7b1887914bd0c5652289ef01560c543c480f9099e3ae43d187170cd2030c4938d630a6a429c53e4d63924e018c0328d630565368e0a187e09b0b19b414282b49afb025475b8d6d9dae0472532c283123d293e53b9385132d29268148a448d3f35b40a18997124e03bc34f8a5307ea293a34fc10d08c6357482d871b14ca3d9c1f28a488b4f181434f86a10b4d35b6493846f09ba12dc8028a5e949f0fbc53e83e9149e297a214c69d0cba0e3c87585d7085243f248ec76d074910a621487ee9237489c6c9476b92360fd448e876b022e3ed4040491d87ea1dac48e8d6d0e9a11b47b28a8507de0294493809507d229942eb91189adb24742ce846d1eca0fbc1fa9308923b24743b54a4b8bb2430248ec3ef0f1228e23b5c46d1eca0fbc3b58a4b12391dae2368f65123a0fbc05280ef1ada04343f08c43012a295c22c876a9adb11b47b283ef14be0fd448e83e914fa293e3bf8a64923b0fbc1fa85cf124624749a78daa949702947f88c42949327a452f491b92363d9423391689237246c5298a491312293c3f08a4a949f4664317863514a246cc51b4a4994a61d3452a87e1149635b45248a4f098a294477484b707f1292648d83f3200a29226b6cd6d07da293a6b6ca530bee0f946b64d719ff63d926b6c5cf20d629226b4c10d1f71305e0a18c17132d103625684631f2210326b3c3630bae02c48c691549ac729145588a529ac3043494f89e89abb118c7fe4d5786364bc26aac3ef14b93546904906086db3c2c1b646fb821a02bc37d42e985d20bc2369c1b724b91076333855f0d2d00fe25e840322ce192420e86911eaa0cfc28c803f270e111c3338663085a13fc35386d29a831a9478b914e9a7f36048098d8a999300c48734cc180624bda403c2ff100d32fe01393b08df709ac04a86fa997b004c00e80fd2561328e2358696994338340cb8e00993f1a343ad4c9da0c615d2620c2a924cd30f6086845906d130ee8b38649097a148c8574c3589660be43e1453f82ea499c29f86f09867487491986d4982f030c0a1910e978b0c1c9bc4bc382861e225e0c45f00c6099c05980d10e1e1c4c3ba879d242d2ea625891428f97043407787ca8f5b178c3c3474781c63402369cf030da5137e3ed83250fc10ec628a860b0b950d16022837100d6471426f41bb8b02183c2e64149876e41da06ac03b0761008660b8d4f004214046cf4021868a07d40f48c1703c21d1c01080d51a9e052461b90f31aed05260dc8bb7044630f206acc171a9e00841a281f503c2052461e8d8d007241846d18cc901aa0a3c6c24149868a07d42ca81e100f22edc6d3407983c243ca010c747068a07d40f48c1703c200841b7837100f205246a18c31178200dc04f913727ea32741258bc2829300f40a48c3720a62f1a0a4c03d12b22e6c051d0bb013d01e601083710e8e0d140f48c1719762ec44ac8cc080431d1c1a281f503d2305c01080791a86088c61b407980421d1c1a28cbf03ea088c03c831f187501e61248251049e30cc620923d181d00861a281f5182e078403c8021004e028c5e18149186244dc1258c9c8293028c5e181f50376092c5d440a383ea07a46a18bc703562f141258d5280f30d140fa81e9182e0784051852d00f2350c61b8d53007206a48308d731afa0a3c66080d51ae1) (ReplayFast.packedGroup 6 0x1ce6005801d01c2404c47247338032004c81e88708ad71de43f887d288f3034402580190026045c1858733017e27bc2b5873308f221ba399c3170616012c33b8019002602fc84f843d0ab9172699d80df084115ae27d801d05124aa435482ff05d5157619f800b003a037c99d841e88f3012c22e855c862f12f4445412d9f8a2232068c04b01a220c422e86030016007400c8013025a20e425284d70f2e3e544118317205220ea18bc5e3218104b6005801d0032004c096800b003a0c5c4138fe301c205146684317a03620c2096c83b2052208a068c0d11dae20b207fc4f709e217bc96a40d181a20fcc09680ff107104b606883f31066102c02586770c06002c27b801d09e219fc07083ef0bd6401207fc04b106603fc262883a81ff002c00e80190026407c41140d18816012c33b8603001613dc27d801909d220a40688787104e0fd441987f90142025407f88390b9221943278635191d03fe414860301a21e1c41383f50ff2025400580190142102c27b801d09e219fc07085eb185503b604a8c9281a3175496a80fe8097180c3bd804b01a20c5c7be883b01da0fcc1fa8829104e3b5c3d6882c81db0c5c02580d10ef63df441d8603001613dc00e84f1002620cc2f585d701da0fbc413806f0ff23b5c0708065177903b641984f709d220a423c86b5097204b47bf8837021618bc07687f888f317244328ea688a7466440e4423908e1fea1e4c28920490c5e06880130096006405e86030016007476b80e1016a326a096c4c90686101425c90da81a3034409688dd07920c5c43843c981a21dec096872111b904b6068804b10620f2430180b501de043409684019eb21cca1e4c0d100961dec4578831199a3de418388308097012c095c019002602fc4a8404b81a21dec005801d0026202c185804b05fa04ac433827b0666236406f82cb05f221240368063177104ae068877b1efa23744058603001613dc00e84f1119217ac2eb840107920254095889c8803002c00e8019014204ae82c812a87931dec005801d07f641640708c2a809703443bd8f7d11ba0c2c4058603001613dc00c84f110b6027c04989a5213e012c46485eb0f6d012e22680eb087a0344405877b0c06012c447806507ee100482c88b682674f4c9de412b81c234ea07fc5e31075034639c877b0c06108c41588b101a202cc09585d50c0603fc33290e1060a3b044148839237e449c9d440ff8baa180c0998829107220ec34e80fe825704ac41c86eb026223aa095c45302561bac41d412b894a1bac4558479110e279444b845b079204ac9c9445382621a7441485e301ff128c1c787f3125e1b843cb942081a322c421184d10c060cfc1a083f708e215ac1c5805b01661ad40688829106e128c22984d7012a1e8c38b80cc81a30cfc8b389f51d7603fc3cb87a322461c5c2ea80cd01a2024c12f8fc910a527d607f889a916313441fd48659052167441c482b8ef61ce4415886510cf0c2c08b84fb003a006400986a905fe0bac81e828890cb414c442482b8c06501c8298867110e12942698f2b0f2d127e0498c2e8847180c40284a3105620347be881d0846045c18584d30f2e1e642ad849f1e56206a24fc33f09f600748b386a905fe127c175828908aa27943ff44238c063df440e87f9026302d42f18307084604c2415c4d10bee0fea39cc77b10560cfc39c881b22ce127c43287f90c0602d47be89f510391ce643287f90c061ce47be881c90cb0d0c20292ab1036117c8fe87990ab6056c82c849e90571dec45880131056006481e905900160074070801300de41f443248b18ef620ac23883f11e16020422f86030ef6134441584711e16333426b87971efa221c2eb941a90571344301800b003a006400980bd199a41640a280e1176211c41f8907711622cfc332882b197941de0588ca89763117c26b87971d56002c00e80e109a20514009806f176203bc08691549763209c0328bb0a0e30c148a4506b8f2e3aac44948b19076180c27b84f10bd622c44195059867e002c00e80df11d312ec947489381de04348be4835812a4d223bdc013003202fc301881320d641c44a8883501de043409687370ef641dc47190590efe23a445283ef25aa224c2ea8658a0ef204c1f983f5114a451c4495059821a03bc409906b0c06238c3bf8d6720b22292838c0ab0162254441a506b8032004c05f906b106a27bc43e506b9026234430180b101de043484d8eb8a0b30fbc44950538032004c81ec0bf13dd2a161618a84a027180c27b84f10bd623ac2eb8d3aa00b4cdc6998d3b0a9a175c44b4ffd8c6a22da7f6c0b5196d3f8e23484bd067e002c00e80df08353f5e47c888d00ca03fa7e4c5bd0c3d3f1631a8894997302c465c4fc19c5639640f48e989f2344a483492a69f0f02cc9d3484780ca018c423404b88e20cfc00583411f6615ac165804b07153366032889499af4a9466b828f052a336278bd29b2455391e6ee8e471f0e3762723cddd0532376241bc33f0016007400c8013105a459c41b4ccd894e12cc25688ae916b067c0c68e04898f03bc26348b380c6300a457c33f115d22c62eb8ccc915f23648b388b691171aa444548ad88d619a4958488b899e045c8c04603911622c430188b3116a12e425e88af21b222b245ac88b1162180c459867f116a21a4457865d067e002c00e80df094e))) (q (q (ReplayFast.packedGroup 6 0x1e6c06291868dbb142c36e45e78d5e179a23ec59d08f9019e0498066826b197422e8135108311dc4204c679116374470e81ed18cd372663b8ddf03da388a6dfc28d051e37ea6d3c1df22e6046c24e4d799af2369a6dbcc5903ea081c6df4db3899a077a6d6d0b1028135c66b88dad1c7e0a346e94dad85360a3c6e34d719c96372414a8e3a9ad70b2c7c086909ac312cc8474d5ba54e3b8479744559dba1152698c32b1afd20de18c88369a5301241ec8d20869717e4931402b8a1a00ac1a547958bf21e52690c085017d347e284819d1d5d345e2719270999b219c0dd462d8c8218b265ec3cf0d1d32e60108c3f1ad607b46a54ca3897640ba112c521044a1c8a650c4a727ae047223ec47f090211f41d248cd8f96233264dccf9048a347a647c1450671320685285cb0a4220ea627c46723d110ce2199154988b3964659823f1c2530ae0bb8c1f800643924add40512b530660b782b69827001485d4bf5a58a4c6a15cc54105712ef6032923897630d0402588530bd20f825d6c26b1a0a181c1979072895711642554b698bfe393259fc2c10c76345a536c2c714da3daa55ec5190a2e3f1a55dc2c123f52aa66d6904a8f071994237878314db145c34b4a4588ce3cda4fac6370c7e2aaa4d2c64b1eb9256e3d5852527592416290919691d70a647c648c98d9a42921acc51906b1101e0a98407080a161c81f48c78396068415948c58552499245ec1ab24c122de28481850a5a155a457c531115d22c631f863714d922be20384050a2a458a453c60f0b0217ba44fc1af24b9227620184092435226e21a92ee912f0794640489583c207a43918c1a9123224444a8c5703e6318a44ac20903ea386a448cc671c3a07c4729488f9c324a440f38e24911b3864724488b911607e410081e71b85222e4448c4f03c63172444c1e903f63112443cefd280a3f1a437c29b1ce121a6086869d1575219e27184e50bd9219675d84d51589214e00980190175211e9608eba87b7132c21f83db093920e69e4883919b60a6c690483b907637646ee483b9cca391a41cd3c9052e0a6466f452f8a5e1cf2171c2e3253120de08b915e906702bc9cf4831828a0cda416c4a508ba4124860473384e21cca415c371069920a630a91c2904f11346ad4823895a3de203dc07b27b520760a88f48820f118c0834147805a051a406c46320b5202e0168aa8900b119c84447398a261ce23ffc2131e191fee0a18d70876316041d8413d88b204f23fcc4a727b11fde5fa804a844f089c9214591811616423e8c4bb0fa11fce1f2804a8fa73c142768f288f6f11844824171a79a05c21aac4bb06a9154e23085528f5b119476d478781664afa266c11b09991de625a92ba8e7700f406f4739805a0d3a358c6e12022196233dc4e309de199c2b18ca30cad19d6086920089531ac42544603a4662af20a3c513239e051a2b5c50f1d5d13160fd820118610d5e25d8356834306842628de3030e063c6e741a1834232840c9819b1c0506866d98db1034236da262c17f030a291223ccbff030637a2236c5871e790f36272895a82634894670412b984230b41478c1e81ff143c91b40d1894e2da2025c6030096034409880ff02560f3433b855d08d21f2c46c88eb20362252095d0290c06012c06880ff025621c2229cffd11b10f369549051116e23141a3c4a714fd04b625d93aa81ff012c096862f01a2180c1a380ff079910a634e840d81de47221e6c4f709e217ac06880130252006405e810d0262012c301800b081a0fbc03783cd0ffe203440e84610a9a15ac32e867a879b02c42298429079a175c66c8bac885310a44484453912e10a6230905a879b02c41e683cb085e4552206c0d1021a04c4025860301de10348aa8d610e76229c3bc88ab0fee4302206c4c3101a206c402881d096610a21a3c3f307ea119423c838f1ac21ffc1b180b52572224a096c33f254e04c409683f5068e1ce480f8884868f180c02580d1026204b41a38013025200641fa80bd09d218d420692d507de464465c880d1fb62012206c40d0096034409681290cee11b426484fb09e219d465e440d8096180c068812d068e18d41fa901f08a618d48cc84c510190d1e1fa833f254e043445e88f910de407c46383cb25e504b606881310096180c19f92a7068e04b444691990ffd0d1e19f92a7068e4aa4005833f254e00740708677081a1eb41f993370f0e23942a68d308f5b4664402478780160cfc953801d01c219dc99b80ef20ea34a41b88d30881b0cfc953867711360fcc45e93370a9a3a921a3c33f254e10341a387cb11890d1e005833f254e007407083471a5110361ce8fd70c6a10323bcc89f0bae22aa23cc80520b62222098c0d1021a11e402586030cfe3ebc3bc845d094e135c3cb81312726421418388aa826319fc098881c8ef3002c00c84791f5e028433f801301a204a405e87790c0613dc278889d1016237405880950bea178c609477b984630740fb8c188ef3012c25c867710d111e602580d108f21174301906b09b11cce04980ce88f313dc278867f0bd60bfc35480d10e6611e446e84b90dae3b5c40e862f2332231a399c8c909721b5c76b880d0c5e466445e44798c06175c06881290032004c05e8fec825703bc05a93d481a304ac23c873301a1103640d88c5114e225466c8363068e1032095c12b01a1) (ReplayFast.packedGroup 6 0x1b92432c093249100d647c803515be117c6e746e59cae26e21e5c3070dc9019e03388f9065a0bf40528a570126098c636406780ce251c572406791f22a4401a8adf094e019c57083cb1cd62b9c269879d0f822194571866927c2469c34b4865806a2b7c54884a700ce2b841e580e30e730b0468c43cb9cd62b9c01a8adf05761f6c1638a1126b62b8a033ca9105fe0c2401a8adf094e45fc47c8a1100ce2b8c22e83cb0576425a1e5ca9106120bfc47c941114ae029404982f51909019e47c803515be129c16389e528222b144328a570f461c5c033427984e2024c6304035879626e44a883cb1372050c01a8ae10e9a3774573403591f20f2c4dc814307ea2b14918806502fa2f3c22580351886367c049873914ae353c13c803321da4fca1e5c8f907962b94200c10d015e100485043cb8ff626e41e58ae107ea2b1447c83ed101a2b721e5c8f90ff626e433f8ae707962b1403289fc87971fec4dc80ef0cfe2b9c1f48add021a0f2c8aa4e6ba0522a4272bc789152137de4e78def815e4e546edcef121412a86119822926e64c1a497c59105c51f7690490fa8edb12d42338ec5157a356a1d0c5d70d3a12bc2ce838f125e1db43ee83a0910f482444392df270510fe275933f1ab50f6e23392e926e6356a043c055087e12741ed80868e732a8439c462b876e44a2207c4cf05121fd4315840e9ba7300c6f8819d1d2d2ff67b686d4834307d45fe419f833e06826dbc45f210131666db8e2518b207b46f24c6b9ba631ac0fb81f9190531ae6358e569ba737bc6e981fd18a121be6ed8dc703f621ba6edc28d051e37da6dfcdbf1cd6377c14d8e749b8f31246e382011bb53a4644588c69b7f36fc6f482951d21370e97190610da9029e001800d014d28e6023852d238d225e44b8e59274a31b21a2c0270689225e44b8e2b03fa317a0cfc19f1b8649a451c8e4d02fe384251cc1811471067e6f48dd5033e061c5ec92691b7137466e18de91baa067c5ec4dc39b862ffc0c98bf69b8706648a84a7ba5b629ec9a28e5894f729ec0f28dd49b8337047958dd103ca07fc6e14dd19ba207cc6dd4f2b9b8242f410292b29e1b01fc7864f1385961a42714cf5702c91e060779027027a0aec3c083331d5641c266ec46526f1191625e86a50c8a1b5a1aecc13002a001425e91e919ba11a41ae4cd5897a317617f929298b70c1c585489783ce079464248919122316c62e81e7112d317662d8e2903fa317262dc1ff040207a462d4b5d96ba3352786c02f014d1a6620186989ccf387c0fd8e349c7737145c28dd49baf12b494a8fa096c738ec6eb81fb1ccd13165b184c51a9607e461f4b639a864e0461b488b91162d8a757c03324e641843484cdd897a1082633ccf51a060a3c67b4c5799d2080460d488f911e079c0fa8cfe911f30740f48c28911b223c4464c479aa23f1a4f8c66913e20ada5c2c1e303d237e25bfc1e303f2317a5baceaf1ba9182e2c0860b1e612d8e6338b63040e3ce25b1cc4703de315a5aecde303d23372598cb5d16c62cc25b9d3eb19c12d8e5b181fb16fe0a345c24b6396ea0a345b94b5da4ee3c345b1820116b93c36146820716fd3ba604982b29dc3335467b828d19e93b7600a8007013d3b6e07791fe9d8318bc8d94eaf9c3e07b46364ea79cbe3a961038c6c9cff01fc7a34e7198a637540f38dc49ccb00c406f4e5384023792725cd3d1a320a6c6704e47a2123fe271fc52522d9388e7208e2703c607a40f38de91d1a411c63f4e1b835a3fe270cc9f1123d380e0f78cfe9bc733c467481fb19a5358e16084651ac5365e12f922303f607e46484d91896a119c20184c90fb201bc1f783e9070644a4609842d2299361e6d5832d1cbd1bc618683368ae73df418685731e0e19bc3784d8385ae0eca6c0c06512f1351e18583349a8b45ec75c4d3f9cfe3ae2654c0af122d29ae024924b017d0a6608b82ec82270fa42f8410782260c2418f810704ee0a4c14c8d47228a281214cc29314d63d84273932919510a4e1498d3f1b06330c14b82991a8a50146c34d3f851a0a3c1458d971a92501466342939b16360469f8293198a50146c84d47940a4b7c6a34d9d89de3c4a6a6c2e722e20bb26a3ccc7198a0a5c65d4ca99fde32a414e82991a8d32a66c882971a991b6e35484bf0db525ee3f385178e5a04721c5c983060e28d209ac5170715044e08382fd0669041e13d827706520c8c98a8107026a0b1c9bb8ee924b2123409d80f7220a044c245846f23ce40947d58d211e4e367427384ef07d215d209ac1070fc24c5413b9227205204d4329897b1446378c51a497b8ca60c1c6548de30f1225ea6f1c63f1b5d32a63c48982826b04d41948323020e1f8425c86d70db2083c2e186550c4e0b9a09ac10704ee09ec98a87e1244e40a415d848b0936120c7da86a9026a287c51187df144104d609a898117bb0c1c5194135826a1a7e4c287cb146904d6183865d130615ec8324107a62a0ca413d827704be378c15d8e0324b20b1c5aa8b57026a26145158917146602bc07790d91952041c511869f141e3c14155882d88d24d6209ac30712fe26044be85d921b22f74416813512f616544c1862f097a17ca701d0291efa0b326f1c32304f609dc89691db0f12378a34fcd5f04ae1a7a6f1c081140237762ec869e9bb312ec2358fc69b9f03bc75c909d2276)) (q (ReplayFast.packedGroup 6 0x1aa408b82ed22fe038c50e8267185e341410680a4800305bc1a6867f00de00d40678001011e01bc01a88f9012a3ae43ce87c10f461c5c3cc876f0f2e3e5422f84b1155e430c436886b08fe1204087811104d617647f983a51a7e034c37085030b3202b4030865f0cc241fa000ceb90f461c5c3cc876f08be12c44f780ab11f202547c480cd00c2019402e826b117222ec00044299dde0fea067caa700de00d4582816f069a23e404a867f16160bfc18586a9022e0bb40ea89ef01f202ac13585d9019e1c3c388874f1f2a3d9c12e89e902d6120485f86e1160e196c16382b6869b05148b4416f82de2ab40b7806f006a2a9c27988f882df01bc0b7803511f202544f780ab096210a475b845f0f321e8c3b78717019a0184032805d0d7e23044618001a186444c23f810f02220e94000850d0eca0d3235fc8f9006a13ce17c8d7c885301bc071803511f202542588b0905f2047439787e909e62c2c34e87df1eb61b04583862f0b3a295c582416f8d7e05bc21489e5155d1b1624b849905d51afe184816f08523ae43cc8f6715c62b9c1638ae08d633e747b3934b090224ca0b7c42920523ae43cb8eab155a05bc96a85e9086726844498a9c82df01bc2149029006a3ae43ce87c108be2684040904101de05bc84e4429954e271c0868b0900de00d41848429160e3df41638b0b0d3a4dc453482fd0ac110a6077810d161240a4572416f8b3a05ba12dc489092e1b5a0b7c24304b61812037c429086605bc25b86b10ff61aa417f86d9283e23e41de806f131d1ac6214816f08661ac488a89cb0f122aaa358c42902de10cc1f983ef096e4b1c35f89a112a202ac1f28aad155e3e6434e8a8701021ac454e46bf885205bc2199115096e4b1c5e18a7e8bb73fcc81690c0885305bc21984b708521ad435482ff0db2507c47c83bd00de246a214c16f08660fcc88a84b7258e176c5898b0d08522c522edc16f08660fcc1f784b7258e11942ed80ef0f962c3c58b854d0cba0b047a28aba886705bc1f984328bb72b443ef8ace886705bc25b8433283e0bfc35486d9018623e404982f5077a3212219c16f11f2050c21989c907de0f94565880d15e510ce35f816f11f2050c21989cd13963df423783ef07ca273c4d789c10d3a0d8c2eb86c50186268417e8309058e19a4199869704be15142ed44338d7e05bc3c1810d11f203bc21983ef07ca2abc5438d67153910ce07788f91efa0c3435786ed07de196c56683e508c610cc57a478382de23e43c183ef1bde2b3a3c1c8f910d2407c47c83ef15011afe0b786bf028626843e58aac8d7f05bc80f8677028629fc08687cb161e3ee458b46ad821a3e9a341c62f0d05145e4cb907a82df45a447c839d02de1e0c7d78b0909661ab4585869d15ee2c1c07182f914ae348c31782fd0d7e29a43f380930a2d2bde7d787df16112b96585865d0d3a316c7654add858209ac67b4783873a05bc5828783073a05bc0718d2305ea0be456e8b088f070bf419680e314d2341413888f88d5b0e740b784f3a0522a9a037c0931885004623786ad0cca1e0c00884f302a200240a786970aea01bc0e446c58fda4d7c3624adf9cb20c9c74946b18bae1ac2554c54d06c609ac2ed4a819bde2b4253fc9cf139a1f7c4e54a718dda3c149f747d38fa60ada511c65d272d28860f78e5e8db70c0436d4a1f8bb227224feca6314f522f60398bfe8e73178c9e9416f95be27f401a8ae501c605bc39c9029162a1ae458b473991f227bc07c83090cd20b1c48f82b71efa2c5c05584a70e722c4453f826b0c5e2aa46a28ad100c63cb45114739858e3df433480ab1f66373c56882fd1552098c538416f8f1227bc07c88f906122bdc75c87991ece395c0b788bd1bba1ce245eceb90f2e3e5415d87db065e2a04510869d0dc217643ef8b0c82df3ae43cc8f670f2e3e543298e470e722dac50f827d02de0be441c811d19f222f40658bb8943f0be43ef8d0f057a287a5b5c69d056e196c84886e104ae0914671827b16d6384a39cc7391625391e75c87971f2a0aec3ed832f14421a7454090910dc2175412882451c8e387c3e993f70b7e187a723c69d21221b8412b82451c0928865108d6d84ce341257bc8f901560c2422f8669058e247c15b8d6d15ee47f43cc8f671c8e395e17982fd00ce030a723c0ab11f20c2448f82c70cd20adc6b68af71bbb0be46914c9b9936346a57bcb0f04d63ae42ec8aa90f2e4f4c56783e315ed35b616386690156117c7d98dcf05e60bf406180931bba35b48fe4ddd959e098c5544dcf858e0c24199917f1e0a3cd46cfc4e30ece1a425b5c2fb01852b964fe8adf15ca3ae43cc8f6715ce40a45714ae7894e428c4e692e114fd2b9675c87991ece0c247be82c715c22b8e58b936f139d2b860718ae105e60bf475c87991f3a3d9c25390a31f9627344c786bf05ee18bc52b89c895c313442b04adf806a038c17f91bb15bb507c0618cd0958b129c5b54a91a40212043f64a3d876e08ca4fec0e313fa129c75c87991ece3e7455686b90f520be453f8aab090218bc52b808105ee28f417e8d2294af3344691832b05fa1a447238e4a9423110c84f49fd806a19fc55789e505fe0c2c354811705d61fd4955839505da12fca0f8f7f1e4e3ca476349e5a14626824dcc2fd1cd9251e7ec844e8dcb40bc2f740678126047201ac067006a) (q (ReplayFast.packedGroup 6 0x19745244a6986c6175c3f784311aba0f1e38c871b0eea3d9c53483c68fdf1a7487e86e108fe3d643f74b0b8bae17c469d8cc918192c266918cc9180519b6336828520992c1631b8d610f9a1c6c8d84af986062bde9e3880895eb18fc31d8b2895e712cc7ad4ae784ee2e344354517951a145c5514ae58386300a372c673183116262c486e515c12b8e39d835495c3133c6d64ad197e2031465648bb812622ea567c0a50976341a3f6d3191c091dde34e87ec8eaf11a48f54035895a12c401a430186024fec23d8ebe88031d5c176438f8cba0e3c2eb840123f610bc7ef90fd26f61dda14fc29f22d5146623384b51f8e356c77e85190399201666488048ef3119c25a91e10142304c3bc473d83061cf23bfc6a90efd0d2e281834a959b0ca4698488984022222536c66914d920ae283882a8c074dfc30148278886209a18cc6af06312b2e10a8e7e8c5b009468f402b873e00aa236c6630c59085e10b846c829300ec0a4446188c23f3229ac6690a690e9e25783a68a67192429941c983924eea53ec08514f92b1e3448ee2882314942084aaf9a821b5252fc51d20d91e5629587948ceb12cc33a40e981d242dc0648a5e955b12d42338233045601fc9a3407d80fa4d1a555cf6724010ae625a84670992100c8f58c4f09524d8c08c80f505712a9e60989c91f6e02fa15cca1f0ce60ae254eccb3047e3962543d0011f2118ae05989c28ae32af42b840a3a3c2028c31545178bc6145a540c4cb0ce640d2099c5e3026525262f1894894ff08e47154a71a082269a534c47f0f51295e32685f2943f3b9417484fe943b3c6c4d049e5a412059a456c04b099622b24e7c2e722f20bb24e6c4bb278a16cc6a849cb8c5e0d1a027c403009d27267e98ec6938f358438d49c18d6224b24d7c5411343100c3e884bb132f3b94a05498f89620204498847d15691f3e3338fd91dca1f3a4a4c949237d25ee81786b31dca3f6481a447d812a11f495b4949a24e134a49ec24b1c55247678185ca921f0c54049896e918712347f448c1859e0b4415a4455812a115245dc09b129122e61038c3888ab115408e42c985924422449c5d91cc121de24089e890db0e641fc486b889e1504a04483d812625ec3f641c982a2053c0e4471d88b21c723e9c30122ad171631f8b1e8b6717142d947c798ca31a412b8c548f0f102c35a863f25a10c6e6ab80f9063619c43c3853d14e11f1676382888f0f19c418d928c86330c6408b82f08f0700bc9fa80a08eff2f4494147659ba60aca38ac22b267a08ba35fc34317611aee76a91fc8d6f02cc8de46ab881645a22ccc5e30b3119661008d388b334a84860451781661962263c10d08670c1c28b44018e321c6c7ca8f671f96433a1d2c46500ca20f21bcc2fd2599098e2a78efe82df4844115413b8b420c52066c303260901be35482ff0972186c36c400180020334037803502de045c185814312a204ec1fa80f707da23e404a84010752313413e893d173505be00080cd00de00d40b786b507ea4ffc48d80a50136098c13e86aa84c70bfc9ff86b51236026c47c83f504c61f6c91d869b060a0de49ff86b512360fb447c88770e1e3aac219437980ca26bc0778e0c84c723e449e807304c62e820b7c0cd000201bc01a816f07ea23e404a837904fa09ec1d24379819a00040b783f500de10041848379150d1006037803511f20254066800107ea0ce42cc833682df000406683ed000203341fa8401064e01bc01a830d000223e40b780c1012a131c03284c90d6e112c6368b3b182a136c11c892f18bd1ade2648bf7165a2ebc11c84db125e2fba263c4b1158e2b3c4d7869d021a131a200c401000203341f683f501820bf491d827b127a01cc5d78bf704863012355c93d0d55166617e87db074b029449e83a48803038c47c806f006a02540528c2e8247000c091416f89622c5c4e78af9021a131c5d486b70801033600080cd17860204037803511f20254066800102860c2c75e843d0ff605bc17e84dd066e479c1068c4282df23e401a80950b9e02940b7890f200513ce18386fa88030254258838f27222472066c06f006a033447c867f0802272458880ef060e3832200c06f006a000406688f90d5212e417f86d90b2a19fc20089cf143e09ac3c3860513821f141f48715177a26ba200c06f0d7e00d2066c06f006a23e404a80cd161e16644e640cd91f2033420089c8819b033447c806f006a12c4000859d09e61afc4e78a1f0d3a09ac84687bd0f7e3e547ce90bf0d76272c76089a08d7f23e432fc0950b3302bc6ed918e89e7407c4d080ef0efe2a1c1f48a9c819b23e4032806f006a025427980cd0b3237bc4e6459991f201bc01a809500ca13cc2cc80cd93922c4421580af0e1e03322ccc0651bee37bc50f826b211a1f1c91c44f380023df480f8aad09e627243e58b0c89e723e46f789a0874b01cc5cd4379806a23e404a80651886112c5e7416f8b9e02949a8891a81a70c2c35482ff022e0bb44f780f9058e19a4a0887d2819f0af41bc40ad84d6023e04a8f88800305bc17f86a900de00d41a6811706160bac17688f9012a000405680e3011e30ba056c06f006a23e404a82ff06161aa408b82eb13de02ac0718f8904be1a6c1518ce7047a3492000c001154d023e052807f0432468c050400182de0d34000806f006a23e404a82ff0616) (ReplayFast.packedGroup 6 0xf7686e84bd08060c3c07c8303099e1aa408b89ef152a0bac04383df07ba0a9c2278d2308263dfa1eec4cf093a0c3c1f883c707b90fc618780f9099e0af41608a2716321b942ec85891d350f767418d0f1c862a9c1ee82451cf90f7e5908b1d12ce0b041358375878e39621b6c30315ee0c0c1ba836d01c6489c6874239847232ca1bac2c115650db61818d230c8a3ac435491dc86a71ad448d83031012348c1b69387183e304c35a891b0606191476b84b90d523dfc18493fb06a6105c18085b101f63a542948d91007a300c6f885130e7a384c15582af18e20cca1b6c3031012119c7cd8d23183e42641a9c4671f364e1c60f8c130606191476b8b8b097213243548f7f283e4fec20b93470b623afc74a8c851b223f9c6018e9727c60dc447980951359051e1358892817b4d8c865403f807e202203acee50801017605e805d00ea0c544ea8147058e2ad20a3cab505fa0c3c9668b1b12ca19a407c82b51646235446c8117028e0af451482770dca09ac2ec8e5510ce3b943e44147878e0d4a03ac05d017a01d44c8814711f507267b091ea828f05140a382cb12fa018c17e8cc71796307c8194147828a268c17e830906d901d60a380751242216442d869d0956000423584cf09660c2c08b8a3f01f219a416389ef0cda0adc1a48a5908fa14d45394075828e1a74255800100ea11ac20182fd061624c407c8669058e3c2c4f7866d056e0ad49668ae70506072496b8aa723c501d603a814686db0dd419843539a1e036c1a94351865a364a03ac69d09560004235840305fa0c2c1a8807501f219a41638f0b13de19b415b82b505062b9c0e492d7154e17c464d41c9899e21ac029844f08f6045c1b683df016e007c0ae8c9b1cca00dc0e493c104650d4e6878e4301be399401b8bf9019631e203ac30b05fa1a74255800108d6100c26783f100ea0b2c17e8e931cb24c643be407585fa0fc4185811706a211ec34e84ab000211ac20184cf06a60e44438898f01022a4c3e884bb0f9e10bc54480751ea215bc60987dd07c6272400f442f90e229a454f902f12f64ed4075862f138e35721a9c47b022e11ac20184cf1cee343c7218c1f21fe077421784551992399400e80f301b6272481286c525ae0d4c3338fe488ab390c5fc89270196084463c442fa6321eca1f8c27707220f1e74083a1865e36621c8c2bd13f50dd608382bd1b150d4617e827b259a348c7498e59058e0b2c60f81730ef9051e53c89670966051c58e847d06a22bba1b9d0b51ab90d4638e800109761f44235840311ba236c267830b022e1f3c55b80f9058e0adc3368349880626ba0a3c2fd06164b3469182cb183e40cc4598a2a80bb02f402e810593aa275c3ef89d280bb01744b2805d12ce01863ef896280bb041402e8315163e234c46b8b2316361194160865d161a109c0a387f915da025408e87290e561e4c7ee8f830ee245ac40f81010a8e152c3188a29156a018413b82c516d20e420a3cad5161a00041608465062a0e747b183510c5e2ad48b587cd0faa3d9c3aa8f43023a0a8440f81011452051c0658277058a391202ec4b3160a29d459088cb119e2c6434e847d09562bac000837306de3d8c1a88f510c5e307c17e830b15e6358474a87e70e361cb43d4811d021e044404883490eba1bd402e8c03020200c403682bb247d0dce5828b1115a504160828b1f16460dcc56a83f115da025408e87250e521dd47ee8abb085e0fac57e80b3210d0dce586865d0582119446b88d300ca040438c871b0e3e1c047ca8f671dda1f5c7e5811d22d61a043708091012a18c431c854915da0f9c57e83630bba4df41b94105960a2c8434e810507e22bac1ba83eb15f50dd604a811d27a21c92082cb0515a601944dd8a74817b0dd44d980bd1202278c1d089db020a0fbc4de8095023a1c941e383e913890f1e3ba85d725cd04161d089db13c626d4082806507ca2c2c4e243a187e60fd4082c9bd012a26d422a8065000220143bc8ba6817b0dd44d988350d3a12ac00080bd11de218447e810511e60fbc1f488f5074223da082c69d096611bc08288f707ca23d42ce88f10d8219a416387e50d2e1f042a28600820b118c1b185d70fde0f1c4788431020a0b1c15e88ed04ee256e17e91a090c31a742558001096a0fcc1fa827b100a23c416391b310c2190c476895b1ba102f62598b15017a264c23e898b07de0f944c48a69131902f634e84ab000212d42378b1707de0fa417e8d231826307c9a380bd190a32cc06280c718063964018827700d92c5e17e8b0900ca018c4d8897904ee474a58ac69d095600041f983f5100a1de458a89891fe24d2258ac69d095600041f983f50ef220141f6827b1626304c60f80bd05fa32cc58480c519092c4e6828bbf019630ba41ac999106a26de17e8808906b12cc481883513ba11f44df83ef136e2c4603289bb85fa2c2241ac90307e60fd44df89b7100a1de441a49b382860e3e7d1916886eb2c3c4d989df13c60b0432e8b0d00023b444d4837507ea276c1f783e9137a0e3c4e243759202119c4da842700ca0dd44ed8983058a0fcc4028bfe93672c3c4d980e30ca64b8469e49b389662c3c58289e111fe26cc1fa89d908fa0fbc4dd49b391fe12cc4d98065162627645348b10962723fc1f989bb100a1de482b4b1188fa270c1f289ba961f050c6d19168961b)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xd4623586690d26078468282f72002180c71f88e910be30bc2e7865885ef2dcc23b8ce0857311ac33486930c8629b434b840306124f340f084cf0f1203e47858117209a0cb415b904505aa0d2470d84ff159e22ec6178401082a3c0a051c03f00ba100c150815701460ae2150c35105410ae616082b88543078468c8e4d18260a846f4873b1d6a0a0c0ef8e22814700fc02e815713de02ac17b80a30582018458f80930d3a0474395872f0e261fa457989330c5e2bac7b18a8b15a5115660983091fa200dc82c80df01f6299215cc45513a60fc458f415783c2055c00080e31a320b0425586531a7a18fc355832d057112ae184846f0cd246cc34b8a6d0ece2dcc70d82b0857334140f0890f12de30bc13880a507e62c920abc1e10992100c25a8467150e055c15e82c10fc20cb42558c13219a0ae4334869714da100430b85cb182e161c1698dc9051a39c2200c1e11116365c1d3c2d11c810ae60f08c13219a2a1c2338bc306124f342ae840107e60fbc15c8ec5199218bc0e98981146228cc1d3891288033eb420044ab99c22dcc682847783c60b44679442fa6e624720abc1e1150e100c3f08d191bd20cb41508e4c80bb0bfc0ab800108b200fc02e8ab721c62ad20abc2ff007e01740f0842f08d6055c23b82bb156e2ad44d1869d021a0a7c9b8862f152612ec3e88fcf23d61c8c6df4477885e11ac01f81e10806017423b82cb0c060cac2558d4e88ef078468c83911bd20a8423b4391a77241a434842a1971207840fd81f903c63a3463f8e271fa20b646c14157885e00fc02e82a105760e4455b8ab50d3a24c42b7809301020474884872f02ad15be41e8930854300fc02e842f0542472c1ba8d928a9306246dc42a183c20cac19682a11a32393445d81f90fa21c8c6f4447d8fbe275222acb2113ae1f2c591442f807e017455b8ab30fbe2ad21baccd1159a1cec06f8d4f006e07e462142f7807e0784051806101260a8419591cb19a23c8c62142a19a3231fc058cc1321990186030896481472c845828b2280bb0dd423e805d0002038c0518cd106560cb438e8d191a0a0af44d4893713fe3dcc138862f22120202051c14319a101761ba847d08de12d47d191f102860cb4051805d021a0a841f983e5010202c4259869d0f5240ac17b40b1926e02c4552429f853e1ea2150c1e1014a48b4217405d935223c434e8093107a0474040805d07e62672051c1e1150e12d456189391356024c33a872f00ba1fa454d80a3054107260e48d1886eb0dd400082ff08b2489c0718653167e15248718abe86eb0bfc0f08a8708ce12d458791ed0ade0b0422a8abf126a269c1d3862f06e9162648087df11fd15be25a846723e2078454384c909ba37a41968e4d1c4607e416c8acf18fd152622a87871651144e0fc8e528963139c78844ab82b227ea23acadf1b31028e23380a2885f2cec23784c903c212d45438fa323e2314c1968c7f051a31b463b8d9705a64dcc3da440183c22a1c3f08c8518a60cac1968c7f18da0a6c6cb8a5f19290e9e14f86748543314c63f8c6d053607ec35e40b1821a02c4399870f0e221ba47b3847510c901762d183a6807f017401f82a1080210bc53a83f1062a11f617f8af6885f1f7c58692fb062a105e9a6800088030fc448d437590ae47c46df42a181de04340948a7912361ea439287291d563f7449490a11aba4ad41f48a5482af1fa43178af2807f00fc02e81571d9200020abc2a100ba00fc0ab837515f22ad416382fd06124b342008b1a86eb0a8402e803f02ae0dd425e86a9152a105c2008b1886eb105c58f42a180ba0fc401f415787e226dc0ab8af905fa348c60f8c13096a119c09480bb196620cc1f283ed07d24d1c5848c85018a10044b5415785fa04a46918c13183e02ec6598417080202bc05a896907da254a01fc05d007e055c57c8b2300ba00fc08687a90e4a3aac85080af12cd055e02e803f01de043459082c1160a41446b18abb16460004046871b060612f47b38755078e04842588aef0b8e08cc0ab89e7054100fe094803f085e0dd48d9862f1ee6000486e897305fa348c6098c1f017602bc659437586ea00047b98af50606202223bc3511c990dd623384b5007e132409482fd061211dc62e86a9283e348c74985b100fa304c60f8d91190a300c05d8cb3018a25c4160824306e911de5948973058211f41ba442f807e043461a87a90f960c143928eab214210bc16382fd1d020ccc15e8277195110be85080af12e100fe077810d085e11dc000895d0e523f743c282bb08aa2b0c181803e88ef10bc23b93c7158511de217847688fb04342328d63018e032c7674477958624e4560941f1ac6025454d445585822b02217c10d0f521c9475590a1015e24e220bc2c1060e03bc08687c326f211dc82a440181de0c1c8e484770f850fc61838c3487bf11945e243dd9d024b64749436da382074a03ec40300f90d4e17e830906610a7e8158af2850321a4040405d80ba0d4c1b689910606268c40484bd21ba274c23282c106063a0416289d313ae0c249fe93fb1efe18bc14f828105ce083c4e989d112fa153c4eb82690bb23954a098e5086db01741a9836d07ba0bfc4048d2321ba307c53a82c11d020b1415983df12410f7602e86a905fe0c2c08b82eb1012348c3228eb086db0c0c40483dd06d90f7e03190331805) (ReplayFast.packedGroup 6 0x300c74c85031cb237c40fd80250c5a0acc39f8745046603243ac8cb30aae505c9f246099cb209043088e9a8bbb08443b8455583c208040fd8c8516da37c2294c03325bd060e2aa87d5030632147098e990bba155429487d5030632147098e99171637c410382b3046218240838e93065e3a0412b8e9b04aa163414d828d101232cc0a287211d3a348c737846b026e17b42f88a811ec1155629487d5030632147098e990aaa37c442d861c8aab17dc33b82070aaa2162294c7d5030620a42948c851c263a642eec25f0bba082c7158861020d17761598ef30126026c488890b0b3e1e1c39889148baf011c03545299c261f540c18c851d3237c410382b3046220a42948c030c123a4c12b8e9b04aa1772294c2b31be2143c70986091d26095c74d873d04aa14a42eb48299d32060c64287d5105237c441a861d10ca0e840198e8125be3dc230ec5f7190a384c74c8c030046187474b850304f60acc779809327ca28e241ac91304f63ba2414c20704f60aca3eace130faa20a41d088931806097c41a820b10e338ac6cc886184922b7a42dc27b218d1f563ea8e1310b6300c41488791c251f567098893180620a4438851b0faa2182449c18d078d21e643288719d2e063c1e348658c26146c430ca772711216e0c88858906b2f8493985250d211ece06e844e82c7058c0b084e51ead1e1e24590f68307060c3c3820d04fd1e1e0c18e131c5609fc10e86090f65060e41a8e130f0e3a6c74c807f041a02948d5809f073a37c401d802f0a1e300c0c1872b10b3187474b483d86460b1c8db48358c2a4e22414c3a12399209e02b8dca8ff340a493347ef8a363c223e7c7cf1e651fa64858065140506760ce8deb17aa06946f0419d833a06640cd8c00833b39e40ce8bf88aab14b4284855523be00a23f2c17302ea003493f47dd88ce221a231c0af08c51f5e5688c628c87190c7aa47d58a363c1a33dc67b0d211f3e2678a408f9b40a43d0474180664a02035c02300d5031e3a08ba5018e2eaa3a0c0c90196304207fc50f0e8203fa3e4c0c90e7d1f0e18783328ec71604307820f1b4e1aa435788670b9514e671583b7849e3a4a1d4c6151f5215bca0a853921d101260248df1043a00e41d48e130f0e38ac125913719650ea60d3861504fd01263c38e2b03de0edc60192551c261e1c715824b196601241ec83a8876f0e7431687430ec632fc1db8e948baf175c77347b59b320c9c3d9c2491d251e1e2c686c484b30964659921f2711020e5c68b8b1e5213dc27a84ed09ca45cc0a9807f07760b8c4cb8335013e000c041472b98061cac74a46c5841a46122b5cf3508010fee12c8cb2846b0fec72c86c51c2608d471584ad84223d3a1fdce591d3612b4019804d035601b2038c04900e100b66f8802d1d3239640fd850f07f6384c0bf856b0e8a1bf49f88e9b0ee21e16694835087f701340db83fa8ecf08f43b345f58a7a16341ec8127205217d2395d3e5197e4e6c3954771846a38aa3b3c2e31d251c463b38e2a86cb08840524351847e32ca126c0a5043a0834715825f09a2300c1b2824d1966093c23a424d814a078410e8df101fe1d143ac850f041a38ac90988291d2a3a6c388824d07fe384c1b78f350e563a5a11cc239247a0d4472c4767846a384a3aac21908ed1c3e156844e87f700bc936438789c605da1b2cdf118062e2c5c6817d1ba6060c0cc861d1c263a041fd83ff0a6e0e1c41383650e1e113a395c5f9249d1c462fb861d0c2a3a5c74d8371249d1c3e15693188e03061445b91df12ad1bd6290821f17c11ba610590b88d8b06ac92946ab848e3a6a129c2531d3519d61228e928b47023474c8233073e168a32cc2511c550e0e1cf83828c130c8c19391cd020d0e0e1c18e948c030f6474d45dd9a5232ca2ebc3d91965171e12a8cb28b473bf474a456f87b23b9a22ac06308a912be01792f6895b090470944ab84b23a6a23bc23b1c55118e0318d808313062c0bf81891d2e2b946f8445580ca281a200c25319650e460f68c8486eb097c304854f020d0dce25793ae82773a046f891cd0332495460140a381462c6c09d8aec86a308ec74d40a3814629cc2ce8a5885ef024c04d894c8573139c27a85ca82af2d746f181e31c05049625690230f163e3c39787e3024a12049a0405d80ca118c3b48fdd06e500fe01f805d00c2348c07184bd182607848668c8518ba4c8c6f881ed02ad0a860fc8d48853f365445c8d48825b31e46f082071cf5018601f805d1a4604b460980e303c2433464280931176259c03087d10e4637c410381ed1d32055e0848e2a825b304c07181e10fc22a1c6f890cd19ca3214197820703da3a0474c8e2b0536186c99883ad0b0e04b474e40a38b3e168c574405d85fe028c1958879007e078402e80a306561e24162837519a20a0c9bf8d891a9e0a540ac829e814700fc02e81570146038c68c82c1057a00040f083090e3a33445148b1f065a2ac46828ad505ee40047578d2b177e0dc4699851b1c360ac43b389f08147100c01f805d02ae078418493cd05420af4051866908d61a4c34b8a6d0c5e0ae414f885f06a20cb40de81b119a22d5c1588455082a0b4c168891d19710d4623586690d26100c0f08309279a0d4422a8391082a10042e788c90d66161c1ca927516ea39c424e828d03f20b4c63b429f945225f4515810d053d)) (q (ReplayFast.packedGroup 6 0x32cc02b807f0a7a0134017817b014240a411f40839be23a6401d8e5903f6143c016802b01063a6c06482b3046609141238e93196649941af82a90675015e02b8c02819337c472c8195032e300c74b80a7871201ca041c53d247a062c65992610bee300c0ca8057804a1f2201dcdf1005a00ac01d80570a7a09dc13e87cd1e99015e01581b11d2e05f40168e991d3615f42fc805704ee029a01dc02b005a00ec30a818a807700b46f88e991d3615f409c80831d2e17e4064803b190a486404a89108077083401d40c984f60acc053c03b0091020e015802d1d322e345c58f35113e2cdc6598c030106016427286c503123212041c27b01060acc024c207190900b674c8b8d171600ac01685f70092029c72c85ff1d2e06b412640a7809200b42fb8e2b1d322e345c5802b04be069c0648e9b0a7a495491e8c03049a05dc6598e97014e03fc1598107049e2b7a07fc1a5078d03260d385f7171a2e2c2fc824d1d2d012601685f71c563a640158df103de012472c822b0bfe17ec74b8e9b019206d4199835119663c64188941481930acc0c981951d02300c93482c7264901266f8802d0bee3a64015804902fa06c40d78e97180617e474d8277038a32140c48cb307b22072024c25f1c563a646f881ef005603fc159810704622b7c32c8e9b0a7a03240bb8e970092048a09ccdf1033600aa07fce2b005603fc74d923d02760e1c65940ff9c563a64016802b0bf215ac74b402d9c5600ac01680ff034e06a472c833b06660d44659813904763ea474d40ff805a3a64715857f005637c40f780571cb208ec74d80ff02da01340d983330612420a07fce2b02fa3a640f7850f1cb215fc0da81b706760ccc601802506a203fc39f8cb3012a0d7c642416d83a60d4416281271965015e0be81af04ee09f4601892301fe0e747dd402d805a38ac01582391cb100b602b8e2b1d3200ac016816d0a7a495491e8177180632cc0018161043a32140628911055a093ca0740a783c207d46428049014d05b60158e991c56015c0168e9b02da0edc1d082ad971a2e2c740824d1d2e06943a08c02849b146c02c8b3682db3a6c74c8e2b03c207d46428039226e1002016c57f04f63bcc8a9816d005a3a5474b8c03190a4f3c28681f5073e1d8202bce991c5600ac6f881ef00ae396411582b3032a065c60186d31d2d015e7158df1171a2e2c01583fb1d3614f492a817702ea015c126813b1ba60b1c156837c849b38ac74c8df103de0fec74d802b24aa0ff4601857f0566289407f824d04610ff6309827b0ec90fee74c81ef0056066c1dbc25f05660eae08383a984a22b7a0cdc3c70332066c74b925d18050e1e62083b6849b0e7412643858c464b121afc05302724c82120c3090f4108fe1f39240838704e49b440598a6e496c02c8826831714f43fc8f4c8307138c272927902ed05b60d38be109c64982016c02d167200341c340c98362184c933925b024640a443385f107c63c22041c1b124b601c60018fe0805700ac0be8e991c2601c472c8083019232140c58e970a0617fc11f8cb302da060c1af418b9cb208fc659816d03820ccc1208e9b0a620c343088f4c82db3964119818a81933964709816d047e32cc0e18e591c2603240e6434b83c2077a0b6ce59047e05b4659408380e21c4472c40719c263a64015825f01063a5c0e38e2b00e217e474d83a91966095423a407182fa09dc01d8c8504fa097c1a58df100e21ba474d825708e901c6659825500e23a4a1a5c20712ae1c04491874506de025437e8d9906960ff456f8e9b07b2171a01dc5031e9e02941c28e9b073a00ec017872a838f1ed470941c580920292041c02b04ee09f47098e9902fa06f40e381c51be2300c28787b51c56020c6428207031232cc85c852f1d35020e7a780a51d36020c1fd435f971a2e2c60180cb004628e41b793e506be3bf425d83ab0ecd0e0e1ce85a286a329fc72c41c38422062e85c823482db090474d861102d906264ab87430e0e1c341038025008d060e0df8a7c818f031c3eb414980723b74571409d80fe08448d5407786e23d4c65f407186120202023c077018a379c04e836f0a0900b610e91aa8057060c74c8e131cb2011c0158e97031600b40a4803303120acc0e18c85045e08fc6598d2900e23a6c1b783830f29070e72c8e9703160acc023802d0bba05220c4c1831c26011c0158e97005a396474c8149006607847e0820102ca293464241499cb2062c74c8df103f60acc11980c9847a08fc7498cb306164cca016ce5903163a642ff884d1096140c2968c03005a032415982411d360524642822f0196008c2c6823f147232cc9f28527282a40547bd4149831615ba064ce591d3207847e08201190a293459c402d9d3239642ff80c88057060c709802b1806070c0158c031d3239642aa8189056608cc1c481490f063a541ce802c8057011c72c81891d320d441208e9b0fde0dbc1c08e950c12321406585d70e1200aa304c555031215be2ee82b286a33a6472c855503120acc11582411d3614c42b78350846b090474d416d8a6215ba023ce591d32182474b861f0316011c0b68235190a08041598785045d05b672c818b1d3237c40fd82b30f0a08aa023c5f70c123a5c2968e590316032460180471d32187464280cb040209d43a986f702d9187601c8e59047e32cc2ee91368193) (ReplayFast.packedGroup 6 0x269c08681210e4a1ca48918fdd1aba2b2209ec3f307de2c9456c8def13bd02f6026813b0e9a0fbc0008459017a1ad409e8773138502f6026813b0e9a0fbc17f8ad9160220344ef404d82761d3402584b707de13240ad84030fc2119c1f9832b065a0bfc190804d03261abc90286ed0dde41e4337866b0ae2291460f8cc9032a00f41c2842d017a12720cac1d324de1d6c3e588ec83271f8419082ff08ca1d341f782f312aa250c48084c306c603bc35786ed05822aec32d8fc30e3211cc3c6404d82b61f8419082ff065a0cac1f98467027612dc1f78193032a1abc37686ef20f219bc3358571148a307c66482fd150e074c937875b118e2864160804c832b056c3f0832105fe0cb419583f308ce04ec3a684b707de0bcc35786ed0dde41e4337866b0ae2291460f8cc905fa175454381d324de1d6c4638093023a1c9439491230ed225e41d2897e8327056c3f0832105fe0cb419583f308ce04ec25b83ef0d5e1bb4337866b058215c45228cc905fa119c264891b150e2b3c04981d318c209e41368a2e82b704ec17f84b7258e000419580e30ca62cfa09ec2f3027a1e2c397895d023a043404982fd132904f609e815b25c2203456c418b88763dea0bccffb09b904ee268812785e600fa062c4650cba27b431d8840810711640814069880610ba026c59f04e2024c7248c61077a173a023c59d06e501165d181a117cd00ae0318069128100a60328a0e804b00ac026861b009a097c0c98b8d171600ac01280451c5600a491e8f3504823a6c6e983ab04fd00a60158b8b171a064c0268025008a00a471540458b0e083c0c191310b9612fc07f40299966094c0128193005616040c581a50a710096026825f032600ac012921f1c5600a474d83a91b3100a60158127036e07bc7a54025809a300c0158cb3004a03141268c84804b300c0c9804d034e37c401281b11d2e09dc0be8029180632cc022802b01060e741da8e9527ca065a014ccb3009a064c0d88e97034e37c4284827702fa300c01581b70f9a38ac012802b049a32140f680290e861c343838046809b04ec0c9804d196608e491e8e9b1cb205e40e1867482f311dc72c404d809a05e472c413b9cb2300c01581951d3604ec0658c85077a1d54052413b832a3a6c0d1817d009a17dc72c8c03005606d409d8e96832b065402641a3809a39646598179832a1aaa026ce590326300c015804d1d2e068c0e28179247a3a6c2fe8a25094e24440658c8509a60ef411380a5035e505c3cc912127c237c40f0836f1d2a156c5168fa110150716015819302f23964601804d1d2e07140658c85077a505c0d7912108d220220e2ce590056071c74d85fd034604ee11d8e2b271e07140f0813b1be1071e09382c503de0cca0bcce5919661aac72c8cb3032600ac2c0853d0486091c2f6404d832614dc0bc804d1e0a06d60c981ad036a0832026ce9b009a32ca0bccb8d171600ac0bc81b506660c3430541798a2a01640bc41938056384c0c981cf0c1e071a0e7ce131cb208d40c981958c1a00aa0c9ce130056073c0c98e97032a071e12c8e9a832b097c0158195243e21c20caccb31806064412f8b8d171600ac12a824b1d262b7c71581070ec60c341dc8ccc8327073c0c9802b032a487c0e39388832b384c65984ab1966073c0c98e13005614541258195226238aa126c3bd06c9073e7098e59046a384c54e8e59047a091ca0a41c7805614542b9860a8327064c0e7802b243e071c7154247861a3a4a0e7c02b120a39640c98e13039e48340e882bb046a00ac2c083d90096505480a86af0dda0c141ee41cf9cb200ac11a858107b2441a0c9ccb31c26064c25540838106173a0c9ce13188a09dc123824d19662e345c5802b03260ee43b1893c832709dc0dd85cf032614843ed81ce849b32cc01584ab0a2a06ec298939d114d091e1658c4504ee32cc7098247039e1a448348d22848f00ac25582770c1619fc1d84241834e08fe10f921c84730cec4628336841b468499a41ef8b0214f42f68311024d0716109938e836f160479d41ab89c606aa0d9c2ab0e1d05e693580130a6e3cfc28a857508e205442c088af249a3f640bc41af877a0ffa0d5c4ed0ba1069629e8f1524cd05b60b68ba48337009c4154197a40632fa0cac5311e3a0f8c4534193a23a1fac1ff4189a3de12720b6cbe903da2f5209dc509004a1cfa07fc58701fd04e62b68bd281ff1aa46d340a98ada0b2c0e540838852020c2448497015103263208aae810717342c2842880af150c7b6403b8a3a4fe2016cd65187100ae0158e99005a00ec77d8e5900ae05f40d681ab03523a5c60185ff010612b46428201019609d43a987510e0a1c2c2fa8cb30192090419940c9804639640658e990402379c9b0836f0705020e01d802b00ae00b477d8e5903523a6c19d8333048e070c6594057805600b401d8efb00ae48f4933830913de20c202bc02b007600b477d8e591d36015c6599265048a0c2474940579df601361238e58807700b4015803b0106015c29e804d1e9a0c3435790291ef63fac0078c1f20320a42026cdf1009a08cc120917f0f41015e041803b1cb200b40158e9b00ae215412282471d2632cc16d805306be0cec99682cb058a33540bd914110ad015e01d802b005a396474d8245048e3a4c65983090f4901360be8e991cb207ec28785f70bea))) (q (q (ReplayFast.packedGroup 6 0x245491e82bd1a2901762ec82f504ca047412e81f50c09008e75c87a30e2e1e647b387970eea008c02e82f90d720d1c38e87a900ce35f4317800108fe040c5608af113de3d8c0558adb10c642b459383e71605040e185824d11562a6c454805f14c102460ed8d4c80bb008c1858eb90f361e647ce8f670f2e3e543ba84a70d3a043c17c86b9068e1c743d48067275e35f408e862f0c7a18cc0008111047a17dc0ec805d152e3d8c1f3851680bb17dc048862f1d721e647b380670f36129c07c89ef015604cc08185e10bbe16943dc8ef5069e017412288a311421b72122cf6307ce2b22081ceb90f363f743cb8f950e9e117c370865b0862130408182bb01960adc0b5825c83b315fc2e981d8847b3f7422f84d1047a10c437085d90bc2177c46f88e10db908f631781031aba016c01282fd14a23d8c52e410f86163ae43ce87c10f323e747b387971f2a0be41a3871d00ce35f408e862f0002093411e8099021e40dc4fc82fd04ce0d44966423d88d608f404090370bb209ac17e83aa847b11ac18580f9115a0b1c33493cd0d2a017c2a28ff314b5043e165827d22120ccc31782f315e5026618584cf01f20b244f7405f85fa11ac201830b022e133c07c82c70cd20adc33681950a820ec2023c5d91759008e1858eb90f323e747b384cf094e008c17c86b9068e1c7449c8fcb0d8225c4317800101f227bc1268535129e16744b640239d721e6c7ee87991f3a3d9c3cb8f950eea117c253869d05f21ae41a3871d0f524ebc08e862f0c7a18cc000847f0222043c2ca808d004624d407c89ef0156011c11e894b1f5a4f442cd8099073e24944a982fd04f608cc02f8fff0dc2091472783eb1df9017e40788110cb610c433092d7020641fc02f8940847b0f9c7b18953215a2502023c6b91d7224d44f787991ece0be47ce84a70f5211fc34e89690eee1764806892512a60bf430040238e3a00041a3862f05f23ae4185879909a2093423580231ed608f418840238e3a0004235830b068e18bc1268eb90f323d9c17c811d1f3a129c9d787a9021e044423f80231ed60202011c6330c7a1a743cd8fdd0f323e743cb8f9508be17640238597201a435c49688011006251432d84310cc203e496b81030f2224ec011805f0df10b2616386690a6a0adc000805305923e321d8c9a500e90eae7f990d706a2422a033c2f500cd0c6618c89b9106d0b2631782c88753100c65143a593921bca1d0c7a70f3a1f043d187170f2e3e541358733011e0e021cbc15f00e908f617e92cd059608f2126c46b0976093400d91e8849b11ac201811709761f4482c91e901e609344e4438788d609d420e89a085930b2492d86908707065415b43819fe61764135854b0a8e169c85f437d865e1dea1b9cc8d18fe19e464a436f9ee23a021b2ceb7227248e21b1c09305f604721afc5e3178108f6012925f1c263a4c11e835187423962188c9c11231031616080c485d30e5c9cc42b38ac619ea11ac20104690ab625a87dc85570e0477e42a980224b2a13cc011260909d6331864284e31a94236425980224492129c4ed13990936265897a84970784711424784be21ba120c4a3129108ee0c88a3884731acc1744235912a2222059c0b30b31021e2228086844f0b1c70c420d9f1600020f7c6070c0a15142ca81d3250a08ca0e7d26502e603dc84f41c79f1a000206ac3bf01a907165f18bd903022ffa0e1c1811be506de0ba819e836b488c6cb8ea51b0d06c66cb8ea7244506be5ba8b7f1ce1069637387a683472a0c09a89708343382c6da819917bd065e25286ba832b100c235886a826b12cc09a419389664d94555879882b70cb46d74021804236aa09dce5f170a38d206cc0650f261da47ee80d8826b3ae43cc8f671f3a2a4206cc4610f6d01f663f8e4d04023a32008c13b1efa0bfc09d815b002213240c984030fc2119c25a832b065a0c84357907900fa1bb437784490cd6291460f80d907d20f641e8933907b61db45fa849d05fa0b5c74840d99826100c1fc858b093a03648f48e651e3e04d4328419382761d3417980010d5e41e40c99051035d064e0ca89a682b7064c09d86af20f2065c0ad83ed009600440d080e30002068c0c9813b0d5e41e40cb815b0e9a0fb417981af0349064e09d846f0cca1c840c986ea834b030432988ff25c218ac64c41a382761abc83c819702b60fb402580110cee068c0d0c7e108ce12d40d041a38d5e41e40ca800083430fd4402843f06560cb419085e709c6139c55e8bf503a605d417e88c6832b19dc0ca419782763df409d801105e6065c17f81a3034a1abc83c81a1000206be87c8f72834b043404d81a11bae00020d0d2d50bca3dec22086af03c213240d041a385fe065c09d80111ef64b5422085e50d5e078426481a301361d340f0840b0ca64b8407180a51859065e09d86af20f200440cb8a97027600447bd92d50882179435781e1099241440d1c001034312d454383f50ef218543068da71115065e09d874d00221abc83c899c832b102c32980e3244e2cfa0c9c31d0c221a5a0adc6b50606246a09ed08303a104864f787c4817b19744f6404d8f9626fa008c04d096e11bc26e832123e20fcc1f783e500960cb4008813a809b0f9409d804d017a1abc83c8934817b013409d874d07de0bcc05e87e105fe0c8409e84b30d5e41e43778d110baa) (ReplayFast.packedGroup 6 0x40e26880230ac10406105940c81e719a41c140f183462c9a069c47b12bd03265628a46817310ac56140b7903e277a056c02309a20d3204ccac107960202047c16f0465021626a855117e5019e566835080cb3a7c6c4405f9212417a02ed047267a1b5202dc66720dd00a613e83388047008c357805d022e0c4c39093ed1d721e647b380290102017c033805b157e0c548d290d905fa03ac0008837074a427c1d4826b0156023c54c405b9d721e647b3802327da0c4c390802900be019c357805d022e0d1c17c86b913ea35f45218a9705fa0ea402d405f926e1ae449a405d862645bc37785e91392406418c405b874a20da014d0290047008c17f830b00523ae43cc879b1ece1e4c7ee805b1f5e0264052805f278e12f405c806480b73ae43cd8fdd0f3a1f043c987970eea0c2c08b802305fe1aa417682eb0052020402e805b010a12f405680b70173403c8d840b7822e133c3548699071a12f41758ac10bb209ac35b8605154616541d485f3152e3c9c04780ab1d8d02b67ee8793126a0b048d88f830a9a18bc3ab892a810b0bfc00080e3244e3e3486c862f126a1b6c41c826b152e082c108919c80b70bfc9e3941f00b6202400080e31d863e3414e8ce080bb00a475c879b1fba1e4c3cc8f670046017403290d9082e46c2032ca4300ce24d202ec2ff278e017440482f51231017e071923b19a230cc6918c2f0186080c670405b85fe4f1c02d405d86160bfc08b86a905d64f1c06480e31f560a240618edd093d016e10686d48053008c014830f05fe45fc06981170d520bb44f78085099e026402e4029861e008c17f81170d520bac14289ef01560bb423d80f91d72016c3cc8f670ab6017c05b81dd00520b14372806b0002038c7c684a10c5e1b6c41c815f00ea238c05688a480530c3c08b802305fe1aa4176805b1d721e647b3855b00be1e6c7ee80cf016e07743d1871705d60a144f780ab08f603e435a84cf094e02e400084bd00d6021c3398f2101e20b046db8065141200a44228843074103c65168863141502e675c879b1fba033c3cc855b1f1a12843178a2d0db609ac0478a12816f0c3c17f81170d520bb44f780850f12133c05b405f9d721e642ad8f670046016c18782ff022e1aa4175828505da27bc042847b0f1203e4267805f058a1b9405b81dd00d600040718f8d094218bc4098397107102de35482ff021245cc0ef869923aa000406185f309420bd425f8fad0239017e011805b00be02dc05c896c816f0c3c08b82ff0d520bb40ee8eb90f2e016c0ea82eb050a27bc055847b01f2133c25380f1000212f434c806b010e19cc79080b712d2244420c893e816f02ac1e980b681e33ae43ce87c10f32156c3cb874f094e12844b489130bb20af41348db704ba0644303405f8046016c18782ff022e1aa417689ef010a017a05cc971150a245a05bc73912a6288c48640998fa64ff431784bd038d01ae18b84bd1d7e295c27f405f899e01768b9810903be1a648ea86d480b703e418782c70cd2437415b800105fe3e343e1862f23121b543488f6b007611c4665405380a63c1492d8d9e808f44242b6827d258614940b48eaf000605ec8da40239d721e6c7ee87991ece008c02d804700ce033c5618315146a0bf402e404780b6008c1858eb90f363f743cc8f67094e011c03380cf062a01ac02f8abf0582469408080eb25a6427c1f580ab02662a9202fceb90f323d9c033831504f60bf418581170f363f7425380f913de02ac0998099058a1b9433680b900be02dc078855d11ce11a41608cd9020103c623d80750b5a0f9c2b3815f06da08ca02fc47b0096017c58040b985fa11ec00080e30ca63e3441c88bf072d02660678a3114360b04080806507d62832035c2fd0616026496682cb13fd017e16080750202159c0af910c808f016c0118eb90f3a1f043cd8fdd0f323d9c3cb8f9500ce0c54067804700be020455f887f1106176485f88770701017e17e89ef015601745178a31109e21441d040479d721e6c7ee805b0046033c3cc8f6700ce0c5417e830b0f3a1f043d18717008e017c040888513fe176413582cb04ee07bc0ae806b0172427c0558863011e2a3c1f18a98817311ec08b80f30122424a035c5f11392037c680405f88d60c2c17e847b1e16017a023ceb90f363f7406787991ece019c18a82fd0f3a1f04253800101c63e343178047010227fc13582cb04ee33e44758cf6808f0c2c17e847b01f21e244f782c7123e19a4055883905060adc0998053008e239457f8a2f016e3f5202ec2c504ee1f0a02dc0230616045c75c879b1fba1e4c3cc845f094e25cc40b881b126e03e44f780ab00ba02644b7918b058219748d880010d020404317854500b612a4035894d048225541f5894308320dc448a83a304fa0b1437281d305ee0c5417e839680d73d8c1f3894310e6255202ec81510323ae43cd8fdd0f261e647b387971f2a117c253896b0bb201744b782c1144619748d291b1217e1a040808f5f01e218e431884810d42151c08f878f0e0601aa02eceb9126e27bc3cb80ab12d61ce44aa80b70172176407c881b102e0c2c08b879d0f82133c163891f0cd219b414182b7003e0174235805f06920c544a68265255d01760b58eb9126e0b1c2ec80ab0f3a1f043cc8f670f2e1d3c00080e31f1a18bc081805d062a0bf40ae88388207)) (q (ReplayFast.packedGroup 6 0x3b1c17682eb283e0a247938d9d0daa0864011893102de1f1c04a8a9281af026406b8325023205d492f817309c6000c0b3935c8233041405b80d7064a3ddc9e380e3283e19fc3fb809905fa329c43380f702321eac02e8167045e00cc30593e6823308a411581230c16419c3ad40f790ce4944354815303ba0b6c7a68fd90a7644fc10981670daa1b6400180070d16121c94440d7816e19fc3fb86a901320bf423d8105066e051426484b908de3dfc9fd86470d12190434285b120ba273c10980f70eb6035c089c11300e503de08c81cd2631035e3ad837f0a85031e0838336816f031c05b81431fea03dc21e895123963fdc18580991786045c17e80d704f61374245902523ce037469083e9038e0b32015c02b179d071e347883d09ce13bc9c540d7818e02dc0a180d6823f13440ec40c58bb20312063c0b701320aec063901f058e047c0e38981130a1f7c4c141c7838e28c41c58cdc838f1f2c5ee8c34823f02dc08f8063038e083413380cf0e3e1c4c7c39239138a0f944de420d818e02dc80f81ef89a206420e3c749019d051e2328ece823f031c16380b7203e047c2c48902823f0b1c05b901f0576043408f897312de0c1c2328368823f0b1c05b901f07e204763e58970818f02dc04c82fd05760834192832f020a3df42378091023e49640f784b5042204741f983f507da4d1c03982450182071c063411d9efa4964108846f05fa04741f783e50be209144c2814712fd091607791610e6a3f7480589f68423245461a88ec83df00040718c3d038e346a08fc099016e1324106810508de09147be832f0576047c1f983f500e6084400080e303de018c5df424181a630f2108c09905fa090208fc099016e0834082846f05fa0c947be832f0576084408e800101c635b40f7411d812212d408f87ab023a3f1a108c099016e1324106810508de09147be832f05fa0aec1f784b700e6084400080e303de018c1338bb483df07bc069c0d3127108463e889e50eb608443448fc6848312d44438241155909160ba8b372632138c3338cbc8483185c3ad417f847a2f640bf8be2847b2fdc9f48dd484230ed451e420d816e0e3c08241ef987a23c2048c11b0121074e03d80ba839b12541754091802a02420b7c26704d2258208cc17502e613bc007828881a70c1c47840b782de0464069816f016e046404c81050f1227bc197803f039a0644514826700c62fdc6608d0483230be401f416f804602de08c80b70322034e163816e816f046404c82fd016e0b1c0699259208226140e9898281a702dc163811905fa034c0f790a31351034e0e98edb135502de08c809901a6046405b41ef9db6278a0e9ceb90f2e3e5434e82bb09820be4218835110ea0f720c8c2bb00c206440e9847d13a5074e17c83df163d064617c8b2281a70aec06987a71f4a06420e3c2f9130506460c887cb0dc628d205bc0b703a6071a0ecc2f900c1074e15d84a71db623fc0318db6816f0aec05b806103a611f44eb41d385f20f7c59140b78f4e1e6c7ee8edb031602dc48041cd85f225920e3c06105f22c7a0d1c023144d034e5138edf1301003600c800d000a00540694119a05204620c8c9830d7225f20b5c18b145105766d2832f1cb904667be810581320b3206bc2fd23ad02663ed840304ee0b1417e8105097a1aa404c84c908ce3b5c3fd84df0231026606b8099058a05740afc30b1345057608280990fb61aa406b82c505fa268c26781170d320bac17681db03ba0574a0f8f2707360f4c763410581ae0264165815f06160c3426f810482bf0bf406b809904ee0b143ed82cb057606448f682e703ba057c03082f9066e050c4ef910b1352050c7fa91cb01d6467c8f9415f88ce157425a82fd08f609dc3a686af02be04cc37790e1228217bc1c2816b2029064604c82c502de035c04c82fd0d5e0b1416582bb0322274c58f811706ee0be41a8877d07b9064655a818b85f22c1206bc099058a1f6c16582bb01ae12f433f86a9152a064418284df1efe18bc9bc818b084a2c643568b208323035c35487db097a04a42018277058a0bf40c884c908ce3b5c08cc1330c8a4fec18089cf0b62084c0d182eb0522046460f8e65213247947f381cc8347119c26484031e4e037400785411fce36440e6419181ae19fc04c82c505960aec0ae862f1566062e7c2930081af026416280d7061a137c0b7c16f007d035e3ed812901ae057c04c8277058a018417c816f07ea0fcc1f68779100a20cc0608c15175e32bc065893682df0be455a415f85fa11ec13b86bf0bce062c2dc815f07e62ab20b5c4b507ca4dcc55640d7813209dc16287db05960aec0b5806105f22ad455f8467099203bc201910b23f64c0438c862f1d5647cc79790a1001e035c41991e507d20f94664851882d7026416287db059605ac25a816e82d71abc04c87db080609dc16282cb05fa13340b592ff228205bc23386ef21c217bc1c283e5023d05be55987cb156905ae357816b0fb5026604c82c505960aec8d7816e831709dc418416f88be008c25384d70f361e4c26084311a221eb44d4416b831604ca04cc2c5059602640ae862f0046129c86a89a682bb32943ed4133a3d63c3c8f440998fb612f43548a950cfe0b14165845f09b21e5c9c28098823f4d1c550411d8f56501496f841b000e3c9c812411190a61fda087c285262d) (ReplayFast.packedGroup 6 0x99c0a18081026e1a7402982c31c99014e68891c9134d00c601a803101e6014c0798023156a03cc0188f7d02e500c6079802300622c7c01a802315660c6c0c8403182de03cc011803502ce259403182c304ce2ffc55a817f04f627bc97b803119ed05fe5918b1b0a9e176474494131d1d05ce011819082df03cc011803502ce0c6c55a4167806a0b0417c8e80823302bc08c415d861200d4199414796fa1fb2079c1450105014e18780f90cd20adc26780f3123e014c4f7411d9bea3a240cc8c08820b00d49d040dd81de0434183840d1d9619744b44083810602e618482fd020902161878334810700d4042801101060372055c2811401020e05c8035010a09e40408269023a018c0ae814712a23fd4055843d01d6059c0b782c3157e17640b98083000212d4a0a8bcd0fb24bda0b9c7190e3e4f743e08aa3211a0f9454b416f97924bdc0188cc482cf018c0408ac10586153c5e493251b190576264846f1b262d545e7931900e6357c1c4818f1b49051e09b8d9305862afc43489a6826f018c4d58ac1025f043405782c3028d04760088d47020f24dc49c869d0102103447840b9806a0aa4042c085020e02f2042c035010a0bf49824085825e021455a81271262020455b803510d2351c4d14085806a008c17e9305010209a408e806306ca129c0118eb90f2e02148c980b8810b26ac4ce835f0bb2267c04283e31335047608e8936825f3df401a82fd1a8e0bf401a83351b260c141618a711565047647891931261042e083810a82330c1c068410b806a0cea082c035066903f617c890081f70be44b940f78bb2176a06ec107067503160408a990df624da05ec035202d02de077903b1d9a04ba050c69f146501ee03d808081330474481408f802e00240a78153262202842df822a80f719744f94055897a45a201ac03504f602dc02a832f0612015ca0f810704be0bf4354809922d2100c25e864d27f644c410f82e705da0a8c2488ac700bb357c0ae81851a9d016e2e1820f0caa0a14173403585fa02dc3548055061211ec163867f01320aec02d862f283e01ec01a84c909721fec9ff93fb0222170c98f805d0806119c322830101ae113c07582a505d6042c0478a2d1466244c4c084f31425023e8fd87270e3619747b3891713d2285a02ec30905fa031201ac07b00aa0c2417e8337016e507c02d86a9001a0b1c04c814523de27bc1758627006a16f454a805d097a000c32a80bf17ae483a01ac055016e1aa417e830905d60a8c153862705da077404c82c7034603e44f784cf08f619fc01a8403097a023c03540358002008c01a80bd145501ee02a830905fa02dca0f86a9001a11ec33f809900f6132425c87fb27fe4fec088931f01ba100c2338645009e0c0406b844f036603ec904817f047a4fa42a440dd816e0bf402a830900f612e49fd85c300b60b1c062c0e30caa0a141738213052101ee02a830905fa0cdc05b941f00b611ec16386a9013205148f784cf13de03e417682eb03ba189c15382a300f6100c25e806b152a023e5708087158e150a03dc62717d619545eb85c30eb612bc119405b80aa0b1c18480b70cfe026417e87d3066e3dfc25c84bd028a000402d81a3004628ac0628a2480b7038c682802302dd015605b80550646015c17e86a92832083c197805705fa38047b08cd080af0bf47bf8e070da9015605b86a901320bf402a8faf0b7a2a543e9805d000e3c9c812830b05fa026405b80551f5e16f43e9805d0016001c001871503ba1aa454a84870efe123c9ff805717fa1a24345868501fa016c30f844f07aa0fda02bc2fd013202dc02a8faf0b7a1f4c02e92bd00ad017696f808e80af02dc3548055152a0bf47d785bd0fa612f402b9025064a026438a81db00f64ffc056805d01d224c202ec05d1d5a44fa03dd1c10a5243ba02bcf2717d6001c047405581320bf406e807b00ae01541eb80be80af037408c80b7020a0bf41858337026e1aa408b82eb0fea133c02b809902ce1a2c34280f682cf0bf418586a9022e0bb40ee92830ff6133ca0f86d50b86008c42493e1128d046608280b7278e038ca0f82fd0132037403d867f257a044408c80a1064a3ef40b382db042644fa06ec0b70d5219fc17e8173022e0c2c4a8909f1d8e0baca0f80dd0512096c6ce842882e702dc33f87f700ae026416693c702320c947bb80ad13f5046605b93c70002507c35482fd057611ec19b8145099212e42378f7f27f618bc32386890d0a16c482e80d701ee0bac24a844f01d6413a07bc7f50f65035e1b3836b07f1015e05b86a901320bf406b926500ae133c08b830b059a0bb417593c70fea0cdc071813701ee046400382891e4e139c27786290daa084c10c875b06f6010a08cc09901ae015c18582cd016e1aa417e811705d60cdc09b80f70fea507c94182ed00f64994050811902ce170c109875b0d121a343438f7f090a32720b3c6d525be08ca08cc7f5099e499402589c91a420a2402a84e70c52059c64f87ce81ef1fd403992f714d611c483180071b1d015e17e809901ae01ec93280b70cfe4af40e9811122564cbc02a8051283e02847de81dd059a4f1c0718119028a0cdc07b82db04e2015ca0f867f02220bf47bf86d504263afc9f084850eb5046689584b91efe3ea402bc6890d0a015a06bc0b70d5219fc04c82fd01ae045c1858951039e)))) (q (q (q (ReplayFast.packedGroup 6 0x2adc25c87e10906042c99680730af2153c0318c08805712e43f0848302164cb4039802a817302e402f80350062033418186a9018e12e43f084830db20cec085932d00e615e42bd821f0239031e04c805f1345031601a8031019a020204cc02300be00d401880cd0606031404c89d908ba197405687a7097a1e6c3c986a901020c2406382bf0aa619f44d8862f08d204ca04cc031016e0c0c04c8eb90f363f7418480cf018d026606280b700be269c32e8031060617643d387970f3a3e543e0907b1d660262062c05f006a00c406680c513ba408404040c580be00c4076902113c202b475c879b0f3a1e4c3e084bd060600d41848353018a031a076c05f006203b433f89e081db017c01a8031019a0c0c4d5833b021609dc2a786a31b4902f605e8305066902de0188303006a0cd402f80b9061623c202fc0fb006202dc02f93c7020203b401a83031eee0cd418280cd283e39a404086fb152504061818035066a4f1c1828f77019a040458e86fb283e2bba080c001066a0c1419d825f08ea23ac6c940fb8062017c7bb80fb1cd224c207dc03100be03ce9e380ac80bf02e402f40bd8606098c0854099860a031a02fc03500620334181805f09721f84241833b02164cb42bc807327f6087c08e80810a9e00aa02fc03500620334040805f00620c0c05e80c7060a03cc04c8ab281e702f402f80b7021a03ec0188303018e0c1404c40bd80be02dc01880bd1582046455940bd806a033408680bd01e603ee7c28433156d03ce18180ad0f4e12f43cd879d0f261f04062c3750b2a1a0c2f940bd8a9e09cc0be8d731aee2cdc2bc8d53031a0e245e3405f806a00c40668303017a12e43f084830676042c996857900e64fec10f811d00be020205ec0350062033404080b7126a24c40d28938816f19fc018409188d6217a047c0af060e32d203dc6770af201cc22a82c11a162fea02cce1117c606646dc4053a6a61714583403180b200c413b803500f603cc04889a9006209dc02c8011006a03ec199830500f613244118001080612d405e83f307ea023c2b6805307da24bc05b40bd81f6016401a803104ee00441998305012201ec41180011dae0acc05e80c481f700c413b807b01f503f616083de81df03bc3a48aba81f7024402c8035006209dc0798abf13520b040088333060a3372079c01102860c2c19840ed908e0002041c03505fa020a068c563277d02f601a827504ee004419992c909920f943e880bd0be2053c4d085b31dca13fc24c82e10b2502f625b801109924b0c2b480bd046608a420383ad05c502f625b801109920ef41d7822b02a607741708fe4816f187c117844b024604f2048c059006a004401882772592047a03ac0911dca3c6c00f82eb050e01d204cc0af01a1020e19d80830289016602c803104ee020e01a82fd21e101660188277028a02f2018c0830062016404c891501da050c4c180b7145e37bc506901f146a13cc1f78a1481db00c404c80831452008c0a240b7806a0c241bc409980b2026405b40dd922e244c4888d6911d902de02c803501e60c3c07c80b70cd20adc33480f9099e065438e8000816f03cc011803102d6068a02cc03100b227fa055c03506160de202cc0ab0062020c02c8011028603b41828c3512ed0166055803100b227ec500802312ee49645bc40ab806227fc06e8083016e050c0188907015625da06ec083016e00c401a814300224b2496a825f0baa241c4bb8081015e37bc85089f70e6e0fbc3e0908d13f102de0188083028a008c4fd407b806a256a02cc2fd0209014e237841d1dae09d42d6403185fa01ec0298031099200d418480ed00c602dc23791b30cd21a5c53683330202043c32b83cf096a013c02c81c4816f037403d80630062014c18480ed203e020c0a1803501f602dc4ef89db0bb20b0c08940b7810600c40a1807b00a6407c06e80fb061203b4031810d016e04dc59240b7860e02da07dc06313c604bc59440ed806a4b3206ec03100a60266268901f03b101ee02980830062050c26484d1006a407c184807b08de46cc33492cd066629b40808697021e018407d83cf0cae03f402c84b5009e0c1c0d081c31d0501ee0188083028601ec47f818b120101ee0188053203e020c0a1807b04f602644b589731ad225ba04cc0990d3a037203dc15d00a7020c0188143006a014c2378f7d00f609ec083827b0102018c1938143099200d409b89ab0bb2044c0768b2d180a051c98c8be2828f06041248bd904162fba076c07324960fbc1f491c1133a17c4076411397fe044c7474137815e428439b871322ed01ee237813707e60fd420e807302ea06dc15683610002051c031807b030a061c5f14147925a301c4954137820e099c03dc4c91c9a2dec98c8147116a063c5fb80a71cb9014e0418031028600d40b3827b02de041c0318081026e01ec34e80530586153c5ff93251d1105be04180350062059c193827b04be050c96a85d5010205bc0b98abf134e02bc6f790a1151a1cdc1f787c1211a2a5a0b9c53f058605ca0b7c53f02de05ce7418e1104aa4b547d48cb082cf050c964816702e6099c0bf418597fe0fd4039417f80c6050c7268bf70586492c997913d134d05ce26488f102de2e1c120800108ce0fcc98c83f5055a067a0b7c2c31269059e0a18167126e2b0c03dcabf00f626a20b3c143020e) (ReplayFast.packedGroup 6 0x13440a280ad061201346c9827f010610ec21e846b1dee361446081a70042353c8fa806a81070bfc184800d01322edc87a808281332d5c6c982ff001a353c668828d0536304c6c4815b219a0b4c20a806900b50136011804c812b24540498ca0811f09b4137896a80af09846e68dbb049236c2027c093186100a601491d1000100d600680c30f1100a601a90290052008c02b404d86121344647404182920292014c02309a2051401440319876320a015c085035d00a6184802b058a00a4027402b861240a401a803109a2051417d806708061294006802b0c0605849198451007201048fe84bb0f323e74358804d275e0804621402b85f6019c12f800d066e2d5c6a781e303f607e46b78dab0056310c16b82d926ba0ecc786408783ea387a015c4a50d6a028401593ae810b0b446df4031a05200d400684d1006202940a28c4318762e3c7d6403189a2051401840438f3e3d046e04031897600d418486b5001a010c21e844d0c0600c497f810f1e6e47d460990cd03be32e2021c04f0d6a00d417d8309066a010c12f83091b0a12ec2018d9b16ae021498182b11e6e1504615408585a20b4c16a8d6f00420ea412782510c1e030465b404f8046013a026c04d15e1020e800807509161234041841f18261cec75a80db26cd020e97f92ed20c23d5c1784075a002311a02fc00d04fd00b66b2922f0059013e8148035009e015e0069193132a2e3c4cc404f806a13440a2800d05f60c246cc804f08d201d41628d930672015c6a79001034e25645db91d900bd01d635a84d1028a0bec6cc800d0c06353c02b8d9300ce07ec0fc81e31b56310c6b78d55057247d41e1910100fe433202bc29b00ad013e2688145001a013c03a82c51b260a6c1478d4f19a2362403dc0db0e7501d62bc8da5232615ea035c29b1b5d015e17d8d610f321e9c07893a30fce1cb4821836311fd013e02784810d3a03c402b936480bf402415b405b9a9e36ac1038c4280b30a6c6a740578f32064c7ce8f9712d9013e17d81971ede116c56b81351281010e1848338806b19a416389cb1ea900c68f491eb01ea0ad2015ca3b0fcd003e25c848307f100360278031001e440c18480570c8e0c0c354800d04ee09ec3348f7d283e4f1c015803501c6016425c846f0286317434b80a7022216c4107821f0442010a007c0310d52013c9e3805b00560c0c00784b927fe038c62e8f7f0c82017c193808104d63412007c00f04f6020a007c0310d52013ca0f802b060647bc0a2808325060c2c8ee800d00ae50643fa864703ba003a02dc031009e00ac1818035278e507c7be86a900b212e4237814327fe31747bf80e30222170c2d8862f0c82016c334910306121a5c13b820f043e088400680a700870d641738043261d016e0278031278e23e4354802b0606017c193878111e1016601886a9060600ac8f79283009e507c01a81450106133c055830b23ba09dc006805705da189c32381dd041e3174243800f0cd203e415b925727c21502007c4cf1e4e003c003801d13923b1c03a8fd906d64f843e7404f80b2013c0188303006a0214035802b028612e481086a906124ffc0068c5d0d36507c08885c30b62083c13b82e7261e4af402d89e113b226042ec8063057a044a02dc08f164e197c5784059809e00ac035814311fe00c4042902112e20c0c01a830709720c2462e869b0b8609dc361404f80620c0c01a808500d600ac0a184b909924084184847b27fe317434d941f00ae0444107821f263e09dc317805b05ce043c2338ebf009e035c77580eb055e016406e92f901de261202cc2c308f20162035c09900f602dc0428031061e0c0c01a86a9022e0bb40358277041e068c9fd82bd097a293a035c0230d520c3c181811705da07748ee8283006a19b4a088b1904d6408459085d9279a03e40438a270dca01ac7a68746810f018c15e8bff1cca33da03dc085013202e40438035061e4f34018941101f2408418186a9022e19b417681dd00f62c7432e82c11492000403580950dca115445e407b80621aa40428099061e0c0c08b82ed03ba00d433680b9010e4f3407c807b04ee1b9403580e315b901ee01886a9010a02641878303022e0bb40ee80350cda02e404393cd28220b0403d8a4f012b03e42678094810f00c48108967006a0c3ca0889610bb219749e680f9099e0c0c35489ef022e19b417681dd0582432400084bd00d6021c33986e5056e3c849fb853d1a163a1a05cc02301310256201882d00d5021601580850172050c4d3802b028623c401884b90cfe4ffca0f93fb135602044ce859504d6176404a86050f7a1efc7ca876f226642fa05cc0850172269c0118ab28173026401893ed017202f4011865d060600d4354830b23ba504404082c11492109c0008a89097a11a40e440bd804624c205cc023156d02de0118962810b0214018867f016e2acc49a8ac127fe507c04084f3152d02de018867f016e4ffca0f8081017202f432e84c6817b197c54d40b9927240e435640b7825202660a2802a810b04a444c802a80bf00d4199820f139d00ae018802b1cd200d4018830300563ddc19a808500be057a042c03101e600ae04280b9013200ac3c48ab2805702140188303005502160188303017200d404280c500620c0c05c8035010a00c41818035017a00c418180b927da026405b8035019a)) (q (ReplayFast.packedGroup 6 0x7c46294049809237c462982091bf1012606e80491d31037610280dc81e3353c0f58d6e81bb080c6484095812a0a7a06bcc5703d207d460e40c9911e08d467440a399ee08046104061801a0184008803505fe0372030c0611aaa36aa030c0c91aaa0bcc006832b05fe028c7468d3920d21c8c75484e7051e39cc758902900520182051c2ff001a004405180d7006903be006803503ea08041d38e1e81db223c67840eb9a6e34241478d1281cf371c71e81f918e5037605180d7805202042d0859f1531032600680a51aaa0362023c00d006a011c44540c79b7a4a5c71d40a98656131202bc3291b7d013e6b8824716c6144c63e82951895012e0088fbe807f35bc6a781ed188500b66a78d89052a36ba011c61b0165006e0a9814f262242a401a40178456370401a400980460bfc00d802300120c7400b814f02a200b40cf883e805b0c24004401b80120c240a7802300120c7400b81510396003401a84f909d600fc2b685cb0059002600b800d006a053c0a880090036012c054803f910213f42758651007e21ea025c00d006a054c0a78151107e056402b401b80464f34163832b003500fe0a9814f0c6e398c71c81e31bf5006e00880290f122354466882e8013005c006803509f2054c0a7801b001213ac2e580df02ad00b60a9814f110202042cf813a802f002c011800d006a13f427c814f0036002400b84eb02aa0c7c1948171110200b42e580810b3e39cc746828d1bf100b600584f900360c7c004801709d613f41948171065a003401a814f04fa1ff441f8159013e013a011c47b02a6053c0aa803f064600b401182970516377a01fc00d006a054c0a78a7a805b003401a8153029e05546f88e6f14f60a341918e808047003401a8de91d0207ac713401d864e00b200cc0290101002e005802300522094005938501ad002e005867f0027003401a82f5007d002e006801900260cfc005801d0096491c25d85c88097003400c804b09ee13a406384bb0191031e006800b09ee13a42e88169001a031c06cc00d006a0364196805a81af004c06e80d711a10376009802910f9035e76b801981ae012c1f68019001a035c27b84e90b961fcc42e84fb002613a400c864f117e3aa206bc00d006a006405688d905f6004c4688453000213ec274864f0016007407381691f423e3c66f81250fc6081c35e401981ba19fc006800b09ee006404f80d702210376006801909ee0bfc35480dc81af077c06b40dd83be0c2c14c40d780960d0c1a080d681b300340da8034819f08146ea4013801a002c2748169002501b618591e68027004c27b800d0032077c27480cf0b9601b2067cf7d0026044427b800d0032077c1a1840509d201b495585cc80db00340058019013e00d403680ce802700340058019013e012c1a184f70682077c00980d790a6035c1f0401389ee003400c81df0016027c01a84e90616004c067827d02ca01b60638047865a32e2009c61b09ee003400c81df001613c4274816900260b2c2b680471562446a009c04b001613c4009806d02ee08dc1f586170eb6108a06bc60d0c2a033e0068035001613a40b4888a81934ecc1f385ca818f13dc00c81df01650316448822f0069030e0628fc11c3e07cc72f40b384623c5c01a40af867e148c2994035818602cc01a80c7278e02ba061c02313d600d405693c7062a3df401480c8815f02bc0618e68815f02bc0568a3e818f076418a40b39efa00d2057c0351efa07bc48d4035819e031c18a81d9018e00d435780d720f2036420580b3015e249206cc3150186194c4588dae81af033c80e40c78cfe033c35a891b14ea29e407e8035819e035c35a891b147e29d44c880f9006a031c7fa40d7819e0c540ec86af01ae41e44c340d7819e1d3480e40cf804600a44c393850052290a066c0110de1031e267840303160c5425e82ff061647bc3549174816700046d180010166031c47740b381661dac063814313120fd44c9891b0d6a0fbc86f40b3818e02cc3a6901f130d02ce06380b31b462662059c0c7019a368c4c980c712360fcc4c583ed01662632066c0c71236033406c87f11496050c4cc40cd9236033406780a50bee1ad42e78f9314c1033e2a680f71235033648d83e51552299c32e80d90fe23b62063c7cb123502be25a801108060c343578f7b25aa19ac05785e51b66273a057c4c908ce1abc56781291f5202bc60a8081206e37bc1f78a36818b3f040f281ff1c6902e6a0080b91bf207cc6e240b983d6081471a40ab842a4612053c2db16b10286599927c813349ec5b34095812a08141018c3e812b30c41048d4a8107079460d406b83fa07c4674405d840607c46e2404d8412397a014d029061200a400684d1015a008c201806b028a013418a82ff0d5212f436c8807066e2d5c8bf8619243a03fc12f882105ce0a8c02e404d804613440a2806b015a100c184800d009a0bfc3548faf097a1b640528b5722fe487407f802c809b008c2688145235a008c268814500d600a4179804d04be0ca413e8d931b360af41c5404d804613440a28309009a0b1419c404d804600a402682c7159a020c1368edb1201020e0118983270a28c2035c06b0612003404182c504fe008c2688830811f30dc61c81f71861020e184810300d700a400682f305fe0c5403582c5159a023c04a406b801a00a417f83150046) (ReplayFast.packedGroup 6 0x7f4150407d811e35d41018d4280ef05c42928191033207542808033019205dc0bd83cf034a01f49858625010201dc5dd8b2b036e08b2040c67702fa33fc06980750bee15b41ce81aa80ef05c4064817b00fa4c2c27a8191000a075403b81c9027d01de0bd807d261613d40bb8677019206640be850103aa05c42fb856d00ee0e7403a8c2901da349c69680cb02de0d1464b407782ee06642b685f70cee03240be850102e2020469380771a5902060bb81990ada17dc0bd807d261618940d28525079e19dc0be850103aa05c40408077168a30940f381b719d902060bd807d261618940d28525079e07540b881ad168e06da03ec1770a0205c4474806102ee14040b8928f012211ac064807d05760644019800503aa06642b681d110be020407641b785ae024424e41a582f612240db81a5075a01d2116cbb303ce2e620d6ccef03ce309a0d5ccfd176a01dc67d41a582e203240ea81a4810306b40bf861f045a02020bdc0c903aa05c4366817b034b0654076417b8d9e1b2436680c903aa05c40768b4905ae2d2c24e4177819201f415d81d5032205c431782ff25da194c97f817b034a0d5c0bb8309260505de160817682f7001409fc34b01d9032609f80c882ef004455f8347156503262ca81d502e21494064413f85a201f40ea8171027e0804617413f857605da05fcc5f03d2324203ec07d0656075405f80e9988636ac1008d7e80fb075405f807c8147028c689409182e2140406981910066000c0488198817f05c428080d3032200cc0018199012202fa069c6cd0466056410388e9276d02461dc86cd034a01d40d591b5276e02440bd40bf8d9a02fc0b88191036e18942928501043a0014084823705e102fe0c88033000a000c0ea8199091a126c16982350d9a0b5c0db862300ea081c99583e7047208dc19c82c50fb6010c05f843d01d204fc0698e5a847300448f74237863a092a11ac2d703aa22341958d7884671b3497f81c8846306fc868421385ae084a115c0590455043608684a705e63da2117cb4d16a60a345a8406580ca364a116c22d19fe34042fc8cfc845b08b42fd85ff1a5d08b669685fd1a6908ae624828f18a108a69438cce84432e045b282951729087e5c18b67052a2e5a10ec627275904c60988d0c84372d345a781f9165d086628083c4833f067c34842158a4204f2109c239039d035e06b8cfe8423141c1b8823a83c33aec31f86fe80330064009409f83c2027a041c1e1010501d60f084b08087078403a403583c2010a006c00d006906ae0f081aa81ab078406a420f83c240c20b1c1e102c5060e0f0818280830784020407183c201c207fc1e101fd08360f087e484170784174420783c20ae20fbc1e10e4507d60f0922883df078486641eb83c22b3a0f2c1e1150d04260f0810883c7078471441df83c2370a0eec1e11a2d076e0f08f9083b307849dc41d583c238fa0e9c1e12355073e0f08da6839b078475741cb83c23b720e4c1e11191071e0f08c80838b07849bf41c383c23fe20ddc1e1271d06de0f08410836b07843dd41b383c244720d2c1e114bd06860f081ba833f07845db419983c248ca0cbc1e122d906560f09172832707841aa419183c241820c7c1e125c506360f09322831707848a7418783c24c720c2c1e116d906060f090b882ff07843a5417783c239020bac1e1226d05ce0f0921c82e30784834416f83c23ca20b5c1e11e9d05a60f08f0082cf078475a416583c205a20b0c21b0069057e10e803482bb07840b0415b83c209fa0acc1e10b9d05560f085d082a308cc01a4149845a00d20a3c229006904f60f085ca8277507c01a4113802219248b385231ab5027e038809f022601fc176413796de04dc0f281e316bd04de5bb81eb16b5020e1fa8082826b026c3f44133801a00d417f808d025304bc6724125824a04a40fe81ff185104be00682ff186501ae0358cf91846079c675412999fe082460e408387de1732035c06b01063072052c00d0149049667c8c2304023472005c00b070d048e0058a1e823f002c7ec411d801635aa08cc00b0bcd045600585a88227002c78d411180161a9a087c00b1ed9042e0058ee4820f002c08a4105801613fa00fc00b003d040e5ce8181173d0406006918481fb0034672803481f708141048c4a81eb13d4273800d0c8a174206fccc3198a0a3465d40998a3a4bf2034cb8916ce0a345c140538022014a02cc05918fa0a546374059851a0a6c63a402b8016016400682b900c200d4004802b23ea23249db846b0b02160c2c38253077a06ba015c06100d202640158dbf1c960b4c16a82d1113a2dc41d9402b80d20164006802b006902c65b38b3d03f22df204cc069001a00d402c81d5035e02c400680351a0a078c670406980b2003401a87ff208e08946828cf303ce30ba02cc32d00b208946684059801a0ae402c93b701c6392a02cc00d0572018425d80df00b24bac07a85cb2002161c07b405981be018425d800d006a089407d806908260cb46c9805902b501a69b980690b96161c04c40fb844a037c16b80f7865a003401f803481eb12ec47491f50841037e8238061078212ec00682b901ea47d4210803701be036c6df40f580c20f0425d832d001a37b415c928f16ae002c01b8009183e2872079c437088e1a4a00ec31f001a007401a40dd81ba07ac1c840dd9be2))) (q (q (ReplayFast.packedGroup 6 0x42470b8838800f006c18584cf0b0e003428e81550d96001c90f8a1101fd001e2c3800d0a3a0554363821700360c2c0288143066601cc097805d058a001c8f792a280e7085c047406f8b0e003403781550a4201440528075065e01ca03ac587001a01bc0aa851d0a2a148402880a500763eb403a832d00d501be028801b0b0e029400682ff00de3eb40418ec31af6145428e80fd065e01d2041c051003600340378fad05fe0c2c26780a501060cbc099923b0806022e25e80fe81070bfc1858143099e0034199819503761aa413e8619213e04bc22180750d960622037c2ff0616050c2678153001a01bc529923b02660cbc90f9183032a1b2c8f789ef036d01be2c381530106003200dc58702a60144006808b003602547d6806f02b2020e0c581dd1af6043c01d811d065e04ca037c08b0036003404a8fad08de161c0a98083016603b4037810f02660b2c20e40b380a20044052800d02aa147428f803b254e0cbc0008c6b0c7e0bda041c46f0b0e054c006852102720554041811f022604bc3ed8696812b022c04a84b9001a1324052809b967603fa00dc00f00363b0a04ac08b0022161c02880a5001a0554290851d012a0df441c40958116161c00681550a3a147c9538e170211024e5b28b670939023e05280fc8117051402840859e9a10a203ac36f06e6080c6f48dfb0cf237d2039c32b19c901ae0428ce480ab20e406d883a80a301442c3800d00aa055428e852100d601b6168802c80d701442c3800d00aa05540ac80a50c361484036405580aa0144035800d0b0e35ec28e8f7e80db01f4006406b80a2161c0a8808b011201ac17f806d000a16d402e8075011e01cc1728a6e811f01442c381511c2e334203ac0510b0e0544045808900d60bfc03680050b6a017400a80a5001a1b1c0398ce50d961b1c19191950c4e051c9c6407382a6029400680f50d3204542238445166a183c30c83230a864654151820c80db00142da805d014a003413e87db166a0d74363869880d70bfc028929d066a0b6c149405d82ca0032028c00d014a356462140318d52027a00ec195039a0862007c0a5003a003c006801100620144197809480a303ec0964031801a00c400892348063003400d8159097200749938f7e803b003400880a519c9003e0068e09001e00340088ce4801f006c33b800d002200c40ee800f028600749a181b507d2161c0608e0902da3824049809b128a23d406e80b51955007600680311c12006c0088051264e0072028d23500190076006801b0062056415d8e0909720044264836f06e61b5c249800d01fe0172007c00d057600c4704801b02b2004419a8f65001e014421c801d07c20e6412d851d1af5007690f801c80a305640d9851d04b2219a018c00d0022023a011ced30dda05fc22084cc803f0654171401b8036004400f833b07e60034704802300623ec430c80948063008c00d8011003e0cec01886191f6100c600d8011003e0cec01183f3001a38241fa827d0cee3ec42bb851b03c63682011c01b0022007c19d83f3001a382413e83f50fc219dc011812f033a01ac6d04023803600441f9800d1c121f8433b802300d6012200fc05100361f8400f83f507e600440368337027e0c1403980cd006101ce00f9006806300347048001057619dc018936d05ee2f9464440318c6a0bec22b803080db186c00883f3003600347048da100361f843ed800d02c6006c1f9800d1c12004404a4051803601cc03a832300a20044036817880a30fb402840758022475a039c3ed00360fd43f087db07e6003470480c100e6024c5cd8463181d007e00d87e107e6007c33b800d0022008c97a806b00ea040404a4075801a3824059406b80ea4b72011c3f3001a0044704806b0046041a035cf6507da12e41f9859118ba082c36380891135006e1f9800d1c12034c00d806b002233940068011018a1f6c09781c5024a161c2908154818b0794006406b87e6004408380c50a42007c03583f51ab501ae083800d0fb60714035401f801a06640f287da8037034c00d801106660fcc0068e0909b60fb444b8e09002213242c8810905c6100c70b8b43167607f45a0401b80220fcc0068e09018a032400d861f0b1a0fd40a88efd000a00540ed80e10249006e1f9800d1c12004406482ab03b603141f685910666006c26484db024a039470b803d003e102417140d381a618641f9800d1c12004402480d304fa070c00640d384fa003409a816301a503ee07d8c7b04063792069c3f3001a382400880d2833b149415692f503c504d6037832f064e09f41f9800d002206741b783f5281a04d20cec27d07e60034704819d041205cc62f81f31921082610481f102e638d20cec3f3001a3824008805d02db037462f405d80ba003209ac0731c1206740b681351909082e2c3815080a344147fa80511a4106b60d68a7a83a307dc2738eb0839b042400293ca839314741e0821c809b39640268c6c81e303c46cc41b78d524dac8ca41ad8186411c44b41ab9b3236ac1028d4e815f02bc8b3406780ce364a013c0270421011e02380b2834b082c006417b846207320a4c88b029105461a5800c828f0ca441e413fa6aa0d841ad80c8820f225c0a340ed88de004402586d512ea1a9408a40d38c360122064c79f02a102460388106811f382402440818a42339203ec07d011e) (ReplayFast.packedGroup 6 0xbe006802f008607544ac904702f601140e98e091826064c17f8052808b003c71c8ea903d2398a021c07b001e003400c832d004100660078e3b0032399a019c2bb001e0bcc006832b046235bc967806680470034011808d001e03dc0d7401d92b20072011c959011a0076019800d0037063c0034019801e38ec5c28a20800f003c0038e5f010e31b2007c00d001e006419481cd00360b4417f8cd7004600aa00dc00f18260422007c01905a2006c00780568037008c03082ff00320cb419482d100ca006400d801d032212ec002807280470b4400c8329065a09f40cc80230696304c06f402385fe13941e783cd003209f40cc832d06520b64168822f01be105402540198032298c00c80630086013c022805900ee008c0298d3c80b3013c02182d116e5011600c802b05a201645b94043809e00640018587001201ac01580430b6e038c13a846b008901ae00c80638da21b347bf40438032018c0c680b10085018e00c818d009e194c035404fa372038c00c91b9031a0cac10d80438032000c25d840305b2161c0e740238032000c03b8da927950066027804300ee02a40218077009e01b400482ff05a20b3c16b806300460ce40718019080609d420a846b0c961074091404f80da022c037807705a201fc027406f80fe0cac0f78cd080db010c0bb81b100860bfc97f80aa809f07bc5b94043801e0b44021806d0656013c03f81ee80db003c0364043801e0b4466b832b0451003e007832b0652003404e80e8801f003417f82d1059e01bc19c800f013a010c0ec861f001a304c0bf406f85a20cb403780850019022e006808b011e0ca40cf408f811601e400682d1011e1a440ec8042811f022c00682cb02c501e6006822300f23c4a045c2cf05a2089c00682d905ae015c098821f044206c40718acb01aa3762042c1670079020e28e8012810302e4006407b877a000a03ac0d1021d01ce1e6834a8027161c09e401180221344009404d800e0132037ccc5199e0a3c661402785e6049c01381e112e501a62dd800280c72cc416880a080a3100c5b0404381d604ac1008c668047008c770403d98260d2a003cd97000e02fc648804303fe324c6428181059e30541218c86800f0804003803d1a71001e10081fd1d321404750825f00ee3aa40f38e3502ca057428d82d11d4639cc1478e8d046206a460580071c29010e6cb825f017e32442fd857d03fe321403b8501192a322c285833d008605f402881650a360b446468c770a560534147862118fe42ac27081bf0c761d740cd8ba680a300f46174043838a30ba011c04319c1006600c800f00460cb41958b73018e008c00780190656036416c8061113a038c03484bb0095010e0fc81fb18f60a340734019801e008c19682d102923c940ab400f80460cb403b832b00c6014400c806f001e080416880ea80330cb4011806300a20064195807703b21a44021406f81ae0b440518d03051e33d2021c05301de3aa200cc06300a2140401180610f0e0c84195832d00ee12ec02183c5084210ec1c9839503ee076437684e30bd600640778d8727be3a8a031c32d00ee00240fa819709ca139c08e80630082014e0568052808712ec0214063832e0cb403b851b004601bc0b580631d5101be96a8bdb0031018e03b8e6303d238e2028c32d0046014405f8c6c80a30cac196807705a2325463f828f18ed003e0f38201001d008e195802a801f38cc67885011c5e14440e281d91c62008c007828f00f63882011c5011c5e08c45f6817d038206a40dc8e311bfa38741b8852d004609942ab404b859e0b441094045883a0412014cb8b16ca08145c8400f911a31647128c7b03e239ec4ac8045001e3a2c0b88d12801f07c473d800f1d0a141c01481c51a2500a61b8833d029605f40d38e0f0a5a008c2ac863b0c62066c3ae81d709c1008e1b887af0f621d7c3838cbf012e175a008cf7b0ce219ac00680110d5e0c3496a80290b1a0d2c0118015079100a6008830d0d5e3dec338866b139d009e0138029004e004405e810d11e1009e36f8126803707540af400f8a020582003c0cb04ca009a001c00d00a2001c00d806f065a0cbc039807502b2061c0ee800f0a421bd409781a11af604440de8501009600340ed816523aa000c0028ef91572018a007c00d001e3eb405780e3010207b40f88cda810333ac1018cd280eb186c037407380de0034039861b02b101ce028806f064e006c00680a5000e0cb403981f1246a38b4290812f0342069c71b82571bfd01ce00680250dea48d2037c007014a00340d78007003600340c68d0503ce33ca02cc17300ee442200dc01b00b208940528c2e80b300340528007112e186c02c4063828602ec4364059801a01840038051014a0164193889680b3003402c81b3000e029462f8c9304a2321a00dc00700a20294006801b014a001c02ec1af001901662908007014a00340d7800d0a42001c02880a500370cb40b6400780a2029400685870036050c037800700ba05640aa85210a2a0164039832f04fa460c1b981a30212060c05b80632496040c5d1405986560b441158059189501ce040800c80bb0bfc00d830b00ba0ccc052800d00e61f6c0944073800e329202ec05105fe001c12d88c30cfe006c1858143099e0034197921f0282110c039808b00b901ce90f81dd01090176006827d025e)) (q (ReplayFast.packedGroup 5 0x844934001800a00340128023003a133c08b8195001e000436283bb0b1d00760128023001a0654002800f003a00041dd82e3010100960068e090049008e00280568017001c002800d0d52002c04a80228017003400185af009212fc0a98f7f00ea10d421b80fe800f002402f8005001a001c031800b01160b6c16e82df0122005c02e83b30005002e5b98dbf0056021401b80348013018c185814500c1001e002800d0016001c001803b0b5618640348009023e1a5c23592fd01c62dca012c00d000a003a011ce09001d001e0268005001a0094003800e80430c2403140058022025c00681f500460274010800500b100868238022800b0014184800d004602740e9811b004201bc0b48327037207440434021800a008c0068031013a0c9c13e86b3042a0082018c03901260032011c011012d0016006802304fa022402080048047004404b800d004600e40a7808d00621acc10a4023813a00340118055013102060a2806a80ab020400681cb0072053c046849700da01542074099837201ac008814480171a4430c800a812f00140068f7500530bd40124001800200a203ec00100f900c60008030812b000439840938002077a048c001026d023e00081c6811b000404f408b8002029a01ac00100690226000923a810f0004502408580020322040c00123cd005e000801680f300045c6407780022e2a039c00105d501be00082ee80db0004173406b80020cd2033c0011d0101960008e9c80c70004199404d85ea0032002c001001a01340c78005041606b2019c1fb00650186000833a809b0004026800c80b30004061800c80af00040404055801a05d407c809080a707fc067404f865e012e00080f08093000409d8049077a48d2024c001017204ea023c001246901160009235021202240ca84bf0d52024c1018b3d0135009600080248087000472c403f800237c2019c0011d3100be0008ce4805700040b88ce5000205c44fe4027800229ea011c001018500760008b92803700040d5400b80161a4200cc0010171002e00580090abe1594079801908d6042c0f54019800215b400581851072015490d400b8016003e0008048801715b40e14007a496083a000c00b001e002400c801d001a0cb4190832b05fe06bc00d800700ee00ac0c685210b2a000c08c8da900022c4c013401d8032003c00682ff1f3e008401f8329047e09f40154019801a072c7918cd1001a072c7918e09065a0cac17f801903aa411c020807900a6011200cc0191c962dcc1e181c8801700cc011800f001200340178b3d18fe0074629804705360a340018c951b921b3416991f70132002c015401d803a) (q (ReplayFast.packedGroup 4 0xc1978005001a01ec00340038012003c001800b00020014006807d00b6056c084820701060b1400a8289005900260068009001e001430d807c80130024007c00b000a0034531801a8013001402d800c80070034005800f000a004400184bf0012011403c4011801a002c007800500b5003e3548a63012a3822005c005000200340278026800300140068001003200440008005001a003c03f820f0051000600880008013004c02440018012000c002800d000201ac0058049097e011403b8079003d002e00080610c3600040358009000a0034023858705b6023a000c009000a003402380010016005c8fb8005001a161c01e8e4a802f00240058017064e003403685870c36023a00bc005005e0032005c0010012000c002800d0b8216bc02484bf1efe002c0d28051002e018c05882e2802f1aa425f8049001a0c9c0398491039d002e00184bf00163dfa009c0ff008a01da005c0030b5e0014024800d02de0b6c313812102890026005800514c60034009800900d9004e0088001000600145318049001a47dc17a8067007e0a6c032400b801a0014531804a80130c9c0134007800e0024019803e8013014c98940078086014c72f4001801600040068007001209f401d8013000a011c03d8001800a000400b808500fe00340038071041e) (ReplayFast.packedGroup 0 0x8003065e0014006802f0002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30448 : (runProg 6 (evenMask 217) (s30448,get4 s30448 0) p30448).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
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
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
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
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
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
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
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
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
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
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1046 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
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
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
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
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1308 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1320 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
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
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1536 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1537 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1538 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1539 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1549 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1554 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1592 := (m.upC 30 0 [22, 14, 62] (by decide))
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
  have Z1625 := (m.sepC 31 (by decide))
  have Z1652 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1653 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1654 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1656 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1657 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1659 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1662 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1663 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1665 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1668 := (m.upC 31 1 [27, 23, 15] (by decide))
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
  have Z1753 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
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
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1861 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1880 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1898 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1968 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1983 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1984 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1987 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1989 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2028 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2029 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2035 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2038 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2041 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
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
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2195 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2197 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2200 := (m.upC 41 1 [45, 57, 9] (by decide))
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
  have Z2235 := (m.upC 42 1 [46, 34] (by decide))
  have Z2236 := (m.upC 42 1 [46, 58] (by decide))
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
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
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
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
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
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2636 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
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
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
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
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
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
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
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
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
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
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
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
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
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
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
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
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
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
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4017 := (m.poolC true [7, 37] [16] 0 0 (by decide))
  have Z4019 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4037 := (m.poolC true [7, 59] [16] 0 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4041 := (m.poolC true [7, 61] [16] 0 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4277 := (m.poolC true [19, 35] [16] 0 0 (by decide))
  have Z4279 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4280 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4305 := (m.poolC true [19, 61] [16] 0 0 (by decide))
  have Z4307 := (m.poolC true [19, 61] [32] 0 0 (by decide))
  have Z4340 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4345 := (m.poolC true [21, 41] [16] 0 0 (by decide))
  have Z4347 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4361 := (m.poolC true [21, 61] [16] 0 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4489 := (m.poolC true [26, 41] [16] 0 0 (by decide))
  have Z4491 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4497 := (m.poolC true [26, 55] [16] 0 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4499 := (m.poolC true [26, 55] [32] 0 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4505 := (m.poolC true [26, 61] [16] 0 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4637 := (m.poolC true [37, 59] [16] 0 0 (by decide))
  have Z4639 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4677 := (m.poolC true [41, 55] [16] 0 0 (by decide))
  have Z4679 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4685 := (m.poolC true [41, 61] [16] 0 0 (by decide))
  have Z4687 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4697 := (m.poolC true [47, 59] [16] 0 0 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4699 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4701 := (m.poolC true [47, 61] [16] 0 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4709 := (m.poolC true [55, 59] [16] 0 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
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
  have Z6026 := (m.poolC false [3, 63] [40] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 15] [46] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [40] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [46] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 15] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6252 := (m.poolC false [15, 24] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [15, 27] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [15, 63] [40] 1 0 (by decide))
  have Z6292 := (m.poolC false [15, 63] [46] 0 1 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6448 := (m.poolC false [20, 63] [46] 0 1 (by decide))
  have Z6452 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6520 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6530 := (m.poolC false [24, 63] [40] 1 0 (by decide))
  have Z6532 := (m.poolC false [24, 63] [46] 0 1 (by decide))
  have Z6556 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [27, 63] [40] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 63] [46] 0 1 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [30, 63] [46] 0 1 (by decide))
  have Z6698 := (m.poolC false [53, 63] [40] 1 0 (by decide))
  have Z6700 := (m.poolC false [53, 63] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [57, 63] [40] 1 0 (by decide))
  have Z6712 := (m.poolC false [57, 63] [46] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 20, 63] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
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
  have Z7198 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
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
  have Z7244 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 29, 54] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [15, 18, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [15, 23, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [15, 24, 27] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [15, 24, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [15, 24, 57] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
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
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [18, 20, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [20, 54, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 24, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 53, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [30, 53, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  intro h12 h14 h16 h23 h26 h27 h64 h72 h76 h78 h87 h90 h93 h96 h104 h128
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u10 := (R u26 (R u14 (R u12 Z471 12) 14) 26)
  have u29 := (R u93 Z1466 93)
  have u32 := (R u96 Z1625 96)
  have u40 := (R u104 Z2049 104)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s30448 := ⟨⟨⟨⟨⟨⟨(R u1 Z18 1),(R Z4017 u72 72),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1111,(R Z5362 u27 27),Z1111,Z1111⟩,⟨(R u45 (R u43 Z2103 43) 45),Z6851,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨(R (R Z2861 u40 40) u64 64),Z7502,(R (R Z2861 u40 40) u64 64),(R (R Z2861 u40 40) u64 64)⟩⟩,⟨⟨(R u65 Z227 65),(R Z4506 u27 27),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1254,Z5506,Z1254,Z1254⟩,⟨(R u45 Z2311 45),Z7005,(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨(R Z3077 u64 64),(R (R Z7740 u64 64) u128 128),(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩,⟨⟨(R (R u12 (R Z586 u10 10) 12) u16 16),(R Z4782 u72 72),(R (R u12 (R Z586 u10 10) 12) u16 16),(R (R u12 (R Z586 u10 10) 12) u16 16)⟩,⟨(R u93 Z1554 93),Z5850,(R u93 Z1554 93),(R u93 Z1554 93)⟩,⟨Z2522,(R Z7235 u10 10),Z2522,Z2522⟩,Z3339⟩,⟨⟨Z991,Z5205,Z991,Z991⟩,⟨(R u104 Z1875 104),(R (R Z6530 u64 64) u128 128),(R u104 Z1875 104),(R u104 Z1875 104)⟩,⟨(R u113 Z2708 113),(R Z7343 u16 16),(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3707⟩⟩,⟨⟨⟨Z35,Z4196,Z35,Z35⟩,⟨Z1137,Z5406,Z1137,Z1137⟩,⟨Z2206,(R Z6907 u10 10),Z2206,Z2206⟩,⟨(R u49 Z2902 49),Z7584,(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R (R Z295 u72 72) u78 78),Z4637,(R (R Z295 u72 72) u78 78),(R (R Z295 u72 72) u78 78)⟩,⟨(R u26 (R Z1333 u10 10) 26),(R Z5689 u27 27),(R u26 (R Z1333 u10 10) 26),(R u26 (R Z1333 u10 10) 26)⟩,⟨(R u45 Z2330 45),(R Z7055 u16 16),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R u45 Z3119 45),(R (R Z7829 u64 64) u128 128),(R u45 Z3119 45),(R u45 Z3119 45)⟩⟩,⟨⟨(R (R u14 (R Z694 u10 10) 14) u16 16),(R Z4808 u72 72),(R (R u14 (R Z694 u10 10) 14) u16 16),(R (R u14 (R Z694 u10 10) 14) u16 16)⟩,⟨(R u96 Z1654 96),Z5867,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u113 Z2555 113),(R Z7263 u10 10),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3437⟩,⟨⟨Z1007,(R Z5252 u27 27),Z1007,Z1007⟩,⟨(R Z1964 u40 40),Z6719,(R Z1964 u40 40),(R Z1964 u40 40)⟩,⟨Z2750,(R Z7388 u16 16),Z2750,Z2750⟩,Z3763⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4268 u27 27),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u23 Z1155 23),(R Z5450 u27 27),(R u23 Z1155 23),(R u23 Z1155 23)⟩,⟨(R u107 Z2233 107),(R Z6929 u16 16),(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z2973,(R (R Z7642 u64 64) u128 128),Z2973,Z2973⟩⟩,⟨⟨(R (R Z350 u72 72) u87 87),Z4685,(R (R Z350 u72 72) u87 87),(R (R Z350 u72 72) u87 87)⟩,⟨(R u26 (R u12 Z1429 12) 26),(R Z5706 u27 27),(R u26 (R u12 Z1429 12) 26),(R u26 (R u12 Z1429 12) 26)⟩,⟨(R u45 (R u43 Z2383 43) 45),(R (R Z7176 u10 10) u16 16),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,(R Z3182 u64 64)⟩,⟨⟨Z776,(R Z4873 u72 72),Z776,Z776⟩,⟨(R u113 (R u65 Z1720 65) 113),(R Z6186 u10 10),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u113 Z2617 113),(R Z7294 u16 16),(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3491⟩,⟨⟨Z1030,Z5292,Z1030,Z1030⟩,⟨Z1988,(R Z6764 u16 16),Z1988,Z1988⟩,⟨Z2777,Z7414,Z2777,Z2777⟩,Z3829⟩⟩,⟨⟨⟨(R u12 Z152 12),Z4363,(R u12 Z152 12),(R u12 Z152 12)⟩,⟨(R u23 Z1202 23),Z5487,(R u23 Z1202 23),(R u23 Z1202 23)⟩,⟨(R u43 Z2250 43),Z6972,(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨(R u43 Z3016 43),(R (R Z7686 u64 64) u128 128),(R u43 Z3016 43),(R u43 Z3016 43)⟩⟩,⟨⟨(R (R Z507 u76 76) u78 78),Z4711,(R (R Z507 u76 76) u78 78),(R (R Z507 u76 76) u78 78)⟩,⟨(R u93 Z1506 93),Z5824,(R u93 Z1506 93),(R u93 Z1506 93)⟩,⟨(R u49 Z2505 49),(R (R (R Z7201 u10 10) u64 64) u128 128),(R u49 Z2505 49),(R u49 Z2505 49)⟩,(R Z3232 u64 64)⟩,⟨⟨(R Z930 u90 90),(R Z4894 u72 72),(R Z930 u90 90),(R Z930 u90 90)⟩,⟨Z1782,Z6316,Z1782,Z1782⟩,⟨Z2662,(R Z7320 u16 16),Z2662,Z2662⟩,Z3635⟩,⟨⟨Z1095,Z5311,Z1095,Z1095⟩,⟨Z2048,Z6801,Z2048,Z2048⟩,⟨(R u23 Z2805 23),Z7444,(R u23 Z2805 23),(R u23 Z2805 23)⟩,Z3875⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4028 u72 72),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1115,Z5386,Z1115,Z1115⟩,⟨(R u109 (R u107 Z2141 107) 109),(R (R Z6877 u64 64) u128 128),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨(R (R Z2866 u40 40) u64 64),Z7522,(R (R Z2866 u40 40) u64 64),(R (R Z2866 u40 40) u64 64)⟩⟩,⟨⟨(R u65 Z237 65),Z4592,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R Z1304 u90 90),(R Z5675 u27 27),(R Z1304 u90 90),(R Z1304 u90 90)⟩,⟨(R u109 Z2315 109),Z7020,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3093,(R (R Z7762 u64 64) u128 128),Z3093,Z3093⟩⟩,⟨⟨(R (R u12 (R Z591 u10 10) 12) u16 16),(R Z4790 u72 72),(R (R u12 (R Z591 u10 10) 12) u16 16),(R (R u12 (R Z591 u10 10) 12) u16 16)⟩,⟨(R u96 (R u93 Z1599 93) 96),Z5855,(R u96 (R u93 Z1599 93) 96),(R u96 (R u93 Z1599 93) 96)⟩,⟨(R u49 Z2526 49),(R Z7244 u10 10),(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3359⟩,⟨⟨Z995,Z5213,Z995,Z995⟩,⟨(R u104 Z1882 104),(R (R Z6568 u64 64) u128 128),(R u104 Z1882 104),(R u104 Z1882 104)⟩,⟨(R u113 Z2718 113),(R (R (R Z7352 u16 16) u64 64) u128 128),(R u113 Z2718 113),(R u113 Z2718 113)⟩,Z3713⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4224,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1142,Z5410,Z1142,Z1142⟩,⟨(R u43 Z2216 43),(R Z6913 u10 10),(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨(R u113 Z2934 113),Z7601,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R (R Z299 u72 72) u78 78),Z4646,(R (R Z299 u72 72) u78 78),(R (R Z299 u72 72) u78 78)⟩,⟨Z1391,(R Z5694 u27 27),Z1391,Z1391⟩,⟨(R u45 Z2334 45),(R (R (R Z7067 u16 16) u64 64) u128 128),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨(R u109 (R u93 Z3141 93) 109),(R (R Z7851 u64 64) u128 128),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨Z724,(R Z4812 u72 72),Z724,Z724⟩,⟨(R u96 Z1662 96),Z5872,(R u96 Z1662 96),(R u96 Z1662 96)⟩,⟨Z2575,(R Z7276 u10 10),Z2575,Z2575⟩,Z3454⟩,⟨⟨Z1017,(R Z5256 u27 27),Z1017,Z1017⟩,⟨(R Z1969 u40 40),(R Z6732 u16 16),(R Z1969 u40 40),(R Z1969 u40 40)⟩,⟨Z2762,(R Z7393 u16 16),Z2762,Z2762⟩,Z3773⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4296,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u23 Z1159 23),Z5473,(R u23 Z1159 23),(R u23 Z1159 23)⟩,⟨(R u107 Z2238 107),Z6935,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨Z2984,Z7648,Z2984,Z2984⟩⟩,⟨⟨Z359,Z4696,Z359,Z359⟩,⟨Z1448,Z5799,Z1448,Z1448⟩,⟨(R u109 (R u107 Z2409 107) 109),(R (R Z7183 u10 10) u16 16),(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,Z3191⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z4878 u72 72),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1753,(R Z6218 u10 10),Z1753,Z1753⟩,⟨Z2636,(R Z7298 u16 16),Z2636,Z2636⟩,Z3501⟩,⟨⟨Z1036,Z5299,Z1036,Z1036⟩,⟨(R Z2018 u40 40),(R Z6769 u16 16),(R Z2018 u40 40),(R Z2018 u40 40)⟩,⟨Z2781,Z7424,Z2781,Z2781⟩,Z3854⟩⟩,⟨⟨⟨(R u12 Z161 12),(R Z4488 u27 27),(R u12 Z161 12),(R u12 Z161 12)⟩,⟨(R u23 Z1208 23),Z5494,(R u23 Z1208 23),(R u23 Z1208 23)⟩,⟨(R u107 Z2270 107),Z6979,(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨(R u107 Z3035 107),Z7695,(R u107 Z3035 107),(R u107 Z3035 107)⟩⟩,⟨⟨(R (R (R Z511 u76 76) u78 78) u90 90),Z4728,(R (R (R Z511 u76 76) u78 78) u90 90),(R (R (R Z511 u76 76) u78 78) u90 90)⟩,⟨(R u93 Z1514 93),Z5828,(R u93 Z1514 93),(R u93 Z1514 93)⟩,⟨(R u113 Z2509 113),(R Z7215 u10 10),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3237⟩,⟨⟨(R Z934 u90 90),(R Z4898 u72 72),(R Z934 u90 90),(R Z934 u90 90)⟩,⟨(R u107 Z1819 107),Z6404,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨Z2669,(R Z7327 u16 16),Z2669,Z2669⟩,Z3654⟩,⟨⟨Z1099,Z5320,Z1099,Z1099⟩,⟨(R u104 Z2080 104),Z6809,(R u104 Z2080 104),(R u104 Z2080 104)⟩,⟨Z2821,(R (R Z7452 u64 64) u128 128),Z2821,Z2821⟩,Z3879⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4039 u72 72),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1127,Z5391,Z1127,Z1127⟩,⟨Z2195,Z6892,Z2195,Z2195⟩,⟨(R u104 Z2872 104),(R (R Z7530 u64 64) u128 128),(R u104 Z2872 104),(R u104 Z2872 104)⟩⟩,⟨⟨(R u14 Z258 14),Z4608,(R u14 Z258 14),(R u14 Z258 14)⟩,⟨(R u26 Z1312 26),(R Z5681 u27 27),(R u26 Z1312 26),(R u26 Z1312 26)⟩,⟨(R u109 Z2321 109),(R (R Z7033 u64 64) u128 128),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R Z3100 u128 128),(R (R Z7768 u64 64) u128 128),(R Z3100 u128 128),(R Z3100 u128 128)⟩⟩,⟨⟨(R u45 (R u14 Z627 14) 45),(R Z4795 u72 72),(R u45 (R u14 Z627 14) 45),(R u45 (R u14 Z627 14) 45)⟩,⟨(R u96 Z1605 96),Z5859,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u49 Z2530 49),(R Z7250 u10 10),(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3393⟩,⟨⟨Z999,Z5217,Z999,Z999⟩,⟨(R u45 Z1898 45),(R (R Z6698 u64 64) u128 128),(R u45 Z1898 45),(R u45 Z1898 45)⟩,⟨(R u113 Z2726 113),(R Z7360 u16 16),(R u113 Z2726 113),(R u113 Z2726 113)⟩,Z3733⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4236,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1146,Z5415,Z1146,Z1146⟩,⟨(R u43 Z2224 43),(R Z6917 u16 16),(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨(R u26 Z2950 26),Z7623,(R u26 Z2950 26),(R u26 Z2950 26)⟩⟩,⟨⟨Z309,Z4664,Z309,Z309⟩,⟨Z1407,(R Z5698 u27 27),Z1407,Z1407⟩,⟨(R u45 (R u14 Z2338 14) 45),(R (R Z7136 u64 64) u128 128),(R u45 (R u14 Z2338 14) 45),(R u45 (R u14 Z2338 14) 45)⟩,(R u109 (R u93 Z3150 93) 109)⟩,⟨⟨(R Z748 u16 16),(R (R Z4844 u27 27) u72 72),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u96 Z1672 96),Z6044,(R u96 Z1672 96),(R u96 Z1672 96)⟩,⟨(R u113 Z2602 113),(R Z7285 u10 10),(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3460⟩,⟨⟨Z1022,Z5281,Z1022,Z1022⟩,⟨Z1976,(R (R Z6748 u10 10) u16 16),Z1976,Z1976⟩,⟨Z2769,Z7399,Z2769,Z2769⟩,Z3799⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4307,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u23 Z1163 23),Z5478,(R u23 Z1163 23),(R u23 Z1163 23)⟩,⟨Z2242,Z6944,Z2242,Z2242⟩,⟨(R Z2994 u90 90),Z7655,(R Z2994 u90 90),(R Z2994 u90 90)⟩⟩,⟨⟨(R (R Z378 u16 16) u40 40),Z4700,(R (R Z378 u16 16) u40 40),(R (R Z378 u16 16) u40 40)⟩,⟨(R u93 Z1497 93),Z5806,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨Z2435,(R (R (R (R Z7187 u10 10) u16 16) u64 64) u128 128),Z2435,Z2435⟩,Z3204⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z4883 u72 72),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1768,(R Z6252 u16 16),Z1768,Z1768⟩,⟨Z2647,(R Z7307 u16 16),Z2647,Z2647⟩,Z3546⟩,⟨⟨Z1040,Z5303,Z1040,Z1040⟩,⟨(R u104 Z2025 104),Z6779,(R u104 Z2025 104),(R u104 Z2025 104)⟩,⟨Z2785,Z7430,Z2785,Z2785⟩,Z3861⟩⟩,⟨⟨⟨(R Z190 u72 72),(R Z4496 u27 27),(R Z190 u72 72),(R Z190 u72 72)⟩,⟨Z1217,Z5498,Z1217,Z1217⟩,⟨(R u107 Z2276 107),Z6987,(R u107 Z2276 107),(R u107 Z2276 107)⟩,⟨(R u107 Z3044 107),Z7728,(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩,⟨⟨(R u43 (R u12 Z521 12) 43),(R (R Z4772 u27 27) u72 72),(R u43 (R u12 Z521 12) 43),(R u43 (R u12 Z521 12) 43)⟩,⟨(R u93 Z1518 93),Z5836,(R u93 Z1518 93),(R u93 Z1518 93)⟩,⟨(R u113 Z2513 113),(R Z7223 u10 10),(R u113 Z2513 113),(R u113 Z2513 113)⟩,(R Z3262 u128 128)⟩,⟨⟨Z982,(R Z4902 u72 72),Z982,Z982⟩,⟨Z1853,(R (R Z6448 u64 64) u128 128),Z1853,Z1853⟩,⟨Z2675,(R Z7332 u16 16),Z2675,Z2675⟩,Z3675⟩,⟨⟨Z1103,Z5324,Z1103,Z1103⟩,⟨(R u104 Z2087 104),Z6820,(R u104 Z2087 104),(R u104 Z2087 104)⟩,⟨(R Z2837 u87 87),(R (R Z7460 u64 64) u128 128),(R Z2837 u87 87),(R Z2837 u87 87)⟩,Z3883⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z4043 u72 72),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1131,Z5399,Z1131,Z1131⟩,⟨Z2202,(R Z6902 u10 10),Z2202,Z2202⟩,⟨Z2879,Z7568,Z2879,Z2879⟩⟩,⟨⟨(R u14 Z265 14),Z4624,(R u14 Z265 14),(R u14 Z265 14)⟩,⟨(R u26 Z1320 26),(R Z5685 u27 27),(R u26 Z1320 26),(R u26 Z1320 26)⟩,⟨(R u109 Z2326 109),(R Z7051 u10 10),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R Z3104 u128 128),(R (R Z7793 u64 64) u128 128),(R Z3104 u128 128),(R Z3104 u128 128)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R Z4801 u27 27) u72 72),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1614 93),Z5863,(R u93 Z1614 93),(R u93 Z1614 93)⟩,⟨(R u113 Z2551 113),(R (R (R Z7256 u10 10) u64 64) u128 128),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3432⟩,⟨⟨Z1003,Z5221,Z1003,Z1003⟩,⟨(R u109 Z1930 109),(R Z6714 u10 10),(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨Z2737,(R (R (R Z7369 u16 16) u64 64) u128 128),Z2737,Z2737⟩,Z3759⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4248,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u23 Z1151 23),(R Z5446 u27 27),(R u23 Z1151 23),(R u23 Z1151 23)⟩,⟨(R u107 Z2228 107),(R Z6923 u16 16),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R u26 Z2961 26),(R (R Z7632 u64 64) u128 128),(R u26 Z2961 26),(R u26 Z2961 26)⟩⟩,⟨⟨Z344,Z4677,Z344,Z344⟩,⟨Z1412,(R Z5702 u27 27),Z1412,Z1412⟩,⟨(R u109 Z2358 109),(R (R Z7172 u64 64) u128 128),(R u109 Z2358 109),(R u109 Z2358 109)⟩,Z3176⟩,⟨⟨Z758,(R (R Z4848 u27 27) u72 72),Z758,Z758⟩,⟨(R (R u96 Z1676 96) u128 128),Z6088,(R (R u96 Z1676 96) u128 128),(R (R u96 Z1676 96) u128 128)⟩,⟨(R u113 Z2612 113),(R (R (R Z7289 u10 10) u64 64) u128 128),(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3465⟩,⟨⟨Z1026,Z5286,Z1026,Z1026⟩,⟨(R u104 Z1983 104),(R Z6755 u10 10),(R u104 Z1983 104),(R u104 Z1983 104)⟩,⟨Z2773,(R (R Z7410 u64 64) u128 128),Z2773,Z2773⟩,Z3813⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4350,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u23 Z1167 23),Z5483,(R u23 Z1167 23),(R u23 Z1167 23)⟩,⟨(R u43 (R u12 Z2246 12) 43),Z6961,(R u43 (R u12 Z2246 12) 43),(R u43 (R u12 Z2246 12) 43)⟩,⟨(R Z2998 u90 90),(R (R Z7659 u64 64) u128 128),(R Z2998 u90 90),(R Z2998 u90 90)⟩⟩,⟨⟨(R u65 Z437 65),Z4704,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u93 Z1501 93),Z5814,(R u93 Z1501 93),(R u93 Z1501 93)⟩,⟨(R (R (R Z2460 u16 16) u40 40) u64 64),(R Z7192 u10 10),(R (R (R Z2460 u16 16) u40 40) u64 64),(R (R (R Z2460 u16 16) u40 40) u64 64)⟩,(R Z3208 u128 128)⟩,⟨⟨(R u26 Z894 26),(R Z4890 u72 72),(R u26 Z894 26),(R u26 Z894 26)⟩,⟨Z1778,Z6300,Z1778,Z1778⟩,⟨Z2652,(R Z7316 u16 16),Z2652,Z2652⟩,Z3613⟩,⟨⟨(R Z1067 u29 29),Z5307,(R Z1067 u29 29),(R Z1067 u29 29)⟩,⟨(R u104 Z2032 104),(R (R Z6792 u64 64) u128 128),(R u104 Z2032 104),(R u104 Z2032 104)⟩,⟨(R u23 Z2796 23),Z7435,(R u23 Z2796 23),(R u23 Z2796 23)⟩,Z3866⟩⟩,⟨⟨⟨(R u1 Z206 1),(R Z4500 u27 27),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1240,Z5502,Z1240,Z1240⟩,⟨(R u45 Z2301 45),Z6992,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z3067,Z7736,Z3067,Z3067⟩⟩,⟨⟨(R u107 Z557 107),(R Z4778 u72 72),(R u107 Z557 107),(R u107 Z557 107)⟩,⟨(R u26 (R u14 Z1538 14) 26),Z5842,(R u26 (R u14 Z1538 14) 26),(R u26 (R u14 Z1538 14) 26)⟩,⟨(R u113 Z2517 113),(R Z7229 u10 10),(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3325⟩,⟨⟨Z986,Z5199,Z986,Z986⟩,⟨(R Z1863 u40 40),Z6460,(R Z1863 u40 40),(R Z1863 u40 40)⟩,⟨Z2679,(R Z7339 u16 16),Z2679,Z2679⟩,Z3683⟩,⟨⟨Z1107,(R Z5355 u27 27),Z1107,Z1107⟩,⟨(R u104 (R Z2098 u72 72) 104),Z6839,(R u104 (R Z2098 u72 72) 104),(R u104 (R Z2098 u72 72) 104)⟩,⟨Z2841,(R (R Z7485 u64 64) u128 128),Z2841,Z2841⟩,(R Z3984 u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R Z4019 u72 72),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1112,Z5382,Z1112,Z1112⟩,⟨(R u109 (R u107 Z2129 107) 109),(R (R Z6855 u64 64) u128 128),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨(R Z2863 u40 40),Z7507,(R Z2863 u40 40),(R Z2863 u40 40)⟩⟩,⟨⟨(R u65 Z231 65),(R Z4507 u27 27),(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R u93 Z1292 93),Z5507,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u45 Z2312 45),Z7007,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R Z3078 u64 64),(R (R Z7747 u64 64) u128 128),(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩,⟨⟨(R (R u12 (R Z587 u10 10) 12) u16 16),(R Z4783 u72 72),(R (R u12 (R Z587 u10 10) 12) u16 16),(R (R u12 (R Z587 u10 10) 12) u16 16)⟩,⟨(R u96 Z1560 96),Z5851,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u49 Z2523 49),(R Z7236 u10 10),(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3352⟩,⟨⟨Z992,Z5206,Z992,Z992⟩,⟨(R u104 Z1876 104),(R (R Z6532 u64 64) u128 128),(R u104 Z1876 104),(R u104 Z1876 104)⟩,⟨(R u113 Z2712 113),(R Z7344 u16 16),(R u113 Z2712 113),(R u113 Z2712 113)⟩,Z3708⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4206 u27 27),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1138,Z5407,Z1138,Z1138⟩,⟨(R u43 Z2212 43),(R Z6908 u10 10),(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨(R u113 Z2921 113),(R (R Z7587 u64 64) u128 128),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R Z296 u72 72),Z4639,(R Z296 u72 72),(R Z296 u72 72)⟩,⟨Z1388,(R Z5690 u27 27),Z1388,Z1388⟩,⟨(R u45 Z2331 45),(R Z7056 u16 16),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R u109 Z3134 109),(R (R Z7845 u64 64) u128 128),(R u109 Z3134 109),(R u109 Z3134 109)⟩⟩,⟨⟨(R (R u14 Z695 14) u16 16),(R Z4809 u72 72),(R (R u14 Z695 14) u16 16),(R (R u14 Z695 14) u16 16)⟩,⟨(R u96 Z1656 96),Z5868,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u113 Z2556 113),(R (R (R Z7264 u10 10) u64 64) u128 128),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3439⟩,⟨⟨Z1008,(R Z5253 u27 27),Z1008,Z1008⟩,⟨(R Z1965 u40 40),Z6721,(R Z1965 u40 40),(R Z1965 u40 40)⟩,⟨Z2754,(R Z7390 u16 16),Z2754,Z2754⟩,Z3764⟩⟩,⟨⟨⟨Z87,Z4277,Z87,Z87⟩,⟨(R u23 Z1156 23),(R Z5451 u27 27),(R u23 Z1156 23),(R u23 Z1156 23)⟩,⟨(R u107 Z2234 107),(R (R (R Z6931 u16 16) u64 64) u128 128),(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨Z2975,Z7643,Z2975,Z2975⟩⟩,⟨⟨(R (R Z351 u72 72) u87 87),Z4687,(R (R Z351 u72 72) u87 87),(R (R Z351 u72 72) u87 87)⟩,⟨(R u12 Z1433 12),(R Z5707 u27 27),(R u12 Z1433 12),(R u12 Z1433 12)⟩,⟨(R u45 (R u43 Z2393 43) 45),(R (R Z7177 u10 10) u16 16),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,Z3183⟩,⟨⟨(R u96 Z813 96),(R Z4874 u72 72),(R u96 Z813 96),(R u96 Z813 96)⟩,⟨(R u113 (R u65 Z1723 65) 113),(R Z6198 u10 10),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨Z2626,(R Z7295 u16 16),Z2626,Z2626⟩,Z3495⟩,⟨⟨Z1031,Z5295,Z1031,Z1031⟩,⟨Z1989,(R Z6765 u16 16),Z1989,Z1989⟩,⟨Z2778,Z7419,Z2778,Z2778⟩,Z3830⟩⟩,⟨⟨⟨(R u12 Z158 12),Z4364,(R u12 Z158 12),(R u12 Z158 12)⟩,⟨(R u23 Z1204 23),Z5491,(R u23 Z1204 23),(R u23 Z1204 23)⟩,⟨(R u43 (R u12 Z2251 12) 43),Z6973,(R u43 (R u12 Z2251 12) 43),(R u43 (R u12 Z2251 12) 43)⟩,⟨(R u107 Z3028 107),(R (R Z7687 u64 64) u128 128),(R u107 Z3028 107),(R u107 Z3028 107)⟩⟩,⟨⟨(R (R (R Z508 u76 76) u78 78) u90 90),Z4712,(R (R (R Z508 u76 76) u78 78) u90 90),(R (R (R Z508 u76 76) u78 78) u90 90)⟩,⟨(R u93 Z1507 93),Z5825,(R u93 Z1507 93),(R u93 Z1507 93)⟩,⟨(R u113 Z2506 113),(R Z7203 u10 10),(R u113 Z2506 113),(R u113 Z2506 113)⟩,(R Z3234 u64 64)⟩,⟨⟨(R Z931 u90 90),(R Z4895 u72 72),(R Z931 u90 90),(R Z931 u90 90)⟩,⟨(R u43 Z1789 43),Z6336,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨Z2663,(R Z7322 u16 16),Z2663,Z2663⟩,Z3639⟩,⟨⟨Z1096,Z5312,Z1096,Z1096⟩,⟨(R u104 Z2076 104),(R (R Z6805 u64 64) u128 128),(R u104 Z2076 104),(R u104 Z2076 104)⟩,⟨(R u23 Z2807 23),Z7448,(R u23 Z2807 23),(R u23 Z2807 23)⟩,Z3876⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4032 u72 72),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1122,Z5387,Z1122,Z1122⟩,⟨Z2155,(R (R Z6880 u64 64) u128 128),Z2155,Z2155⟩,⟨Z2867,Z7523,Z2867,Z2867⟩⟩,⟨⟨(R u65 Z239 65),Z4596,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u26 Z1308 26),(R Z5676 u27 27),(R u26 Z1308 26),(R u26 Z1308 26)⟩,⟨(R u109 Z2316 109),(R (R Z7021 u64 64) u128 128),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3094,Z7764,Z3094,Z3094⟩⟩,⟨⟨Z618,(R Z4791 u72 72),Z618,Z618⟩,⟨(R u96 (R u93 Z1601 93) 96),Z5856,(R u96 (R u93 Z1601 93) 96),(R u96 (R u93 Z1601 93) 96)⟩,⟨(R u49 Z2527 49),(R Z7246 u10 10),(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3373⟩,⟨⟨Z996,Z5214,Z996,Z996⟩,⟨Z1887,(R (R Z6598 u64 64) u128 128),Z1887,Z1887⟩,⟨(R u113 Z2719 113),(R Z7353 u16 16),(R u113 Z2719 113),(R u113 Z2719 113)⟩,Z3715⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4228,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1143,Z5411,Z1143,Z1143⟩,⟨(R u43 Z2221 43),(R Z6914 u10 10),(R u43 Z2221 43),(R u43 Z2221 43)⟩,⟨(R u113 Z2937 113),(R (R Z7604 u64 64) u128 128),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨Z300,Z4648,Z300,Z300⟩,⟨Z1394,(R Z5695 u27 27),Z1394,Z1394⟩,⟨(R u45 Z2335 45),(R (R Z7106 u64 64) u128 128),(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨(R u109 Z3143 109),(R (R Z7852 u64 64) u128 128),(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩,⟨⟨Z736,(R (R Z4840 u27 27) u72 72),Z736,Z736⟩,⟨(R u96 Z1663 96),(R Z5964 u10 10),(R u96 Z1663 96),(R u96 Z1663 96)⟩,⟨(R u49 Z2576 49),(R (R (R Z7277 u10 10) u64 64) u128 128),(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3455⟩,⟨⟨Z1018,(R Z5257 u27 27),Z1018,Z1018⟩,⟨(R u104 Z1970 104),Z6739,(R u104 Z1970 104),(R u104 Z1970 104)⟩,⟨Z2763,(R (R (R Z7394 u16 16) u64 64) u128 128),Z2763,Z2763⟩,Z3774⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4298,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u23 Z1160 23),Z5475,(R u23 Z1160 23),(R u23 Z1160 23)⟩,⟨(R u107 Z2239 107),Z6936,(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨Z2986,Z7650,Z2986,Z2986⟩⟩,⟨⟨Z365,Z4697,Z365,Z365⟩,⟨(R u96 Z1457 96),Z5803,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R u109 (R u107 Z2419 107) 109),(R (R Z7184 u10 10) u16 16),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,Z3201⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z4880 u72 72),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1754,(R Z6220 u10 10),Z1754,Z1754⟩,⟨Z2639,(R Z7303 u16 16),Z2639,Z2639⟩,Z3517⟩,⟨⟨Z1037,Z5300,Z1037,Z1037⟩,⟨(R Z2020 u40 40),(R Z6770 u16 16),(R Z2020 u40 40),(R Z2020 u40 40)⟩,⟨Z2782,Z7425,Z2782,Z2782⟩,Z3858⟩⟩,⟨⟨⟨Z164,(R Z4489 u27 27),Z164,Z164⟩,⟨(R u23 Z1211 23),Z5495,(R u23 Z1211 23),(R u23 Z1211 23)⟩,⟨(R u107 Z2271 107),Z6980,(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨(R u107 Z3037 107),(R (R Z7696 u64 64) u128 128),(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨Z512,Z4732,Z512,Z512⟩,⟨(R u93 Z1515 93),Z5829,(R u93 Z1515 93),(R u93 Z1515 93)⟩,⟨(R u113 Z2510 113),(R Z7218 u10 10),(R u113 Z2510 113),(R u113 Z2510 113)⟩,(R Z3258 u128 128)⟩,⟨⟨Z936,(R Z4899 u72 72),Z936,Z936⟩,⟨(R u107 Z1827 107),Z6416,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨Z2671,(R Z7328 u16 16),Z2671,Z2671⟩,Z3656⟩,⟨⟨Z1100,Z5321,Z1100,Z1100⟩,⟨(R u104 Z2081 104),Z6810,(R u104 Z2081 104),(R u104 Z2081 104)⟩,⟨Z2834,Z7456,Z2834,Z2834⟩,Z3880⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4040 u72 72),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1128,Z5394,Z1128,Z1128⟩,⟨Z2197,Z6898,Z2197,Z2197⟩,⟨Z2873,(R (R Z7538 u64 64) u128 128),Z2873,Z2873⟩⟩,⟨⟨(R u14 Z261 14),Z4612,(R u14 Z261 14),(R u14 Z261 14)⟩,⟨(R u26 Z1314 26),(R Z5682 u27 27),(R u26 Z1314 26),(R u26 Z1314 26)⟩,⟨(R u109 Z2323 109),(R (R Z7035 u64 64) u128 128),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R Z3101 u128 128),(R (R Z7775 u64 64) u128 128),(R Z3101 u128 128),(R Z3101 u128 128)⟩⟩,⟨⟨(R u109 Z657 109),(R Z4796 u72 72),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨(R u96 Z1608 96),Z5860,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u49 Z2532 49),(R Z7253 u10 10),(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3395⟩,⟨⟨Z1000,Z5218,Z1000,Z1000⟩,⟨(R u109 Z1918 109),(R (R Z6700 u64 64) u128 128),(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨Z2731,(R (R (R Z7361 u16 16) u64 64) u128 128),Z2731,Z2731⟩,Z3735⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4240,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1147,Z5416,Z1147,Z1147⟩,⟨(R u43 Z2225 43),(R Z6918 u16 16),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨(R u26 Z2953 26),Z7628,(R u26 Z2953 26),(R u26 Z2953 26)⟩⟩,⟨⟨(R u23 Z310 23),Z4668,(R u23 Z310 23),(R u23 Z310 23)⟩,⟨Z1408,(R Z5699 u27 27),Z1408,Z1408⟩,⟨(R u45 (R u14 Z2339 14) 45),(R (R Z7144 u64 64) u128 128),(R u45 (R u14 Z2339 14) 45),(R u45 (R u14 Z2339 14) 45)⟩,(R u109 (R u93 Z3151 93) 109)⟩,⟨⟨(R Z749 u16 16),(R (R Z4845 u27 27) u72 72),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨(R (R u96 Z1673 96) u128 128),Z6052,(R (R u96 Z1673 96) u128 128),(R (R u96 Z1673 96) u128 128)⟩,⟨(R u113 Z2603 113),(R (R (R Z7286 u10 10) u64 64) u128 128),(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3462⟩,⟨⟨Z1023,Z5282,Z1023,Z1023⟩,⟨Z1979,(R Z6751 u10 10),Z1979,Z1979⟩,⟨Z2770,Z7401,Z2770,Z2770⟩,Z3800⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4340,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u23 Z1164 23),Z5479,(R u23 Z1164 23),(R u23 Z1164 23)⟩,⟨(R u43 Z2243 43),(R (R Z6945 u64 64) u128 128),(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨(R Z2995 u90 90),Z7656,(R Z2995 u90 90),(R Z2995 u90 90)⟩⟩,⟨⟨(R (R Z379 u16 16) u40 40),Z4701,(R (R Z379 u16 16) u40 40),(R (R Z379 u16 16) u40 40)⟩,⟨(R u93 Z1498 93),Z5808,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R (R Z2456 u40 40) u64 64),(R Z7189 u10 10),(R (R Z2456 u40 40) u64 64),(R (R Z2456 u40 40) u64 64)⟩,(R Z3205 u128 128)⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z4886 u72 72),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1771,(R Z6256 u16 16),Z1771,Z1771⟩,⟨Z2648,(R Z7308 u16 16),Z2648,Z2648⟩,Z3547⟩,⟨⟨Z1041,Z5304,Z1041,Z1041⟩,⟨(R u104 Z2026 104),Z6781,(R u104 Z2026 104),(R u104 Z2026 104)⟩,⟨Z2786,Z7432,Z2786,Z2786⟩,Z3862⟩⟩,⟨⟨⟨(R (R Z192 u72 72) u76 76),(R Z4497 u27 27),(R (R Z192 u72 72) u76 76),(R (R Z192 u72 72) u76 76)⟩,⟨Z1220,Z5499,Z1220,Z1220⟩,⟨(R u45 Z2298 45),Z6988,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨(R u107 Z3045 107),(R (R Z7729 u64 64) u128 128),(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩,⟨⟨(R u107 Z551 107),(R Z4775 u72 72),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1519,Z5839,Z1519,Z1519⟩,⟨(R u113 Z2514 113),(R (R (R Z7226 u10 10) u64 64) u128 128),(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3263⟩,⟨⟨(R Z983 u87 87),(R Z4903 u72 72),(R Z983 u87 87),(R Z983 u87 87)⟩,⟨(R Z1859 u40 40),Z6452,(R Z1859 u40 40),(R Z1859 u40 40)⟩,⟨Z2676,(R Z7333 u16 16),Z2676,Z2676⟩,Z3677⟩,⟨⟨Z1104,Z5325,Z1104,Z1104⟩,⟨(R u104 Z2089 104),Z6821,(R u104 Z2089 104),(R u104 Z2089 104)⟩,⟨(R Z2838 u87 87),(R (R Z7467 u64 64) u128 128),(R Z2838 u87 87),(R Z2838 u87 87)⟩,Z3884⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4044 u72 72),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1132,Z5401,Z1132,Z1132⟩,⟨Z2203,(R Z6904 u10 10),Z2203,Z2203⟩,⟨(R u104 Z2882 104),Z7569,(R u104 Z2882 104),(R u104 Z2882 104)⟩⟩,⟨⟨(R u14 Z267 14),Z4628,(R u14 Z267 14),(R u14 Z267 14)⟩,⟨(R u26 Z1322 26),(R Z5686 u27 27),(R u26 Z1322 26),(R u26 Z1322 26)⟩,⟨(R u109 Z2327 109),(R (R (R Z7052 u10 10) u64 64) u128 128),(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨Z3105,(R (R Z7795 u64 64) u128 128),Z3105,Z3105⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R Z4804 u72 72),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨Z1617,Z5864,Z1617,Z1617⟩,⟨(R u113 Z2552 113),(R Z7257 u10 10),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3433⟩,⟨⟨Z1004,(R Z5249 u27 27),Z1004,Z1004⟩,⟨Z1939,(R Z6715 u16 16),Z1939,Z1939⟩,⟨Z2742,(R (R (R Z7376 u16 16) u64 64) u128 128),Z2742,Z2742⟩,Z3760⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4252,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u23 Z1152 23),(R Z5447 u27 27),(R u23 Z1152 23),(R u23 Z1152 23)⟩,⟨(R u107 Z2229 107),(R Z6924 u16 16),(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨(R u26 Z2962 26),Z7633,(R u26 Z2962 26),(R u26 Z2962 26)⟩⟩,⟨⟨(R (R Z347 u72 72) u87 87),Z4679,(R (R Z347 u72 72) u87 87),(R (R Z347 u72 72) u87 87)⟩,⟨Z1413,(R Z5703 u27 27),Z1413,Z1413⟩,⟨(R u109 Z2360 109),(R (R Z7173 u10 10) u16 16),(R u109 Z2360 109),(R u109 Z2360 109)⟩,(R Z3179 u64 64)⟩,⟨⟨Z773,(R Z4868 u72 72),Z773,Z773⟩,⟨(R (R u96 Z1677 96) u128 128),(R (R Z6098 u64 64) u128 128),(R (R u96 Z1677 96) u128 128),(R (R u96 Z1677 96) u128 128)⟩,⟨(R u113 Z2613 113),(R (R (R Z7291 u10 10) u64 64) u128 128),(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3467⟩,⟨⟨Z1027,Z5289,Z1027,Z1027⟩,⟨(R u104 Z1984 104),(R Z6760 u10 10),(R u104 Z1984 104),(R u104 Z1984 104)⟩,⟨Z2774,Z7411,Z2774,Z2774⟩,Z3817⟩⟩,⟨⟨⟨Z141,Z4352,Z141,Z141⟩,⟨(R u23 Z1168 23),Z5484,(R u23 Z1168 23),(R u23 Z1168 23)⟩,⟨(R u43 Z2247 43),Z6962,(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨Z2999,(R (R Z7666 u64 64) u128 128),Z2999,Z2999⟩⟩,⟨⟨(R u65 Z440 65),Z4706,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u93 Z1503 93),Z5815,(R u93 Z1503 93),(R u93 Z1503 93)⟩,⟨(R u104 Z2476 104),(R Z7193 u10 10),(R u104 Z2476 104),(R u104 Z2476 104)⟩,Z3209⟩,⟨⟨Z906,(R Z4891 u72 72),Z906,Z906⟩,⟨Z1779,Z6302,Z1779,Z1779⟩,⟨Z2653,(R Z7317 u16 16),Z2653,Z2653⟩,Z3620⟩,⟨⟨(R u93 Z1076 93),Z5308,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z2035,Z6793,Z2035,Z2035⟩,⟨(R u23 Z2797 23),Z7440,(R u23 Z2797 23),(R u23 Z2797 23)⟩,Z3868⟩⟩,⟨⟨⟨(R u65 Z221 65),(R Z4502 u27 27),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u96 Z1242 96),Z5503,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R u45 Z2306 45),Z6997,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R Z3073 u64 64),Z7737,(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R u107 Z558 107),(R Z4779 u72 72),(R u107 Z558 107),(R u107 Z558 107)⟩,⟨(R u14 Z1539 14),Z5844,(R u14 Z1539 14),(R u14 Z1539 14)⟩,⟨(R u113 Z2518 113),(R Z7231 u10 10),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3327⟩,⟨⟨(R Z988 u87 87),Z5202,(R Z988 u87 87),(R Z988 u87 87)⟩,⟨Z1866,(R (R Z6490 u64 64) u128 128),Z1866,Z1866⟩,⟨Z2680,(R Z7340 u16 16),Z2680,Z2680⟩,Z3684⟩,⟨⟨Z1108,(R Z5358 u27 27),Z1108,Z1108⟩,⟨(R u104 (R Z2099 u72 72) 104),Z6843,(R u104 (R Z2099 u72 72) 104),(R u104 (R Z2099 u72 72) 104)⟩,⟨Z2844,(R (R Z7488 u64 64) u128 128),Z2844,Z2844⟩,(R Z3988 u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),(R Z4020 u72 72),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1113,Z5384,Z1113,Z1113⟩,⟨(R u109 (R u107 Z2139 107) 109),(R (R Z6862 u64 64) u128 128),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨(R (R Z2864 u40 40) u64 64),(R (R Z7511 u64 64) u128 128),(R (R Z2864 u40 40) u64 64),(R (R Z2864 u40 40) u64 64)⟩⟩,⟨⟨(R u65 Z232 65),(R Z4508 u27 27),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u93 Z1293 93),Z5508,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u109 Z2313 109),(R (R Z7008 u64 64) u128 128),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3082,Z7750,Z3082,Z3082⟩⟩,⟨⟨(R (R u12 (R Z588 u10 10) 12) u16 16),(R Z4784 u72 72),(R (R u12 (R Z588 u10 10) 12) u16 16),(R (R u12 (R Z588 u10 10) 12) u16 16)⟩,⟨Z1572,Z5853,Z1572,Z1572⟩,⟨(R u49 Z2524 49),(R (R (R Z7237 u10 10) u64 64) u128 128),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3353⟩,⟨⟨Z993,Z5207,Z993,Z993⟩,⟨Z1877,Z6556,Z1877,Z1877⟩,⟨(R u113 Z2713 113),(R Z7348 u16 16),(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z3710⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4208 u27 27),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1139,Z5408,Z1139,Z1139⟩,⟨(R u43 Z2213 43),(R Z6910 u10 10),(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨(R u113 Z2924 113),Z7593,(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨(R (R Z297 u72 72) u78 78),Z4640,(R (R Z297 u72 72) u78 78),(R (R Z297 u72 72) u78 78)⟩,⟨Z1389,(R Z5691 u27 27),Z1389,Z1389⟩,⟨(R u45 Z2332 45),(R Z7058 u16 16),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R u109 Z3137 109),(R (R Z7848 u64 64) u128 128),(R u109 Z3137 109),(R u109 Z3137 109)⟩⟩,⟨⟨(R u14 (R Z696 u10 10) 14),(R Z4810 u72 72),(R u14 (R Z696 u10 10) 14),(R u14 (R Z696 u10 10) 14)⟩,⟨(R u96 Z1657 96),Z5869,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u113 Z2557 113),(R (R (R Z7271 u10 10) u64 64) u128 128),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3451⟩,⟨⟨Z1009,(R Z5254 u27 27),Z1009,Z1009⟩,⟨(R Z1967 u40 40),Z6722,(R Z1967 u40 40),(R Z1967 u40 40)⟩,⟨Z2757,(R (R (R Z7391 u16 16) u64 64) u128 128),Z2757,Z2757⟩,Z3765⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4279,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u23 Z1157 23),(R Z5452 u27 27),(R u23 Z1157 23),(R u23 Z1157 23)⟩,⟨(R u107 Z2235 107),Z6933,(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨Z2978,Z7645,Z2978,Z2978⟩⟩,⟨⟨Z354,Z4688,Z354,Z354⟩,⟨(R u96 Z1444 96),Z5790,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R u45 (R u43 Z2394 43) 45),(R (R Z7178 u10 10) u16 16),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,(R Z3184 u64 64)⟩,⟨⟨(R (R (R Z825 u72 72) u76 76) u78 78),(R Z4876 u72 72),(R (R (R Z825 u72 72) u76 76) u78 78),(R (R (R Z825 u72 72) u76 76) u78 78)⟩,⟨Z1731,(R Z6208 u10 10),Z1731,Z1731⟩,⟨Z2628,(R Z7296 u16 16),Z2628,Z2628⟩,Z3496⟩,⟨⟨Z1033,Z5296,Z1033,Z1033⟩,⟨Z1994,(R Z6766 u16 16),Z1994,Z1994⟩,⟨Z2779,(R (R Z7422 u64 64) u128 128),Z2779,Z2779⟩,Z3831⟩⟩,⟨⟨⟨(R u12 Z159 12),(R Z4480 u27 27),(R u12 Z159 12),(R u12 Z159 12)⟩,⟨(R u23 Z1205 23),Z5492,(R u23 Z1205 23),(R u23 Z1205 23)⟩,⟨(R u43 (R u12 Z2252 12) 43),Z6974,(R u43 (R u12 Z2252 12) 43),(R u43 (R u12 Z2252 12) 43)⟩,⟨(R u107 Z3031 107),Z7688,(R u107 Z3031 107),(R u107 Z3031 107)⟩⟩,⟨⟨(R (R Z509 u76 76) u90 90),Z4716,(R (R Z509 u76 76) u90 90),(R (R Z509 u76 76) u90 90)⟩,⟨(R u93 Z1510 93),Z5826,(R u93 Z1510 93),(R u93 Z1510 93)⟩,⟨(R u113 Z2507 113),(R Z7210 u10 10),(R u113 Z2507 113),(R u113 Z2507 113)⟩,(R Z3235 u64 64)⟩,⟨⟨Z932,(R Z4896 u72 72),Z932,Z932⟩,⟨(R u107 Z1815 107),(R (R Z6346 u64 64) u128 128),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨Z2665,(R Z7323 u16 16),Z2665,Z2665⟩,Z3641⟩,⟨⟨Z1097,(R Z5315 u27 27),Z1097,Z1097⟩,⟨(R u104 Z2077 104),Z6806,(R u104 Z2077 104),(R u104 Z2077 104)⟩,⟨Z2815,Z7449,Z2815,Z2815⟩,Z3877⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4036 u72 72),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1124,Z5388,Z1124,Z1124⟩,⟨(R Z2177 u10 10),(R (R Z6882 u64 64) u128 128),(R Z2177 u10 10),(R Z2177 u10 10)⟩,⟨(R u104 Z2869 104),Z7526,(R u104 Z2869 104),(R u104 Z2869 104)⟩⟩,⟨⟨Z247,Z4600,Z247,Z247⟩,⟨(R u26 Z1309 26),(R Z5677 u27 27),(R u26 Z1309 26),(R u26 Z1309 26)⟩,⟨(R u109 Z2317 109),(R (R Z7030 u64 64) u128 128),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3098,(R (R Z7765 u64 64) u128 128),Z3098,Z3098⟩⟩,⟨⟨(R u45 (R u14 Z622 14) 45),(R Z4792 u72 72),(R u45 (R u14 Z622 14) 45),(R u45 (R u14 Z622 14) 45)⟩,⟨(R u96 (R u93 Z1602 93) 96),Z5857,(R u96 (R u93 Z1602 93) 96),(R u96 (R u93 Z1602 93) 96)⟩,⟨(R u49 Z2528 49),(R (R (R Z7247 u10 10) u64 64) u128 128),(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3378⟩,⟨⟨Z997,Z5215,Z997,Z997⟩,⟨Z1890,(R (R Z6600 u64 64) u128 128),Z1890,Z1890⟩,⟨(R u113 Z2720 113),(R Z7357 u16 16),(R u113 Z2720 113),(R u113 Z2720 113)⟩,Z3716⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4232,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1144,Z5412,Z1144,Z1144⟩,⟨(R u43 Z2222 43),(R Z6915 u10 10),(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨Z2942,(R (R Z7611 u64 64) u128 128),Z2942,Z2942⟩⟩,⟨⟨(R u23 Z306 23),Z4652,(R u23 Z306 23),(R u23 Z306 23)⟩,⟨Z1395,(R Z5696 u27 27),Z1395,Z1395⟩,⟨(R u45 (R u14 Z2336 14) 45),Z7109,(R u45 (R u14 Z2336 14) 45),(R u45 (R u14 Z2336 14) 45)⟩,(R u109 Z3145 109)⟩,⟨⟨(R Z746 u16 16),(R (R Z4841 u27 27) u72 72),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u96 Z1665 96),(R (R Z6026 u64 64) u128 128),(R u96 Z1665 96),(R u96 Z1665 96)⟩,⟨(R u49 Z2579 49),(R Z7283 u10 10),(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3456⟩,⟨⟨Z1019,Z5277,Z1019,Z1019⟩,⟨(R u104 Z1972 104),Z6745,(R u104 Z1972 104),(R u104 Z1972 104)⟩,⟨Z2764,(R (R (R Z7396 u16 16) u64 64) u128 128),Z2764,Z2764⟩,Z3793⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4300,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u23 Z1161 23),Z5476,(R u23 Z1161 23),(R u23 Z1161 23)⟩,⟨(R u107 Z2240 107),Z6937,(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨Z2989,(R (R Z7651 u64 64) u128 128),Z2989,Z2989⟩⟩,⟨⟨(R (R Z375 u16 16) u40 40),Z4698,(R (R Z375 u16 16) u40 40),(R (R Z375 u16 16) u40 40)⟩,⟨(R (R Z1463 u76 76) u90 90),Z5804,(R (R Z1463 u76 76) u90 90),(R (R Z1463 u76 76) u90 90)⟩,⟨(R u109 (R u107 Z2420 107) 109),(R (R Z7185 u10 10) u16 16),(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,Z3202⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z4881 u72 72),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1755,(R Z6236 u16 16),Z1755,Z1755⟩,⟨Z2645,(R Z7305 u16 16),Z2645,Z2645⟩,Z3525⟩,⟨⟨Z1038,Z5301,Z1038,Z1038⟩,⟨(R Z2021 u40 40),(R Z6776 u16 16),(R Z2021 u40 40),(R Z2021 u40 40)⟩,⟨Z2783,Z7426,Z2783,Z2783⟩,Z3859⟩⟩,⟨⟨⟨(R (R Z188 u72 72) u76 76),(R Z4491 u27 27),(R (R Z188 u72 72) u76 76),(R (R Z188 u72 72) u76 76)⟩,⟨Z1213,Z5496,Z1213,Z1213⟩,⟨(R u107 Z2273 107),(R (R Z6981 u64 64) u128 128),(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨(R u107 Z3041 107),Z7703,(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨(R u43 (R u12 Z516 12) 43),(R Z4768 u72 72),(R u43 (R u12 Z516 12) 43),(R u43 (R u12 Z516 12) 43)⟩,⟨(R u93 Z1516 93),Z5830,(R u93 Z1516 93),(R u93 Z1516 93)⟩,⟨(R u113 Z2511 113),(R Z7220 u10 10),(R u113 Z2511 113),(R u113 Z2511 113)⟩,(R Z3260 u128 128)⟩,⟨⟨(R Z960 u27 27),(R Z4900 u72 72),(R Z960 u27 27),(R Z960 u27 27)⟩,⟨Z1833,Z6436,Z1833,Z1833⟩,⟨Z2672,(R Z7330 u16 16),Z2672,Z2672⟩,Z3671⟩,⟨⟨Z1101,Z5322,Z1101,Z1101⟩,⟨(R u104 Z2083 104),Z6814,(R u104 Z2083 104),(R u104 Z2083 104)⟩,⟨(R Z2835 u87 87),Z7457,(R Z2835 u87 87),(R Z2835 u87 87)⟩,Z3881⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4041 u72 72),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1129,Z5395,Z1129,Z1129⟩,⟨Z2200,(R (R Z6900 u64 64) u128 128),Z2200,Z2200⟩,⟨(R u104 Z2876 104),(R (R Z7563 u64 64) u128 128),(R u104 Z2876 104),(R u104 Z2876 104)⟩⟩,⟨⟨(R u14 Z262 14),Z4616,(R u14 Z262 14),(R u14 Z262 14)⟩,⟨(R u26 Z1316 26),(R Z5683 u27 27),(R u26 Z1316 26),(R u26 Z1316 26)⟩,⟨(R u109 Z2324 109),(R (R Z7036 u64 64) u128 128),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3102,(R (R Z7781 u64 64) u128 128),Z3102,Z3102⟩⟩,⟨⟨(R u109 Z659 109),(R Z4797 u72 72),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨(R u93 Z1610 93),Z5861,(R u93 Z1610 93),(R u93 Z1610 93)⟩,⟨(R u113 Z2549 113),(R Z7254 u10 10),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3397⟩,⟨⟨Z1001,Z5219,Z1001,Z1001⟩,⟨(R u109 Z1924 109),(R (R Z6710 u64 64) u128 128),(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨Z2734,(R Z7366 u16 16),Z2734,Z2734⟩,Z3756⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4244,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u23 Z1149 23),Z5417,(R u23 Z1149 23),(R u23 Z1149 23)⟩,⟨(R u107 Z2226 107),(R Z6919 u16 16),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z2958,(R (R Z7629 u64 64) u128 128),Z2958,Z2958⟩⟩,⟨⟨(R u23 Z320 23),Z4672,(R u23 Z320 23),(R u23 Z320 23)⟩,⟨Z1409,(R Z5700 u27 27),Z1409,Z1409⟩,⟨(R u109 Z2356 109),(R (R Z7151 u64 64) u128 128),(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3158⟩,⟨⟨Z752,(R (R Z4846 u27 27) u72 72),Z752,Z752⟩,⟨(R (R u96 Z1674 96) u128 128),Z6056,(R (R u96 Z1674 96) u128 128),(R (R u96 Z1674 96) u128 128)⟩,⟨(R u113 Z2604 113),(R Z7287 u10 10),(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3463⟩,⟨⟨Z1024,Z5283,Z1024,Z1024⟩,⟨(R u104 Z1981 104),(R Z6752 u10 10),(R u104 Z1981 104),(R u104 Z1981 104)⟩,⟨Z2771,Z7403,Z2771,Z2771⟩,Z3810⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4345,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u23 Z1165 23),Z5480,(R u23 Z1165 23),(R u23 Z1165 23)⟩,⟨(R u43 Z2244 43),Z6947,(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨(R Z2996 u90 90),Z7657,(R Z2996 u90 90),(R Z2996 u90 90)⟩⟩,⟨⟨Z406,Z4702,Z406,Z406⟩,⟨(R u93 Z1499 93),Z5809,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R (R Z2457 u16 16) u40 40),(R Z7190 u10 10),(R (R Z2457 u16 16) u40 40),(R (R Z2457 u16 16) u40 40)⟩,(R Z3206 u128 128)⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z4887 u72 72),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1774,(R (R (R Z6290 u16 16) u64 64) u128 128),Z1774,Z1774⟩,⟨Z2650,(R Z7309 u16 16),Z2650,Z2650⟩,Z3564⟩,⟨⟨Z1042,Z5305,Z1042,Z1042⟩,⟨(R u104 Z2028 104),Z6784,(R u104 Z2028 104),(R u104 Z2028 104)⟩,⟨Z2787,(R (R Z7433 u64 64) u128 128),Z2787,Z2787⟩,Z3863⟩⟩,⟨⟨⟨(R (R Z193 u72 72) u76 76),(R Z4498 u27 27),(R (R Z193 u72 72) u76 76),(R (R Z193 u72 72) u76 76)⟩,⟨(R Z1227 u32 32),Z5500,(R Z1227 u32 32),(R Z1227 u32 32)⟩,⟨(R u45 Z2299 45),Z6990,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3047,(R (R Z7732 u64 64) u128 128),Z3047,Z3047⟩⟩,⟨⟨(R u107 Z554 107),(R Z4776 u72 72),(R u107 Z554 107),(R u107 Z554 107)⟩,⟨(R u26 (R u14 Z1536 14) 26),Z5840,(R u26 (R u14 Z1536 14) 26),(R u26 (R u14 Z1536 14) 26)⟩,⟨(R u113 Z2515 113),(R Z7227 u10 10),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3317⟩,⟨⟨(R Z984 u87 87),Z5193,(R Z984 u87 87),(R Z984 u87 87)⟩,⟨Z1861,Z6456,Z1861,Z1861⟩,⟨Z2677,(R Z7334 u16 16),Z2677,Z2677⟩,Z3680⟩,⟨⟨Z1105,Z5326,Z1105,Z1105⟩,⟨(R u104 Z2092 104),Z6824,(R u104 Z2092 104),(R u104 Z2092 104)⟩,⟨(R Z2839 u87 87),(R (R Z7482 u64 64) u128 128),(R Z2839 u87 87),(R Z2839 u87 87)⟩,Z3885⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z4048 u72 72),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1133,Z5403,Z1133,Z1133⟩,⟨Z2204,(R Z6905 u10 10),Z2204,Z2204⟩,⟨(R u104 Z2885 104),Z7574,(R u104 Z2885 104),(R u104 Z2885 104)⟩⟩,⟨⟨Z270,Z4632,Z270,Z270⟩,⟨(R u26 Z1325 26),(R Z5687 u27 27),(R u26 Z1325 26),(R u26 Z1325 26)⟩,⟨(R u109 Z2328 109),(R Z7053 u16 16),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R u45 Z3108 45),(R (R Z7796 u64 64) u128 128),(R u45 Z3108 45),(R u45 Z3108 45)⟩⟩,⟨⟨(R (R u14 (R Z692 u10 10) 14) u16 16),(R Z4805 u72 72),(R (R u14 (R Z692 u10 10) 14) u16 16),(R (R u14 (R Z692 u10 10) 14) u16 16)⟩,⟨(R u96 Z1652 96),Z5865,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u113 Z2553 113),(R Z7261 u10 10),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3434⟩,⟨⟨Z1005,(R Z5250 u27 27),Z1005,Z1005⟩,⟨Z1943,Z6716,Z1943,Z1943⟩,⟨Z2748,(R Z7379 u16 16),Z2748,Z2748⟩,Z3761⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4254,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u23 Z1153 23),(R Z5448 u27 27),(R u23 Z1153 23),(R u23 Z1153 23)⟩,⟨(R u107 Z2230 107),(R Z6927 u16 16),(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R u26 Z2964 26),Z7639,(R u26 Z2964 26),(R u26 Z2964 26)⟩⟩,⟨⟨(R Z348 u72 72),Z4680,(R Z348 u72 72),(R Z348 u72 72)⟩,⟨(R u26 (R u12 Z1427 12) 26),(R Z5704 u27 27),(R u26 (R u12 Z1427 12) 26),(R u26 (R u12 Z1427 12) 26)⟩,⟨(R u109 Z2361 109),(R (R Z7174 u10 10) u16 16),(R u109 Z2361 109),(R u109 Z2361 109)⟩,(R Z3180 u64 64)⟩,⟨⟨Z774,(R Z4870 u72 72),Z774,Z774⟩,⟨(R u49 (R u1 Z1688 1) 49),(R (R Z6100 u64 64) u128 128),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u113 Z2614 113),(R (R (R Z7292 u10 10) u64 64) u128 128),(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3488⟩,⟨⟨Z1028,Z5290,Z1028,Z1028⟩,⟨(R u104 Z1985 104),(R Z6761 u10 10),(R u104 Z1985 104),(R u104 Z1985 104)⟩,⟨Z2775,Z7412,Z2775,Z2775⟩,Z3826⟩⟩,⟨⟨⟨(R u12 Z146 12),Z4356,(R u12 Z146 12),(R u12 Z146 12)⟩,⟨(R u23 Z1171 23),Z5485,(R u23 Z1171 23),(R u23 Z1171 23)⟩,⟨(R u43 Z2248 43),Z6967,(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨(R u43 Z3005 43),(R (R Z7681 u64 64) u128 128),(R u43 Z3005 43),(R u43 Z3005 43)⟩⟩,⟨⟨(R u65 Z446 65),Z4708,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u93 Z1504 93),Z5817,(R u93 Z1504 93),(R u93 Z1504 93)⟩,⟨(R Z2484 u128 128),(R Z7198 u10 10),(R Z2484 u128 128),(R Z2484 u128 128)⟩,(R Z3210 u128 128)⟩,⟨⟨Z921,(R Z4892 u72 72),Z921,Z921⟩,⟨Z1780,Z6304,Z1780,Z1780⟩,⟨Z2654,(R Z7318 u16 16),Z2654,Z2654⟩,Z3632⟩,⟨⟨(R u93 Z1077 93),Z5309,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z2038,Z6794,Z2038,Z2038⟩,⟨Z2801,Z7442,Z2801,Z2801⟩,Z3873⟩⟩,⟨⟨⟨(R u65 Z225 65),(R Z4504 u27 27),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u96 Z1245 96),Z5504,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R u45 Z2309 45),Z6999,(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨(R Z3075 u64 64),Z7738,(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨(R Z559 u76 76),(R Z4780 u72 72),(R Z559 u76 76),(R Z559 u76 76)⟩,⟨(R u96 (R u93 Z1547 93) 96),Z5845,(R u96 (R u93 Z1547 93) 96),(R u96 (R u93 Z1547 93) 96)⟩,⟨(R u113 Z2519 113),(R Z7233 u10 10),(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3328⟩,⟨⟨Z989,Z5203,Z989,Z989⟩,⟨(R u104 Z1869 104),(R (R Z6492 u64 64) u128 128),(R u104 Z1869 104),(R u104 Z1869 104)⟩,⟨(R u49 Z2682 49),(R Z7341 u16 16),(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z3686⟩,⟨⟨Z1109,(R Z5359 u27 27),Z1109,Z1109⟩,⟨(R u104 (R Z2100 u72 72) 104),Z6844,(R u104 (R Z2100 u72 72) 104),(R u104 (R Z2100 u72 72) 104)⟩,⟨Z2847,Z7497,Z2847,Z2847⟩,(R (R Z4002 u27 27) u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),(R Z4026 u72 72),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1114,Z5385,Z1114,Z1114⟩,⟨(R u109 (R u107 Z2140 107) 109),(R (R Z6868 u64 64) u128 128),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨(R (R Z2865 u40 40) u64 64),Z7517,(R (R Z2865 u40 40) u64 64),(R (R Z2865 u40 40) u64 64)⟩⟩,⟨⟨(R u65 Z233 65),(R Z4512 u27 27),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u93 Z1299 93),(R Z5674 u27 27),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u109 Z2314 109),(R (R Z7015 u64 64) u128 128),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3087,Z7760,Z3087,Z3087⟩⟩,⟨⟨(R (R u12 Z590 12) u16 16),(R (R Z4787 u27 27) u72 72),(R (R u12 Z590 12) u16 16),(R (R u12 Z590 12) u16 16)⟩,⟨(R u23 Z1592 23),Z5854,(R u23 Z1592 23),(R u23 Z1592 23)⟩,⟨(R u49 Z2525 49),(R Z7238 u10 10),(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3357⟩,⟨⟨Z994,(R Z5210 u27 27),Z994,Z994⟩,⟨(R u104 Z1880 104),(R (R Z6566 u64 64) u128 128),(R u104 Z1880 104),(R u104 Z1880 104)⟩,⟨(R u113 Z2714 113),(R Z7351 u16 16),(R u113 Z2714 113),(R u113 Z2714 113)⟩,Z3712⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4220,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1140,Z5409,Z1140,Z1140⟩,⟨(R u43 Z2214 43),(R Z6912 u10 10),(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨(R u113 Z2928 113),(R (R Z7596 u64 64) u128 128),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R Z298 u78 78),Z4644,(R Z298 u78 78),(R Z298 u78 78)⟩,⟨Z1390,(R Z5693 u27 27),Z1390,Z1390⟩,⟨(R u45 (R u14 Z2333 14) 45),(R Z7065 u16 16),(R u45 (R u14 Z2333 14) 45),(R u45 (R u14 Z2333 14) 45)⟩,⟨(R u109 Z3139 109),(R (R Z7850 u64 64) u128 128),(R u109 Z3139 109),(R u109 Z3139 109)⟩⟩,⟨⟨(R (R u14 (R Z697 u10 10) 14) u16 16),(R Z4811 u72 72),(R (R u14 (R Z697 u10 10) 14) u16 16),(R (R u14 (R Z697 u10 10) 14) u16 16)⟩,⟨(R u96 Z1659 96),Z5870,(R u96 Z1659 96),(R u96 Z1659 96)⟩,⟨(R u113 Z2558 113),(R Z7274 u10 10),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3452⟩,⟨⟨Z1016,(R Z5255 u27 27),Z1016,Z1016⟩,⟨Z1968,(R (R Z6730 u64 64) u128 128),Z1968,Z1968⟩,⟨Z2759,(R Z7392 u16 16),Z2759,Z2759⟩,Z3767⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4280,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u23 Z1158 23),(R Z5453 u27 27),(R u23 Z1158 23),(R u23 Z1158 23)⟩,⟨(R u107 Z2236 107),Z6934,(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨Z2983,Z7647,Z2983,Z2983⟩⟩,⟨⟨Z356,Z4692,Z356,Z356⟩,⟨(R u96 Z1446 96),Z5796,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R u45 (R u43 Z2395 43) 45),(R (R Z7179 u10 10) u16 16),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,Z3189⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z4877 u72 72),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1742,(R Z6216 u10 10),Z1742,Z1742⟩,⟨Z2633,(R Z7297 u16 16),Z2633,Z2633⟩,Z3498⟩,⟨⟨Z1034,Z5298,Z1034,Z1034⟩,⟨(R Z2017 u40 40),(R Z6767 u16 16),(R Z2017 u40 40),(R Z2017 u40 40)⟩,⟨Z2780,Z7423,Z2780,Z2780⟩,Z3832⟩⟩,⟨⟨⟨Z160,(R Z4484 u27 27),Z160,Z160⟩,⟨(R u23 Z1207 23),Z5493,(R u23 Z1207 23),(R u23 Z1207 23)⟩,⟨(R u107 Z2269 107),Z6978,(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨(R u107 Z3033 107),Z7693,(R u107 Z3033 107),(R u107 Z3033 107)⟩⟩,⟨⟨(R (R Z510 u78 78) u90 90),Z4724,(R (R Z510 u78 78) u90 90),(R (R Z510 u78 78) u90 90)⟩,⟨(R u93 Z1513 93),Z5827,(R u93 Z1513 93),(R u93 Z1513 93)⟩,⟨(R u113 Z2508 113),(R (R (R Z7214 u10 10) u64 64) u128 128),(R u113 Z2508 113),(R u113 Z2508 113)⟩,(R Z3236 u64 64)⟩,⟨⟨(R Z933 u90 90),(R Z4897 u72 72),(R Z933 u90 90),(R Z933 u90 90)⟩,⟨(R u107 Z1818 107),(R (R Z6348 u64 64) u128 128),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨Z2667,(R Z7325 u16 16),Z2667,Z2667⟩,Z3653⟩,⟨⟨Z1098,Z5318,Z1098,Z1098⟩,⟨(R u104 Z2078 104),Z6808,(R u104 Z2078 104),(R u104 Z2078 104)⟩,⟨Z2818,Z7451,Z2818,Z2818⟩,Z3878⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4037 u72 72),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1125,Z5389,Z1125,Z1125⟩,⟨(R Z2178 u10 10),(R Z6885 u16 16),(R Z2178 u10 10),(R Z2178 u10 10)⟩,⟨Z2870,Z7527,Z2870,Z2870⟩⟩,⟨⟨(R u14 Z249 14),Z4604,(R u14 Z249 14),(R u14 Z249 14)⟩,⟨(R u26 Z1311 26),(R Z5678 u27 27),(R u26 Z1311 26),(R u26 Z1311 26)⟩,⟨(R u109 Z2320 109),Z7032,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R Z3099 u128 128),(R (R Z7767 u64 64) u128 128),(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩,⟨⟨(R u45 (R u14 Z625 14) 45),(R Z4793 u72 72),(R u45 (R u14 Z625 14) 45),(R u45 (R u14 Z625 14) 45)⟩,⟨(R u96 Z1604 96),Z5858,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u49 Z2529 49),(R Z7248 u10 10),(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3392⟩,⟨⟨Z998,Z5216,Z998,Z998⟩,⟨(R u45 Z1892 45),(R (R Z6628 u64 64) u128 128),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R u113 Z2725 113),(R Z7358 u16 16),(R u113 Z2725 113),(R u113 Z2725 113)⟩,Z3719⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4234,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1145,Z5413,Z1145,Z1145⟩,⟨(R u43 Z2223 43),(R (R (R Z6916 u10 10) u64 64) u128 128),(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨Z2946,Z7614,Z2946,Z2946⟩⟩,⟨⟨(R u23 Z308 23),Z4656,(R u23 Z308 23),(R u23 Z308 23)⟩,⟨Z1400,(R Z5697 u27 27),Z1400,Z1400⟩,⟨(R u45 Z2337 45),(R (R Z7117 u64 64) u128 128),(R u45 Z2337 45),(R u45 Z2337 45)⟩,(R u109 (R u93 Z3147 93) 109)⟩,⟨⟨(R Z747 u16 16),(R (R Z4843 u27 27) u72 72),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u96 Z1668 96),(R Z6040 u16 16),(R u96 Z1668 96),(R u96 Z1668 96)⟩,⟨(R u49 Z2588 49),(R Z7284 u10 10),(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3458⟩,⟨⟨Z1021,Z5279,Z1021,Z1021⟩,⟨(R u104 Z1973 104),(R (R Z6747 u64 64) u128 128),(R u104 Z1973 104),(R u104 Z1973 104)⟩,⟨Z2768,(R (R (R Z7397 u16 16) u64 64) u128 128),Z2768,Z2768⟩,Z3794⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4305,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u23 Z1162 23),Z5477,(R u23 Z1162 23),(R u23 Z1162 23)⟩,⟨(R u107 Z2241 107),Z6942,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z2993,Z7653,Z2993,Z2993⟩⟩,⟨⟨(R (R Z377 u16 16) u40 40),Z4699,(R (R Z377 u16 16) u40 40),(R (R Z377 u16 16) u40 40)⟩,⟨(R u93 Z1494 93),Z5805,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 (R u107 Z2421 107) 109),(R (R Z7186 u10 10) u16 16),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,Z3203⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z4882 u72 72),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1756,(R Z6248 u16 16),Z1756,Z1756⟩,⟨Z2646,(R (R (R Z7306 u16 16) u64 64) u128 128),Z2646,Z2646⟩,Z3536⟩,⟨⟨Z1039,Z5302,Z1039,Z1039⟩,⟨Z2022,(R (R (R Z6778 u16 16) u64 64) u128 128),Z2022,Z2022⟩,⟨Z2784,Z7429,Z2784,Z2784⟩,Z3860⟩⟩,⟨⟨⟨(R (R Z189 u72 72) u76 76),(R Z4492 u27 27),(R (R Z189 u72 72) u76 76),(R (R Z189 u72 72) u76 76)⟩,⟨Z1214,Z5497,Z1214,Z1214⟩,⟨(R u107 Z2274 107),Z6982,(R u107 Z2274 107),(R u107 Z2274 107)⟩,⟨(R u107 Z3042 107),(R (R Z7704 u64 64) u128 128),(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨(R u43 (R u12 Z519 12) 43),(R Z4769 u72 72),(R u43 (R u12 Z519 12) 43),(R u43 (R u12 Z519 12) 43)⟩,⟨(R u93 Z1517 93),Z5831,(R u93 Z1517 93),(R u93 Z1517 93)⟩,⟨(R u113 Z2512 113),(R Z7222 u10 10),(R u113 Z2512 113),(R u113 Z2512 113)⟩,(R Z3261 u128 128)⟩,⟨⟨Z971,(R Z4901 u72 72),Z971,Z971⟩,⟨Z1837,(R (R Z6446 u64 64) u128 128),Z1837,Z1837⟩,⟨Z2674,(R (R (R Z7331 u16 16) u64 64) u128 128),Z2674,Z2674⟩,Z3672⟩,⟨⟨Z1102,Z5323,Z1102,Z1102⟩,⟨(R u104 Z2086 104),(R (R Z6817 u64 64) u128 128),(R u104 Z2086 104),(R u104 Z2086 104)⟩,⟨(R Z2836 u87 87),Z7459,(R Z2836 u87 87),(R Z2836 u87 87)⟩,Z3882⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4042 u72 72),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1130,Z5396,Z1130,Z1130⟩,⟨Z2201,(R (R Z6901 u10 10) u16 16),Z2201,Z2201⟩,⟨(R u104 Z2878 104),Z7567,(R u104 Z2878 104),(R u104 Z2878 104)⟩⟩,⟨⟨Z263,Z4620,Z263,Z263⟩,⟨(R u26 Z1318 26),(R Z5684 u27 27),(R u26 Z1318 26),(R u26 Z1318 26)⟩,⟨(R u109 Z2325 109),(R Z7049 u10 10),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R Z3103 u128 128),(R (R Z7790 u64 64) u128 128),(R Z3103 u128 128),(R Z3103 u128 128)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R Z4798 u72 72),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1611 93),Z5862,(R u93 Z1611 93),(R u93 Z1611 93)⟩,⟨(R u113 Z2550 113),(R Z7255 u10 10),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3399⟩,⟨⟨Z1002,Z5220,Z1002,Z1002⟩,⟨(R u109 Z1925 109),(R (R Z6712 u64 64) u128 128),(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨Z2736,(R Z7368 u16 16),Z2736,Z2736⟩,Z3758⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4246,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u23 Z1150 23),(R Z5445 u27 27),(R u23 Z1150 23),(R u23 Z1150 23)⟩,⟨(R u107 Z2227 107),(R Z6920 u16 16),(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨(R u26 Z2959 26),(R (R Z7631 u64 64) u128 128),(R u26 Z2959 26),(R u26 Z2959 26)⟩⟩,⟨⟨Z341,Z4676,Z341,Z341⟩,⟨Z1411,(R Z5701 u27 27),Z1411,Z1411⟩,⟨(R u109 Z2357 109),(R (R Z7171 u64 64) u128 128),(R u109 Z2357 109),(R u109 Z2357 109)⟩,Z3167⟩,⟨⟨Z755,(R (R Z4847 u27 27) u72 72),Z755,Z755⟩,⟨(R (R u96 Z1675 96) u128 128),Z6068,(R (R u96 Z1675 96) u128 128),(R (R u96 Z1675 96) u128 128)⟩,⟨(R u113 Z2605 113),(R Z7288 u10 10),(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3464⟩,⟨⟨Z1025,Z5284,Z1025,Z1025⟩,⟨(R u104 Z1982 104),(R Z6754 u10 10),(R u104 Z1982 104),(R u104 Z1982 104)⟩,⟨Z2772,Z7406,Z2772,Z2772⟩,Z3811⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4347,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u23 Z1166 23),Z5482,(R u23 Z1166 23),(R u23 Z1166 23)⟩,⟨(R u43 Z2245 43),Z6959,(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨(R Z2997 u90 90),Z7658,(R Z2997 u90 90),(R Z2997 u90 90)⟩⟩,⟨⟨(R u65 Z434 65),Z4703,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u93 Z1500 93),Z5811,(R u93 Z1500 93),(R u93 Z1500 93)⟩,⟨(R (R Z2458 u16 16) u64 64),(R Z7191 u10 10),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,(R Z3207 u128 128)⟩,⟨⟨Z883,(R Z4889 u72 72),Z883,Z883⟩,⟨Z1775,(R (R (R Z6292 u16 16) u64 64) u128 128),Z1775,Z1775⟩,⟨Z2651,(R Z7310 u16 16),Z2651,Z2651⟩,Z3570⟩,⟨⟨(R u23 Z1046 23),Z5306,(R u23 Z1046 23),(R u23 Z1046 23)⟩,⟨(R u104 Z2029 104),Z6788,(R u104 Z2029 104),(R u104 Z2029 104)⟩,⟨Z2795,Z7434,Z2795,Z2795⟩,Z3864⟩⟩,⟨⟨⟨(R u1 Z195 1),(R Z4499 u27 27),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u96 Z1238 96),Z5501,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R u45 Z2300 45),(R (R Z6991 u64 64) u128 128),(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z3052,Z7733,Z3052,Z3052⟩⟩,⟨⟨(R u107 Z556 107),(R Z4777 u72 72),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨(R u26 Z1537 26),Z5841,(R u26 Z1537 26),(R u26 Z1537 26)⟩,⟨(R u113 Z2516 113),(R Z7228 u10 10),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3322⟩,⟨⟨(R Z985 u87 87),(R Z5196 u27 27),(R Z985 u87 87),(R Z985 u87 87)⟩,⟨(R Z1862 u40 40),Z6458,(R Z1862 u40 40),(R Z1862 u40 40)⟩,⟨Z2678,(R Z7338 u16 16),Z2678,Z2678⟩,Z3682⟩,⟨⟨Z1106,(R Z5354 u27 27),Z1106,Z1106⟩,⟨(R u104 (R Z2097 u72 72) 104),(R (R Z6828 u64 64) u128 128),(R u104 (R Z2097 u72 72) 104),(R u104 (R Z2097 u72 72) 104)⟩,⟨Z2840,Z7484,Z2840,Z2840⟩,Z3886⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),Z4194,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1134,Z5405,Z1134,Z1134⟩,⟨Z2205,(R Z6906 u10 10),Z2205,Z2205⟩,⟨(R Z2888 u128 128),(R (R Z7577 u64 64) u128 128),(R Z2888 u128 128),(R Z2888 u128 128)⟩⟩,⟨⟨(R (R Z294 u72 72) u78 78),Z4636,(R (R Z294 u72 72) u78 78),(R (R Z294 u72 72) u78 78)⟩,⟨(R u26 (R Z1330 u10 10) 26),(R Z5688 u27 27),(R u26 (R Z1330 u10 10) 26),(R u26 (R Z1330 u10 10) 26)⟩,⟨Z2329,(R Z7054 u16 16),Z2329,Z2329⟩,⟨(R u45 Z3117 45),(R (R Z7814 u64 64) u128 128),(R u45 Z3117 45),(R u45 Z3117 45)⟩⟩,⟨⟨(R (R u14 (R Z693 u10 10) 14) u16 16),(R Z4807 u72 72),(R (R u14 (R Z693 u10 10) 14) u16 16),(R (R u14 (R Z693 u10 10) 14) u16 16)⟩,⟨(R u96 Z1653 96),Z5866,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u113 Z2554 113),(R Z7262 u10 10),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3436⟩,⟨⟨Z1006,(R Z5251 u27 27),Z1006,Z1006⟩,⟨Z1962,Z6717,Z1962,Z1962⟩,⟨Z2749,(R (R (R Z7382 u16 16) u64 64) u128 128),Z2749,Z2749⟩,Z3762⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4266 u27 27),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u23 Z1154 23),(R Z5449 u27 27),(R u23 Z1154 23),(R u23 Z1154 23)⟩,⟨(R u107 Z2232 107),(R Z6928 u16 16),(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R u26 Z2965 26),Z7641,(R u26 Z2965 26),(R u26 Z2965 26)⟩⟩,⟨⟨(R (R Z349 u72 72) u87 87),Z4684,(R (R Z349 u72 72) u87 87),(R (R Z349 u72 72) u87 87)⟩,⟨(R u26 Z1428 26),(R Z5705 u27 27),(R u26 Z1428 26),(R u26 Z1428 26)⟩,⟨(R u109 Z2363 109),(R (R Z7175 u10 10) u16 16),(R u109 Z2363 109),(R u109 Z2363 109)⟩,(R Z3181 u64 64)⟩,⟨⟨Z775,(R Z4872 u72 72),Z775,Z775⟩,⟨(R u113 (R u65 Z1714 65) 113),(R (R Z6172 u10 10) u16 16),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u113 Z2616 113),(R Z7293 u16 16),(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3489⟩,⟨⟨Z1029,Z5291,Z1029,Z1029⟩,⟨Z1987,(R (R (R Z6763 u10 10) u64 64) u128 128),Z1987,Z1987⟩,⟨Z2776,Z7413,Z2776,Z2776⟩,Z3827⟩⟩,⟨⟨⟨(R u12 Z150 12),Z4361,(R u12 Z150 12),(R u12 Z150 12)⟩,⟨Z1201,Z5486,Z1201,Z1201⟩,⟨(R u43 (R u12 Z2249 12) 43),(R (R Z6970 u64 64) u128 128),(R u43 (R u12 Z2249 12) 43),(R u43 (R u12 Z2249 12) 43)⟩,⟨(R u43 Z3011 43),(R (R Z7684 u64 64) u128 128),(R u43 Z3011 43),(R u43 Z3011 43)⟩⟩,⟨⟨(R (R (R Z506 u76 76) u78 78) u90 90),Z4709,(R (R (R Z506 u76 76) u78 78) u90 90),(R (R (R Z506 u76 76) u78 78) u90 90)⟩,⟨(R u93 Z1505 93),Z5823,(R u93 Z1505 93),(R u93 Z1505 93)⟩,⟨(R u49 Z2490 49),(R Z7200 u10 10),(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3211⟩,⟨⟨Z922,(R Z4893 u72 72),Z922,Z922⟩,⟨Z1781,Z6314,Z1781,Z1781⟩,⟨Z2659,(R (R (R Z7319 u16 16) u64 64) u128 128),Z2659,Z2659⟩,Z3633⟩,⟨⟨(R Z1091 u87 87),Z5310,(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨Z2041,Z6798,Z2041,Z2041⟩,⟨(R u23 Z2802 23),(R (R Z7443 u64 64) u128 128),(R u23 Z2802 23),(R u23 Z2802 23)⟩,Z3874⟩⟩,⟨⟨⟨(R u65 Z226 65),(R Z4505 u27 27),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R (R Z1250 u72 72) u87 87),Z5505,(R (R Z1250 u72 72) u87 87),(R (R Z1250 u72 72) u87 87)⟩,⟨(R u45 Z2310 45),(R (R Z7000 u64 64) u128 128),(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨Z3076,Z7739,Z3076,Z3076⟩⟩,⟨⟨(R u12 Z573 12),(R Z4781 u72 72),(R u12 Z573 12),(R u12 Z573 12)⟩,⟨(R u96 (R u93 Z1549 93) 96),Z5848,(R u96 (R u93 Z1549 93) 96),(R u96 (R u93 Z1549 93) 96)⟩,⟨(R u113 Z2521 113),(R Z7234 u10 10),(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3337⟩,⟨⟨Z990,Z5204,Z990,Z990⟩,⟨(R u104 Z1870 104),Z6520,(R u104 Z1870 104),(R u104 Z1870 104)⟩,⟨(R u49 Z2688 49),(R (R (R Z7342 u16 16) u64 64) u128 128),(R u49 Z2688 49),(R u49 Z2688 49)⟩,Z3688⟩,⟨⟨Z1110,(R Z5361 u27 27),Z1110,Z1110⟩,⟨(R u104 (R Z2101 u72 72) 104),(R (R Z6847 u64 64) u128 128),(R u104 (R Z2101 u72 72) 104),(R u104 (R Z2101 u72 72) 104)⟩,⟨Z2853,(R (R Z7500 u64 64) u128 128),Z2853,Z2853⟩,(R Z4016 u72 72)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30448 ok30448)
